import json
from pathlib import Path
import signal
import subprocess
import sys
import tempfile


def send(server, method, params=None, request_id=None):
    message = {"jsonrpc": "2.0", "method": method}
    if params is not None:
        message["params"] = params
    if request_id is not None:
        message["id"] = request_id
    body = json.dumps(message).encode("utf-8")
    server.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
    server.stdin.flush()


def receive(server, request_id=None, method=None):
    while True:
        headers = {}
        while True:
            line = server.stdout.readline()
            if not line:
                raise RuntimeError(f"LSP exited before replying to request {request_id}")
            if not line.strip():
                break
            name, value = line.decode().split(":", 1)
            headers[name.lower()] = value.strip()
        message = json.loads(server.stdout.read(int(headers["content-length"])))
        if method is not None and message.get("method") == method:
            return message["params"]
        if request_id is not None and message.get("id") == request_id:
            assert "result" in message, message
            return message["result"]


def location(path, line, column, width):
    return {
        "uri": path.as_uri(),
        "range": {
            "start": {"line": line, "character": column},
            "end": {"line": line, "character": column + width},
        },
    }


def check(server, root):
    library = root / "Library.idr"
    library.write_text(
        "module Library\n\n||| A documented function\nexport\n"
        "bump : Nat -> Nat\nbump n = S n\n\nexport\ntally : Nat\ntally = 1\n"
    )
    client = root / "Client.idr"
    text = (
        "module Client\n\nimport Library\n\n||| Another documented function\n"
        "call : Nat -> Nat\ncall n = bump n\n\n"
        "sample : Nat\nsample = call 1\n\n"
        "shadow : Nat -> Nat\nshadow x = let x = S x in x\n\n"
        "unicode : Nat -> (String, Nat)\nunicode value = (\"😀\", value) -- value\n"
    )
    text += (
        "\ntally : Nat -> Nat\ntally Z = 2\ntally (S rest) = rest\n"
        "\nuseGlobal : Nat\nuseGlobal = Client.tally 0\n"
        "\nuseExternal : Nat\nuseExternal = Library.tally\n"
        "\nuseLocal : Nat\nuseLocal = let tally = 7 in tally\n"
        "\nannotated : (amount : Nat) -> Nat\nannotated amount = amount\n"
        "\nflag : (enabled : Bool) -> Bool\nflag enabled = enabled\n"
        "\nitems : (entries : List Nat) -> List Nat\nitems entries = entries\n"
        "\nmessage : (textValue : String) -> String\nmessage textValue = textValue\n"
        "\nnumber : (numericValue : Int) -> Int\nnumber numericValue = numericValue\n"
    )
    text += (
        "\ndata DebgValid : Bool -> Type where\n"
        "  Enabled : DebgValid True\n"
        "  Disabled : DebgValid False\n"
        "\ndebugState : Client.DebgValid True\n"
        "debugState = Client.Enabled -- DebgValid Enabled\n"
        "\nisDebugEnabled : DebgValid True -> Bool\n"
        "isDebugEnabled Enabled = True\n"
        "\ndata Simple = Choice Nat | Other\n"
        "readChoice : Simple -> Nat\n"
        "readChoice (Choice payload) = payload\n"
        "readChoice Other = 0\n"
        "choice : Simple\n"
        "choice = Choice 3\n"
        "\nrecord Config where\n"
        "  constructor MkConfig\n"
        "  debug : Bool\n"
        "\nconfig : Config\n"
        "config = MkConfig True\n"
        "useConfig : (settings : Config) -> Bool\n"
        "useConfig settings = settings.debug\n"
        "\ndata ForConfig : Config -> Type where\n"
        "  IsDebug : ForConfig (MkConfig True)\n"
        "\npublic export\ndata SharedType = SharedValue\n"
    )
    client.write_text(text)
    (root / "sample.ipkg").write_text("package sample\nmodules = Client, Library\n")

    uri = client.as_uri()
    send(server, "initialize", {
        "processId": None,
        "rootUri": root.as_uri(),
        "workspaceFolders": [{"uri": root.as_uri(), "name": "sample"}],
        "capabilities": {"workspace": {"workspaceEdit": {"documentChanges": True}}},
    }, 1)
    capabilities = receive(server, 1)["capabilities"]
    assert "documentLinkProvider" not in capabilities, capabilities
    send(server, "initialized", {})
    send(server, "textDocument/didOpen", {
        "textDocument": {"uri": uri, "languageId": "idris2", "version": 1, "text": text}
    })

    cases = [
        ("definition", 9, 9, location(client, 6, 0, 4)),
        ("declaration", 9, 9, location(client, 5, 0, 4)),
        ("definition", 6, 9, location(library, 5, 0, 4)),
        ("declaration", 6, 9, location(library, 4, 0, 4)),
        ("definition", 6, 14, location(client, 6, 5, 1)),
    ]
    for request_id, (kind, line, column, expected) in enumerate(cases, 2):
        send(server, f"textDocument/{kind}", {
            "textDocument": {"uri": uri},
            "position": {"line": line, "character": column},
        }, request_id)
        actual = receive(server, request_id)
        assert actual == expected, (kind, line, column, expected, actual)

    def request(kind, line, column, new_name=None):
        nonlocal request_id
        request_id += 1
        params = {
            "textDocument": {"uri": uri},
            "position": {"line": line, "character": column},
        }
        if new_name is not None:
            params["newName"] = new_name
        send(server, f"textDocument/{kind}", params, request_id)
        return receive(server, request_id)

    lines = text.splitlines()
    for function, type_name, source_file in (
        ("annotated", "Nat", "/Prelude/Types.idr"),
        ("flag", "Bool", "/Prelude/Basics.idr"),
        ("items", "List", "/Prelude/Basics.idr"),
        ("message", "String", None),
        ("number", "Int", None),
    ):
        annotation = next(i for i, row in enumerate(lines) if row.startswith(f"{function} :"))
        column = lines[annotation].index(type_name) + 1
        for action in ("definition", "declaration"):
            target = request(action, annotation, column)
            if source_file is None:
                assert target is None, (type_name, action, target)
            else:
                assert target and target["uri"].endswith(source_file), (type_name, action, target)

    send(server, "textDocument/foldingRange", {"textDocument": {"uri": uri}}, request_id + 1)
    request_id += 1
    folds = receive(server, request_id)
    assert any(f["startLine"] == 8 and f["endLine"] == 9 for f in folds), folds
    assert all(text.splitlines()[f["endLine"]].strip() for f in folds), folds

    assert request("documentLink", 0, 0) is None

    # Idris stores both shadowing binders under the same internal name.
    assert request("prepareRename", 12, 26) is None
    assert request("rename", 12, 26, "replacement") is None

    # The emoji consumes two UTF-16 units. Check both the incoming cursor
    # and the outgoing range, and leave occurrences in comments alone.
    line = text.splitlines()[15]
    use = line.index("value", line.index("😀"))
    column = len(line[:use].encode("utf-16-le")) // 2
    use_range = location(client, 15, column, 5)["range"]
    assert request("prepareRename", 15, column) == {
        "range": use_range, "placeholder": "value"
    }
    assert request("prepareRename", 15, column - 4) is None  # Inside the surrogate pair.
    edit = request("rename", 15, column, "reading")
    changes = sorted(edit["changes"][uri], key=lambda item: item["range"]["start"]["character"])
    assert changes == [
        {"newText": "reading", "range": location(client, 15, 8, 5)["range"]},
        {"newText": "reading", "range": use_range},
    ]

    assert request("rename", 15, column, "call") is None
    assert request("rename", 15, column, "let") is None
    assert request("rename", 15, column, "Z") is None
    for line, col in [(5, 1), (6, 1), (9, 10)]:
        assert request("prepareRename", line, col)["placeholder"] == "call"
        edit = request("rename", line, col, "newCall")
        actual = sorted(edit["changes"][uri], key=lambda e: e["range"]["start"]["line"])
        assert actual == [
            {"newText": "newCall", "range": location(client, 5, 0, 4)["range"]},
            {"newText": "newCall", "range": location(client, 6, 0, 4)["range"]},
            {"newText": "newCall", "range": location(client, 9, 9, 4)["range"]},
        ], actual
    assert request("rename", 6, 10, "newBump") is None  # Imported declaration.
    def find_line(prefix):
        return next(i for i, line in enumerate(text.splitlines()) if line.startswith(prefix))

    use = find_line("useGlobal = ")
    column = len("useGlobal = Client.")
    edit = request("rename", use, column + 1, "newTally")
    assert edit is not None, "qualified use did not resolve to Client.tally"
    actual = sorted(edit["changes"][uri], key=lambda e: e["range"]["start"]["line"])
    assert actual == [
        {"newText": "newTally", "range": location(client, find_line("tally : "), 0, 5)["range"]},
        {"newText": "newTally", "range": location(client, find_line("tally Z "), 0, 5)["range"]},
        {"newText": "newTally", "range": location(client, find_line("tally (S "), 0, 5)["range"]},
        {"newText": "newTally", "range": location(client, use, column, 5)["range"]},
    ], actual


    datatype_uses = [
        (find_line("data DebgValid"), len("data ")),
        (find_line("  Enabled : "), len("  Enabled : ")),
        (find_line("  Disabled : "), len("  Disabled : ")),
        (find_line("debugState : "), len("debugState : Client.")),
        (find_line("isDebugEnabled : "), len("isDebugEnabled : ")),
    ]
    assert request("prepareRename", find_line("data SharedType"), len("data S")) is None
    assert request("rename", datatype_uses[0][0], datatype_uses[0][1], "debugValid") is None
    for line, column in datatype_uses:
        result = request("prepareRename", line, column + 1)
        assert result and result["placeholder"] == "DebgValid", result
        edit = request("rename", line, column + 1, "DebugValid")
        assert edit, (line, column)
        assert sorted(edit["changes"][uri], key=lambda e: e["range"]["start"]["line"]) == [
            {"newText": "DebugValid", "range": location(client, l, c, 9)["range"]}
            for l, c in datatype_uses
        ]

    record_uses = [
        (find_line("record Config"), len("record ")),
        (find_line("config : Config"), len("config : ")),
        (find_line("useConfig : "), len("useConfig : (settings : ")),
        (find_line("data ForConfig : "), len("data ForConfig : ")),
    ]
    for line, column in record_uses:
        prepared = request("prepareRename", line, column)
        assert prepared and prepared["placeholder"] == "Config", prepared
        edit = request("rename", line, column, "ServerConfig")
        assert edit, (line, column)
        assert sorted(edit["changes"][uri], key=lambda e: e["range"]["start"]["line"]) == [
            {"newText": "ServerConfig", "range": location(client, row, col, len("Config"))["range"]}
            for row, col in record_uses
        ]

    for old, new, prefixes in (
        ("Enabled", "DebugEnabled", ("  ", "debugState = Client.", "isDebugEnabled ")),
        ("Choice", "Chosen", ("data Simple = ", "readChoice (", "choice = ")),
    ):
        occurrences = [
            (find_line(prefix + old), len(prefix)) for prefix in prefixes
        ]
        for line, column in occurrences:
            result = request("prepareRename", line, column)
            assert result and result["placeholder"] == old, result
            edit = request("rename", line, column, new)
            assert edit, (old, line, column)
            actual = sorted(edit["changes"][uri], key=lambda e: e["range"]["start"]["line"])
            assert actual == [
                {"newText": new, "range": location(client, row, col, len(old))["range"]}
                for row, col in occurrences
            ], actual
    assert request("prepareRename", find_line("data SharedType"), len("data SharedType = S")) is None

    send(server, "textDocument/didChange", {
        "textDocument": {"uri": uri, "version": 2},
        "contentChanges": [{"text": text + "\n"}],
    })
    assert request("prepareRename", 15, column) is None
    assert request("rename", 15, column, "reading") is None

    assert request("definition", 9, 9) == location(client, 6, 0, 4)
    assert request("hover", 9, 9)["contents"]["value"] == "Client.call : Nat -> Nat"

    hole_source = text + "\nfill : (x : Nat) -> Nat\nfill x = ?goal\n"
    send(server, "textDocument/didChange", {
        "textDocument": {"uri": uri, "version": 3},
        "contentChanges": [{"text": hole_source}],
    })
    diagnostics = receive(server, method="textDocument/publishDiagnostics")
    # Version 2 may already be waiting in the queue.
    while diagnostics.get("version") != 3:
        diagnostics = receive(server, method="textDocument/publishDiagnostics")
    hole_line = hole_source.splitlines().index("fill x = ?goal")
    goal = request("hover", hole_line, 10)["contents"]["value"]
    assert "x : Nat" in goal and "goal" in goal, goal
    request_id += 1
    position = {"line": hole_line, "character": 10}
    send(server, "textDocument/codeAction", {
        "textDocument": {"uri": uri},
        "range": {"start": position, "end": position},
        "context": {"diagnostics": [], "only": ["refactor.rewrite.ExprSearch"]},
    }, request_id)
    actions = receive(server, request_id)
    edits = [
        change
        for action in actions
        for change in action["edit"]["documentChanges"]
    ]
    assert edits and all(e["textDocument"] == {"uri": uri, "version": 3} for e in edits), edits
    fill = next(edit for change in edits for edit in change["edits"] if edit["newText"] == "x")
    assert fill["range"]["start"]["line"] == fill["range"]["end"]["line"] == hole_line
    first = fill["range"]["start"]["character"]
    last = fill["range"]["end"]["character"]
    applied = hole_source.splitlines(keepends=True)
    assert applied[hole_line][first:last] == "?goal"
    applied[hole_line] = applied[hole_line][:first] + fill["newText"] + applied[hole_line][last:]
    send(server, "textDocument/didChange", {
        "textDocument": {"uri": uri, "version": 4},
        "contentChanges": [{"text": "".join(applied)}],
    })
    diagnostics = receive(server, method="textDocument/publishDiagnostics")
    assert diagnostics["version"] == 4 and not diagnostics["diagnostics"], diagnostics

    broken = hole_source.replace("fill x = ?goal", 'fill x = "wrong"')
    send(server, "textDocument/didChange", {
        "textDocument": {"uri": uri, "version": 5},
        "contentChanges": [{"text": broken}],
    })
    diagnostics = receive(server, method="textDocument/publishDiagnostics")
    assert diagnostics["version"] == 5
    assert any(d["severity"] == 1 for d in diagnostics["diagnostics"]), diagnostics

    # A stale change arriving late cannot replace the checked snapshot.
    send(server, "textDocument/didChange", {
        "textDocument": {"uri": uri, "version": 3},
        "contentChanges": [{"text": hole_source}],
    })
    assert request("hover", hole_line, 10) is None
    assert client.read_text() == text

    # A new file can be checked before it exists on disk.
    draft = root / "Draft.idr"
    draft_uri = draft.as_uri()
    send(server, "textDocument/didOpen", {"textDocument": {
        "uri": draft_uri, "version": 1, "languageId": "idris2",
        "text": "module Draft\nimport Library\nvalue : Nat\nvalue = bump 1\n",
    }})
    diagnostics = receive(server, method="textDocument/publishDiagnostics")
    assert diagnostics["uri"] == draft_uri and not diagnostics["diagnostics"], diagnostics
    request_id += 1
    send(server, "textDocument/definition", {
        "textDocument": {"uri": draft_uri},
        "position": {"line": 3, "character": 9},
    }, request_id)
    assert receive(server, request_id) == location(library, 5, 0, 4)
    assert not draft.exists()

    request_id += 1
    send(server, "shutdown", request_id=request_id)
    receive(server, request_id)
    send(server, "exit")
    assert server.wait(timeout=5) == 0


def timed_out(_signal, _frame):
    raise TimeoutError("No response from Idris LSP")


if __name__ == "__main__":
    signal.signal(signal.SIGALRM, timed_out)
    signal.alarm(45)
    executable = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        with subprocess.Popen([str(executable)], cwd=root, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as server:
            try:
                check(server, root)
            finally:
                if server.poll() is None:
                    server.kill()
    print("Navigation and rename verified")
