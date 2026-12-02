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


def receive(server, request_id):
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
        if message.get("id") == request_id:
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
        "bump : Nat -> Nat\nbump n = S n\n"
    )
    client = root / "Client.idr"
    text = (
        "module Client\n\nimport Library\n\n||| Another documented function\n"
        "call : Nat -> Nat\ncall n = bump n\n\n"
        "sample : Nat\nsample = call 1\n\n"
        "shadow : Nat -> Nat\nshadow x = let x = S x in x\n\n"
        "unicode : Nat -> (String, Nat)\nunicode value = (\"😀\", value) -- value\n"
    )
    client.write_text(text)
    (root / "sample.ipkg").write_text("package sample\nmodules = Client, Library\n")

    uri = client.as_uri()
    send(server, "initialize", {
        "processId": None,
        "rootUri": root.as_uri(),
        "workspaceFolders": [{"uri": root.as_uri(), "name": "sample"}],
        "capabilities": {},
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
    assert request("rename", 9, 9, "newCall") is None

    send(server, "textDocument/didChange", {
        "textDocument": {"uri": uri, "version": 2},
        "contentChanges": [{"text": text + "\n"}],
    })
    assert request("prepareRename", 15, column) is None
    assert request("rename", 15, column, "reading") is None

    request_id += 1
    send(server, "shutdown", request_id=request_id)
    receive(server, request_id)
    send(server, "exit")
    assert server.wait(timeout=5) == 0


def timed_out(_signal, _frame):
    raise TimeoutError("No response from Idris LSP")


signal.signal(signal.SIGALRM, timed_out)
signal.alarm(30)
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
