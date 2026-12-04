from pathlib import Path
import signal
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "navigation"))
from navigation import receive, send, timed_out


def check(server, root):
    other = root / "other"
    other.mkdir()
    (other / "other.ipkg").write_text("package other\nmodules = OtherSeed, OtherProbe, Gamma\n")
    (other / "Gamma.idr").write_text("module Gamma\nexport\nimportProbe : Nat\nimportProbe = 3\n")
    other_seed = other / "OtherSeed.idr"
    other_seed.write_text("module OtherSeed\nimport Gamma\n")
    other_probe = other / "OtherProbe.idr"
    other_probe.write_text("module OtherProbe\nanswer : Nat\nanswer = importProbe\n")
    (root / "example.ipkg").write_text("package example\nmodules = Seed, Alpha, Beta, Probe\n")
    for module in ("Alpha", "Beta"):
        (root / f"{module}.idr").write_text(
            f"module {module}\n\nexport\nimportProbe : Nat\nimportProbe = 1\nexport\nanotherProbe : Nat\nanotherProbe = 2\n"
            "private\nprivateProbe : Nat\nprivateProbe = 2\n"
        )
    seed = root / "Seed.idr"
    seed.write_text("module Seed\n\nimport Alpha\nimport Beta\n")
    probe = root / "Probe.idr"
    text = "module Probe\n\nimport Data.Nat\n\nanswer : Nat\nanswer = importProbe\n"
    probe.write_text(text)
    uri = probe.as_uri()

    send(server, "initialize", {
        "processId": None,
        "rootUri": root.as_uri(),
        "workspaceFolders": [{"uri": folder.as_uri(), "name": folder.name}
                             for folder in (root, other)],
        "capabilities": {"workspace": {"workspaceEdit": {"documentChanges": True}}},
    }, 1)
    receive(server, 1)
    send(server, "initialized", {})

    def open_document(path, source):
        send(server, "textDocument/didOpen", {"textDocument": {
            "uri": path.as_uri(), "languageId": "idris2", "version": 1, "text": source
        }})
        result = receive(server, method="textDocument/publishDiagnostics")
        assert result["uri"] == path.as_uri(), result
        return result["diagnostics"]

    def change(version, source):
        send(server, "textDocument/didChange", {
            "textDocument": {"uri": uri, "version": version},
            "contentChanges": [{"text": source}],
        })
        result = receive(server, method="textDocument/publishDiagnostics")
        assert (result["uri"], result["version"]) == (uri, version), result
        return result["diagnostics"]

    def request_actions(diagnostics, req_id, *, position=None, kind="quickfix"):
        send(server, "textDocument/codeAction", {
            "textDocument": {"uri": uri},
            "range": position or next(d["range"] for d in diagnostics if d["severity"] == 1),
            "context": {"diagnostics": diagnostics, "only": [kind]},
        }, req_id)
        return receive(server, req_id)

    def actions(diagnostics, req_id, *, position=None):
        return [a for a in request_actions(diagnostics, req_id, position=position)
                if a["title"].startswith("Add import ")]

    assert not open_document(seed, seed.read_text())
    diagnostics = open_document(probe, text)
    assert any("importProbe" in d["message"] for d in diagnostics), diagnostics
    fixes = actions(diagnostics, 2)
    assert [a["title"].split()[2] for a in fixes] == ["Alpha", "Beta"], fixes
    assert all("Nat" in a["title"] for a in fixes), fixes
    alpha = fixes[0]["edit"]["documentChanges"][0]
    assert alpha["textDocument"] == {"uri": uri, "version": 1}, alpha
    position = {"line": 3, "character": 0}
    assert alpha["edits"] == [{
        "range": {"start": position, "end": position}, "newText": "import Alpha\n"
    }], alpha
    away = {"line": 0, "character": 0}
    assert not actions(diagnostics, 3, position={"start": away, "end": away})

    fixed = text.replace("import Data.Nat\n", "import Data.Nat\nimport Alpha\n")
    assert not change(2, fixed)
    assert probe.read_text() == text
    diagnostics = change(3, text.replace("importProbe", "privateProbe"))
    assert not actions(diagnostics, 4)
    diagnostics = change(4, text.replace("importProbe", "notAnExportedIdrisName"))
    assert not actions(diagnostics, 5)
    diagnostics = change(5, text + "\n-- unsaved\n")
    dirty = actions(diagnostics, 6)
    assert len(dirty) == 2, dirty
    assert all(a["edit"]["documentChanges"][0]["textDocument"]["version"] == 5 for a in dirty)

    dependency = text.replace("import Data.Nat\n", "").replace(
        "answer : Nat\nanswer = importProbe", "answer : Bool\nanswer = isZero 0"
    )
    diagnostics = change(6, dependency)
    assert any(a["title"].startswith("Add import Data.Nat ") for a in actions(diagnostics, 7))

    (root / "Broken.idr").write_text("module Broken\nvalue : Nat\nvalue = importProbe\n")
    diagnostics = change(7, "module Probe\nimport Broken\nanswer : Nat\nanswer = 0\n")
    assert any(d["severity"] == 1 for d in diagnostics), diagnostics
    assert not actions(diagnostics, 8)

    selective = text.replace("import Data.Nat\n", "import Alpha (anotherProbe)\n")
    diagnostics = change(8, selective)
    action = next(a for a in request_actions(diagnostics, 11)
                  if a["title"].startswith("Import importProbe from Alpha"))
    edit = action["edit"]["documentChanges"][0]["edits"][0]
    assert edit["newText"] == "import Alpha (anotherProbe, importProbe)", edit
    assert not change(9, selective.replace("import Alpha (anotherProbe)", edit["newText"]))

    hiding = text.replace("import Data.Nat", "import Alpha hiding (importProbe, anotherProbe)")
    diagnostics = change(10, hiding)
    action = next(a for a in request_actions(diagnostics, 12)
                  if a["title"].startswith("Import importProbe from Alpha"))
    assert action["edit"]["documentChanges"][0]["edits"][0]["newText"] == "import Alpha hiding (anotherProbe)"

    ambiguous = text.replace("import Data.Nat\n", "import Alpha\nimport Beta\n")
    diagnostics = change(11, ambiguous)
    fixes = request_actions(diagnostics, 13)
    qualified = [a for a in fixes if "Qualify as " in a["title"]]
    assert len(qualified) == 2, fixes
    spelling = qualified[0]["edit"]["documentChanges"][0]["edits"][0]["newText"]
    assert spelling in ("Alpha.importProbe", "Beta.importProbe"), qualified
    assert not change(12, ambiguous.replace("answer = importProbe", "answer = " + spelling))

    diagnostics = change(13, text.replace("importProbe", "importPr"))
    send(server, "textDocument/completion", {
        "textDocument": {"uri": uri}, "position": {"line": 5, "character": 17},
        "context": {"triggerKind": 1},
    }, 14)
    completions = receive(server, 14)
    auto = [item for item in completions["items"]
            if item["label"] == "importProbe" and item.get("additionalTextEdits")]
    assert len(auto) == 2, completions
    assert auto[0]["additionalTextEdits"][0]["newText"] == "import Alpha\n", auto

    diagnostics = change(14, text.replace("importProbe", "unknownValue"))
    edits = request_actions(diagnostics, 15)
    stub = next(a for a in edits if "Create definition unknownValue" in a["title"])
    stub_edit = stub["edit"]["documentChanges"][0]["edits"][0]
    new_text = stub_edit["newText"]
    assert "unknownValue : Nat" in new_text and "?unknownValue_rhs" in new_text
    assert stub_edit["range"]["start"] == {"line": 4, "character": 0}, stub_edit
    diagnostics = change(15, text.replace("answer : Nat", new_text + "answer : Nat")
                         .replace("answer = importProbe", "answer = unknownValue"))
    assert not any("Undefined name unknownValue" in d["message"] for d in diagnostics), diagnostics

    duplicate = fixed.replace("import Alpha\n", "import Alpha\nimport Alpha\n")
    change(16, duplicate)
    pos = {"line": 4, "character": 0}
    edits = request_actions([], 16, position={"start": pos, "end": pos},
                            kind="source.organizeImports")
    assert [a["title"] for a in edits] == ["Remove duplicate imports"], edits
    assert edits[0]["edit"]["documentChanges"][0]["edits"][0]["range"]["start"] == pos

    assert not open_document(other_seed, other_seed.read_text())
    diagnostics = open_document(other_probe, other_probe.read_text())
    uri = other_probe.as_uri()
    assert [a["title"].split()[2] for a in actions(diagnostics, 9)] == ["Gamma"]

    send(server, "shutdown", request_id=10)
    receive(server, 10)
    send(server, "exit")
    assert server.wait(timeout=5) == 0


signal.signal(signal.SIGALRM, timed_out)
signal.alarm(90)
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
print("Add Import quick fixes verified")
