import json
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile


def exchange(server, method, params=None, request_id=None):
    message = {"jsonrpc": "2.0", "method": method}
    if params is not None:
        message["params"] = params
    if request_id is not None:
        message["id"] = request_id
    body = json.dumps(message, ensure_ascii=False).encode("utf-8")
    server.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
    server.stdin.flush()
    if request_id is None:
        return
    while True:
        headers = {}
        for line in iter(server.stdout.readline, b""):
            if not line.strip():
                break
            name, value = line.decode().split(":", 1)
            headers[name.lower()] = value.strip()
        assert "content-length" in headers, f"LSP exited on {method}"
        reply = json.loads(server.stdout.read(int(headers["content-length"])))
        if reply.get("id") == request_id:
            assert "result" in reply, reply
            return reply["result"]


def position(line, character):
    return {"line": line, "character": character}


def apply_edits(source, edits):
    parts = re.split(r"(\r\n|\r|\n)", source)

    def offset(pos):
        line = pos["line"]
        column = pos["character"]
        assert 0 <= line < (len(parts) + 1) // 2, pos
        text = parts[2 * line]
        size = 0
        for index in range(len(text) + 1):
            if size == column:
                return sum(map(len, parts[:2 * line])) + index
            if index < len(text):
                size += 1 if ord(text[index]) <= 0xFFFF else 2
        raise AssertionError(pos)

    spans = sorted((offset(e["range"]["start"]), offset(e["range"]["end"]), e["newText"])
                   for e in edits or [])
    last = len(source)
    for start, end, text in reversed(spans):
        assert start <= end <= last, spans
        source = source[:start] + text + source[end:]
        last = start
    return source


def check(server, root):
    path = root / "Main.idr"
    path.write_text("module Main\n\npair : (Nat, Nat)\npair = (0,0)\n")
    (root / "sample.ipkg").write_text("package sample\nmodules = Main\n")
    uri = path.as_uri()
    caps = exchange(server, "initialize", {
        "processId": None, "rootUri": root.as_uri(), "capabilities": {},
    }, 1)["capabilities"]
    assert caps["documentFormattingProvider"]
    assert caps["documentRangeFormattingProvider"]
    assert caps["documentOnTypeFormattingProvider"]["firstTriggerCharacter"] == "\n"
    exchange(server, "initialized", {})
    version = 1
    request_id = 1
    document = {"uri": uri}
    options = {"tabSize": 4, "insertSpaces": True,
               "trimTrailingWhitespace": True, "insertFinalNewline": True}

    def format_request(method="formatting", target=uri, **extra):
        nonlocal request_id
        request_id += 1
        return exchange(server, "textDocument/" + method,
                        {"textDocument": {"uri": target}, "options": options, **extra},
                        request_id)

    def change(text):
        nonlocal version
        version += 1
        exchange(server, "textDocument/didChange", {
            "textDocument": {"uri": uri, "version": version},
            "contentChanges": [{"text": text}],
        })

    def full(source, expected):
        change(source)
        edits = format_request()
        assert apply_edits(source, edits) == expected, edits
        change(expected)
        assert format_request() is None

    assert format_request() is None
    exchange(server, "textDocument/didOpen", {"textDocument": {
        "uri": uri, "languageId": "idris2", "version": version, "text": path.read_text(),
    }})
    assert format_request(target=(root / "missing.idr").as_uri()) is None
    comments = ("module Main\n-- heading\nvalue : Nat\nvalue = 1\n\n\n"
                "||| A documented number\n\nanswer : Nat\nanswer = 2 -- inline\n"
                "{- block\n   comment -}\n\npair : (Nat,Nat)\npair = (3,4)\n")
    full(comments, comments.replace("(Nat,Nat)", "(Nat, Nat)").replace("(3,4)", "(3, 4)"))
    full("module Main", "module Main\n")
    full("module Main\n\npair : (Nat,Nat)\npair = (1,2)",
         "module Main\n\npair : (Nat, Nat)\npair = (1, 2)\n")
    full("module Main\n\napply f x = f$x\nmapIt f x = f<$>x\n",
         "module Main\n\napply f x = f $ x\n\nmapIt f x = f<$>x\n")
    proof = ("module Main\n\nappendNilRight : (xs : List a) -> xs ++ [] = xs\n"
             "appendNilRight xs")
    expected = proof + " = ?appendNilRight_rhs\n"
    full(proof + "                          = ?appendNilRight_rhs\n", expected)
    full(proof + " = ?appendNilRight_rhs", expected)
    full("module Main\n\ncount : List Nat -> Nat\ncount [] = 0\n"
         "count (x :: xs) = S (count xs)\n",
         "module Main\n\ncount : List Nat -> Nat\ncount []        = 0\n"
         "count (x :: xs) = S (count xs)\n")
    options["insertFinalNewline"] = False
    full("module Main\r\n\r\npair : (Nat,Nat)\r\npair = (1,2)",
         "module Main\r\n\r\npair : (Nat, Nat)\r\npair = (1, 2)")
    full("module Main\n\n", "module Main\n\n")
    options["trimFinalNewlines"] = True
    full("module Main\r\n\r\n", "module Main\r\n")

    source = ('module Main\n\npair : (Nat,Nat)\npair = (1,2)\n\n'
              'message : String\nmessage = """\n  hello,world  two\n  """\n\n'
              'tab : String\ntab = "a\tb"\n\n'
              '{- outer\n   {- nested -}\n   keep,me  verbatim\n-}\n')
    full(source, source.replace("(Nat,Nat)", "(Nat, Nat)").replace("(1,2)", "(1, 2)"))

    source = "module Main\n\npair : (Nat,Nat)\npair = (1,2)\n"
    change(source)
    edits = format_request("rangeFormatting", range={
        "start": position(2, 8), "end": position(3, 0),
    })
    assert apply_edits(source, edits) == source.replace("(Nat,Nat)", "(Nat, Nat)"), edits
    assert format_request("rangeFormatting", range={
        "start": position(2, 13), "end": position(3, 0),
    }) is None
    assert format_request("rangeFormatting", range={
        "start": position(3, 0), "end": position(2, 0),
    }) is None

    source = "module Main\n\npair = (1,2)\n"
    change(source)
    edits = format_request("onTypeFormatting", position=position(3, 0), ch="\n")
    expected = source.replace("(1,2)", "(1, 2)")
    assert apply_edits(source, edits) == expected, edits
    change(expected)
    assert format_request("onTypeFormatting", position=position(3, 0), ch="\n") is None

    source = 'module Main\n\nmain = "😀"'
    options["insertFinalNewline"] = True
    full(source, source + "\n")

    # A real incremental edit after a non-BMP character must leave the
    # surrounding text and CRLF separators untouched.
    source = 'module Main\r\n\r\nmain = "😀"\r\n\r\npair = (1,2)'
    change(source)
    version += 1
    exchange(server, "textDocument/didChange", {
        "textDocument": {"uri": uri, "version": version},
        "contentChanges": [{
            "range": {"start": position(2, 10), "end": position(2, 10)},
            "text": "x",
        }],
    })
    source = source.replace("😀", "😀x")
    expected = source.replace("(1,2)", "(1, 2)") + "\r\n"
    edits = format_request()
    assert apply_edits(source, edits) == expected, edits

    other = (root / "Other.idr").as_uri()
    other_source = "module Other\n\npair = (8,9)\n"
    (root / "Other.idr").write_text(other_source)
    exchange(server, "textDocument/didOpen", {"textDocument": {
        "uri": other, "languageId": "idris2", "version": 1, "text": other_source,
    }})
    assert apply_edits(source, format_request()) == expected
    assert apply_edits(other_source, format_request(target=other)) == (
        other_source.replace("(8,9)", "(8, 9)")
    )
    exchange(server, "textDocument/didClose", {"textDocument": {"uri": other}})

    exchange(server, "textDocument/didClose", {"textDocument": document})
    assert format_request() is None
    exchange(server, "shutdown", request_id=request_id + 1)
    exchange(server, "exit")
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
print("Formatting edits verified")
