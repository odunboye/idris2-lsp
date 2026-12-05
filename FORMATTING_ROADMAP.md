# Formatter Roadmap

## Done

### Per-line transforms
- [x] Trailing whitespace trimming
- [x] Tab → space conversion
- [x] Preserve LF, CRLF, and CR line endings
- [x] Interior space collapsing
- [x] Comma spacing (`a,b` → `a, b`)
- [x] Colon spacing (`x:Nat` → `x : Nat`)
- [x] Equals / `==` / `/=` / `:=` spacing
- [x] Brace spacing (`{x}` → `{ x }`)
- [x] Pipe `||` / `&&` / `++` / `<-` spacing
- [x] Arrow `->` / `=>` spacing
- [x] Configurable operator spacing (default: `$`; arithmetic ops opt-in via `operatorSpacingOps`)
- [x] Preserve line, block, and documentation comments verbatim
- [x] Trailing comma removal in records

### Structural (multi-line)
- [x] Blank line normalization (collapse consecutive internal blank lines and strip leading blanks)
- [x] Blank line after `module` declaration
- [x] Import block: sorting + deduplication + blank after block
- [x] Type signature + definition cohesion (no blank between them)
- [x] Preserve the existing blank lines before and after comments
- [x] Blank line between top-level definitions
- [x] Case arm `=>` alignment within a case block
- [x] Definition `=` alignment across function clause groups

### LSP handlers
- [x] `textDocument/formatting` — full-file formatting
- [x] `textDocument/rangeFormatting` — only edits that fit within the requested line and column bounds
- [x] `textDocument/onTypeFormatting` — per-line formatting on the advertised triggers; newline formats the completed line

The server formats the synchronized editor buffer. It preserves lines with
string or character literals, comments, and code generator directives. If
lexing cannot establish safe boundaries, or the document is literate Idris,
the server returns no edits. Full-document formatting honors
`insertFinalNewline` and `trimFinalNewlines`. Range and on-type formatting leave
line endings and EOF untouched.

---

## Remaining

### Lower risk
- [x] **Record field `=` alignment** — align `=` across fields in multi-line record literals
- [x] **Data constructor `|` alignment** — align `|` with `=` in hanging-style `data` declarations
- [x] **Import grouping** — group by top-level namespace with blank lines between groups

### Medium risk
- [x] **`where` block blank lines** — strip consecutive blanks inside `where`; ensure a blank line before `where`
- [x] **Trailing `where`** — move a lone `where` on its own line to the end of the preceding declaration header (`record`, `interface`, `implementation`, `data`, `namespace`)
- [x] **Multi-line list / tuple indentation** — align consecutive leading-comma lines (`, elem`) to the first line's indentation in the group

### Higher risk / probably out of scope
- [ ] **Unary `-` spacing** — can't reliably distinguish from binary `-` without a parse tree
- [ ] **Operator precedence parentheses** — requires full parse tree
- [ ] **`mutual` / `namespace` block formatting** — complex nesting rules
- [ ] **Hole renaming** — semantic, not syntactic; belongs in code actions
