-- Run with a normal Neovim configuration that provides :IdrisToolchainInfo.
local function smoke()
  local files = { vim.env.IDRIS_SMOKE_FORK_FILE, vim.env.IDRIS_SMOKE_UPSTREAM_FILE }
  local expected = { vim.env.IDRIS_SMOKE_FORK_SERVER, vim.env.IDRIS_SMOKE_UPSTREAM_SERVER }
  local compiler = { vim.env.IDRIS_SMOKE_FORK_COMPILER, vim.env.IDRIS_SMOKE_UPSTREAM_COMPILER }
  local info
  local notify = vim.notify
  vim.notify = function(message, ...)
    if vim.startswith(message, "Idris root:") then
      info = message
      return
    end
    return notify(message, ...)
  end

  local function attach(file)
    vim.cmd.edit(vim.fn.fnameescape(file))
    local buf = vim.api.nvim_get_current_buf()
    assert(vim.wait(10000, function()
      return #vim.lsp.get_clients({ bufnr = buf, name = "idris2_lsp" }) == 1
    end, 30), "Expected one attached Idris client for " .. file)
    return vim.lsp.get_clients({ bufnr = buf, name = "idris2_lsp" })[1], buf
  end

  local clients = {}
  for i = 1, 2 do
    local file = assert(files[i], "Both Idris smoke files must be set")
    local version = assert(expected[i], "Both expected server versions must be set")
    clients[i] = attach(file)
    info = nil
    vim.cmd.IdrisToolchainInfo()
    assert(info and info:find("Idris2 LSP: " .. version, 1, true), info)
    local idris_version = assert(compiler[i], "Both expected compiler versions must be set")
    assert(info:find("Idris 2, version " .. idris_version, 1, true), info)
    assert(info:find("Idris2 API: " .. idris_version, 1, true), info)
    print(info)
  end
  assert(clients[1].id ~= clients[2].id, "Expected a separate client per toolchain")

  local client, buf = attach(files[1])
  assert(client.id == clients[1].id, "Returning to the fork project must reuse its client")
  assert(not client:supports_method("textDocument/documentLink"))
  local source = vim.api.nvim_buf_get_lines(buf, 7, 8, false)[1]
  local function request(method, name)
    local byte = assert(source:find(name, 14, true)) - 1
    local column = vim.str_utfindex(source, "utf-16", byte)
    local response = client:request_sync(method, {
      textDocument = { uri = vim.uri_from_bufnr(buf) },
      position = { line = 7, character = column },
    }, 5000, buf)
    assert(response and response.result, vim.inspect(response))
    return response.result.range.start, column
  end

  assert(request("textDocument/declaration", "bump").line == 3)
  assert(request("textDocument/definition", "bump").line == 4)
  local rename, column = request("textDocument/prepareRename", "value")
  assert(rename.line == 7 and rename.character == column)
  assert(attach(files[2]).id == clients[2].id, "Returning to upstream must reuse its client")
  print("Two Idris toolchains, client reuse, navigation and UTF-16 rename verified")
end

vim.schedule(function()
  local success, err = pcall(smoke)
  if not success then
    print(err)
  end
  vim.cmd(success and "qa!" or "cquit")
end)
