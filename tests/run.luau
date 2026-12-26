-- Luau CLI | run.luau | run identical tests against both entry points.
local suite = require("./suite")
local demo = require("../examples/Quickstart")
for _, module in ipairs({ require("../src/Main"), require("../dist/luan") }) do
	demo(module)
	print("luan " .. module.version .. ": " .. suite(module) .. " groups plus quickstart passed")
end
