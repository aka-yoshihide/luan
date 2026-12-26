# Lean 4 at build time, Luau data at runtime

Use this companion to check a **trusted** Lean 4 file on your development machine and package selected `#eval` results for Roblox. The generated ModuleScript needs neither Lean nor the native Luau proof checker. This does not extend the native checker's syntax or translate arbitrary Lean functions into Luau.

## Build

Use Node.js 20+ and an installed official Lean 4 executable. No npm packages or Lake build are required for the example. Run from the repository root:

```sh
node tools/lean.mjs examples/Official.lean dist/official.luau
node tests/lean.mjs
```

The CLI uses `LEAN` if set, otherwise `lean` on `PATH`. Set `LEAN` to an executable path, not a shell command. For the local Windows distribution, run this in PowerShell before the commands above:

```powershell
$env:LEAN = (Resolve-Path .tools/lean-4.37.1-windows/bin/lean.exe).Path
```

The exporter does not download dependencies. Use a provisioned toolchain, not a launcher that may install one. Tests also look for that Windows executable before trying `PATH` when `LEAN` is unset. They report a skipped integration test if Lean is absent. The Luau runtime test uses `LUAU`, then `.tools/luau.exe` or `.tools/luau`, then `luau` on `PATH`. The shared proof test requires both tools via environment variables or `PATH` and never skips.

## Example: shield damage

`examples/Official.lean` defines shield-first damage using saturating natural subtraction. `Arena.remainingPool` uses `omega` to prove that remaining health plus shield equals the starting total minus damage, floored at zero, for all natural inputs. Three evaluations compute concrete hit outcomes with those definitions.

Copy the generated file's contents into a ModuleScript named `Official` in `ReplicatedStorage`, or map it separately with Rojo. The default project does not include this optional module. In a script:

```luau
local official = require(game:GetService("ReplicatedStorage"):WaitForChild("Official"))
local hit = official.exports.Heavy -- 100 health, 40 shield, 65 damage
print(hit.health, hit.shield) -- 75, 0
print(official.leanVersion, official.sourceSha256)
```

The outer table, `exports`, and each stat table are frozen. Copy values into mutable player state; do not mutate the presets. These are fixed examples, not a runtime damage function.

## Export format

Print one complete line per named table to stdout. For example:

```lean
#eval IO.println "LUAN_EXPORT Scout health=80 shield=15"
```

- Use exactly `LUAN_EXPORT Table field=integer` with one ASCII space between tokens. Add more `field=integer` tokens on the same line. No leading or trailing spaces.
- Names are case-sensitive ASCII identifiers matching `[A-Za-z_][A-Za-z0-9_]{0,63}`. `prototype` and own properties of `Object.prototype` (including `__proto__`, `constructor` and `toString`) are reserved. Table names must be unique. Field names must be unique within each table.
- Use decimal integers from `-9007199254740991` through `9007199254740991`. No leading zeros, `-0`, plus signs, fractions, exponents, `NaN` or infinities. Use scaled integers for fractional stats, e.g. `cooldownMs=1250`.
- Lines not starting with `LUAN_EXPORT` are ignored. At least one valid export is required. A malformed marker line fails the build. Lean output is limited to 4 MiB per stream. The generated module must be under 200,000 bytes.
- Tables and fields are sorted by ASCII name. Strings use escaped Luau literals. The same source bytes, version string and exported values yield identical LF-terminated output. The exporter does not make nondeterministic Lean code deterministic.

## What the build establishes

The CLI reads a single source snapshot, gets `lean --version`, then sends the snapshot to `lean -DwarningAsError=true --stdin`. Lean must exit successfully before export. Ordinary `sorry` warnings fail the build, as do other warnings. Input comes from stdin, so diagnostics may identify `<stdin>` rather than the source path. Imports must already resolve in the current Lean environment. The CLI does not change directories or build imported modules.

`sourceSha256` hashes the exact input bytes, including line endings. It does not hash imports, the toolchain or the output. `leanVersion` records the trimmed version output. Neither field is a signature. On failure the CLI exits nonzero and leaves any previous module in place. Stop the build on failure; do not ship stale output.

**Trust boundary:** Lean elaboration, imports and `#eval` can execute code with your account's permissions, even if a later check fails. Never pass untrusted files, toolchains or projects to this command. The exporter is not a sandbox or axiom auditor. Warnings can be suppressed, axioms can be declared, and any code can print a marker. Lean checks the stated theorem under its assumptions; it does not certify the marker text, the serialization, or your Roblox logic. Roblox loads constants and performs no proof checking here.
