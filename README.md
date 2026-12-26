# luan

**Write a rule once. Prove a property of it. Call that same rule from Roblox.**

`luan` is a self-contained Luau ModuleScript with a dependent type checker, a proof language and an evaluator. No server, plugin, HTTP access or `loadstring` required.

```luau
local luan = require(game:GetService("ReplicatedStorage"):WaitForChild("luan"))
local db = luan.new()

db:run([[
  def payout (base multiplier bonus : Nat) : Nat := base * multiplier + bonus

  theorem standardRate (base : Nat) : payout base 1 0 = base := by
    exact Nat.mul_one base
]])

print(db:evalNat("payout", 40, 2, 5)) -- 85 (a Luau number)
```

The theorem covers **every natural base** in the model, not just 40. It says nothing about who can award coins. Your server still owns that decision.

## Get started

1. [Download luan.rbxm](https://github.com/aka-yoshihide/luan/raw/refs/heads/main/dist/luan.rbxm) and insert it into `ReplicatedStorage`. Or copy [dist/luan.luau](dist/luan.luau) into one **ModuleScript** named `luan` there. For server-only code, put it in `ServerStorage` and adjust the `require` path.
2. Run the example above in a Script. Call `luan.new()` once per independent collection of definitions.
3. Change `1 0` in the theorem to `1 1`. The proof should fail. Use `tryRun` to catch the diagnostic without throwing.

With Rojo, map `dist/luan.luau` under `ReplicatedStorage.luan` in your existing project, or build the standalone model below. The `src/` files are development modules, not additional Roblox dependencies.

## How it works

There are two ways to use Lean with this project:

| Where | What runs | What you get |
| --- | --- | --- |
| In Roblox | An independent Luau implementation of a **subset** of Lean's language and type theory | Checked definitions, interactive diagnostics, proof terms and evaluation in a game script |
| On your development machine | The **official Lean 4 compiler** via [tools/lean.mjs](tools/lean.mjs) | Full Lean tooling on trusted project files, with selected integer results exported as frozen Luau tables |

`luan` is not a complete Lean 4 port. The native checker has its own semantics and is not independently verified. It does not run Mathlib, Lean macros, typeclass inference, arbitrary inductive declarations or Lean bytecode. The optional exporter does not compile arbitrary functions or certify a Roblox script. [Shared.lean](examples/Shared.lean) is one file you can check **unchanged with both engines**. [Official.lean](examples/Official.lean) uses Lean's `omega` tactic to prove a shield-damage invariant outside the native subset.

Inside the module, the parser reads the source, elaboration resolves names, and tactics construct ordinary proof terms. The kernel checks the finished term against its declared type. A failed batch installs **nothing**. Definitions unfold during conversion; theorem bodies remain opaque. Logical connectives are defined in the language itself. Natural numbers, dependent recursion and equality transport have kernel rules.

## How to use

### Prove by induction

```luau
db:run([[
  theorem zeroStart (n : Nat) : 0 + n = n := by
    induction n
    rfl
    intro k ih
    rw [ih]
]])
print(db:inspect("zeroStart").value) -- generated proof term
```

Addition computes on its second argument. `n + 0` reduces immediately, but `0 + n` needs induction. `rfl` proves the base case. `rw` uses the induction hypothesis in the successor case.

### Find a failing step

```luau
local ok, steps, why = db:trace([[
  example (P Q : Prop) : P → Q := by
    intro h
    exact h
]])
if not ok then
    print(why) -- expected Q, got P
    for _, step in ipairs(steps) do
        print(step.tactic, table.concat(step.context, ", "), step.goal)
    end
end
```

`trace` is a dry run. To keep successful declarations, use `run` or `tryRun`.

### Session API

| Method | Result |
| --- | --- |
| `luan.new()` or `luan.new({fuel = 500000})` | Isolated session with a checked prelude |
| `db:run(source)` | Array of command results; throws on failure |
| `db:tryRun(source)` | `true, results` or `false, diagnostic` |
| `db:trace(source)` | `ok, steps, diagnostic?`; never commits |
| `db:infer(expr)` | Printed type |
| `db:check(expr, expectedType)` | `true` or a thrown type error |
| `db:eval(expr)` | Normal form as text |
| `db:evalNat(expr, ...numbers)` | Applies optional natural arguments and returns a number |
| `db:defEq(a, b)` | Whether the two well-typed expressions agree by computation |
| `db:inspect(name)` / `db:names()` | Declaration details / sorted names |
| `db:fork()` | Independent snapshot, including your definitions |

Use `def`, `theorem`, `example`, `#check`, `#print`, `#reduce` and `#eval`. Write typed binders, `fun`, `let`, `∀`, `→`, `∧`, `∨`, `¬`, `↔`, equality, `+` and `*`. Tactics include `intro`, `apply`, `exact`, `have`, `assumption`, `constructor`, `left`, `right`, `exists`, `cases`, `rfl`, `symm`, `rw`, `induction`, `trivial` and `auto`. See [LUAN_AGENT.md](LUAN_AGENT.md) for precise syntax, examples, the trust boundary and limits.

**Runtime limits:** use developer-authored source only. Each input string is limited to 65,536 bytes. Fuel defaults to 250,000 units per operation. It is not a time or memory sandbox. Arithmetic checks the exact integer range `0..9007199254740991`; large symbolic reductions may exhaust fuel earlier. Check proofs at startup or during development, not every frame. A proof does not guarantee that evaluation stays within these limits.

## Contributing

Open an issue with the smallest failing source, expected result, actual diagnostic and Luau version. For a change, branch from `main`, edit `src/`, add acceptance **and rejection** tests, rebuild `dist/luan.luau` and `dist/luan.rbxm`, then open a pull request. Keep the runtime dependency-free. For kernel changes, explain the typing rule, reduction rule and possible soundness risks. Do not edit the generated bundle by hand.

## Building

The committed bundle needs no build step. For development use Node.js 20+, [Luau CLI](https://github.com/luau-lang/luau/releases) and optionally [Rojo](https://github.com/rojo-rbx/rojo/releases). CI uses Luau 0.751, Rojo 7.8.1 and Lean 4.37.1. No npm installation is needed.

```sh
node tools/build.mjs
node tools/build.mjs --check
luau-analyze src tests examples/Quickstart.luau dist/luan.luau
luau tests/parser.luau
luau tests/kernel.luau
luau tests/types.luau
luau tests/run.luau
node tests/docs.mjs
rojo build -o dist/luan.rbxm
```

Import `dist/luan.rbxm` into Studio as a single ModuleScript. For the optional official checker, install [Lean 4](https://lean-lang.org/install/) and put `lean` and `luau` on `PATH`. Run only trusted Lean files: elaboration and `#eval` can execute code on your machine.

```sh
node tests/shared.mjs
node tests/lean.mjs
node tools/lean.mjs examples/Official.lean dist/official.luau
```

See the [official bridge guide](docs/official.md) for output format, executable overrides and limitations.

## License

[MIT](LICENSE) · aka-yoshihide. Independent project, not affiliated with Roblox or the Lean developers.
