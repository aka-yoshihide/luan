// Node.js 20+. Temporary inputs and generated modules stay under .tools/.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import test, { after } from 'node:test';
import { fileURLToPath } from 'node:url';
import { generateModule } from '../tools/lean.mjs';

const root = fileURLToPath(new URL('..', import.meta.url));
const tools = join(root, '.tools');
mkdirSync(tools, { recursive: true });
const scratch = mkdtempSync(join(tools, 'lean test '));
after(() => rmSync(scratch, { recursive: true, force: true }));

const version = 'Lean (version 4.37.1, test)';
const source = Buffer.from('-- café\r\n');
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const render = text => generateModule(source, version, text);
const example = 'examples/Official.lean';
const output = join(scratch, 'nested folder', 'official.luau');
const localLean = join(tools, 'lean-4.37.1-windows', 'bin', 'lean.exe');
const lean = process.env.LEAN || (existsSync(localLean) ? localLean : 'lean');
const run = (exe, args, env = process.env) => spawnSync(exe, args, {
  cwd: root, env, encoding: 'utf8', windowsHide: true, timeout: 90000,
});
const cli = (args, exe = lean) => run(process.execPath, ['tools/lean.mjs', ...args], { ...process.env, LEAN: exe });
function success(result) {
  assert.ifError(result.error);
  assert.equal(result.status, 0, result.stdout + result.stderr);
}

test('canonical ordering, byte hash, escaped metadata and bracket keys', () => {
  const line = 'LUAN_EXPORT end z=9007199254740991 a=-9007199254740991';
  const text = render(`unrelated\r\n${line}\r\nLUAN_EXPORT B x=0\r\n`);
  assert.equal(text, render('LUAN_EXPORT B x=0\nLUAN_EXPORT end a=-9007199254740991 z=9007199254740991'));
  assert.ok(text.includes(`sourceSha256 = "${hash(source)}"`));
  assert.ok(text.includes('["end"] = table.freeze({'));
  assert.ok(text.includes('["a"] = -9007199254740991,'));
  assert.ok(text.includes('["z"] = 9007199254740991,'));
  const escaped = generateModule(source, 'Lean (version 4.0.0, "\\é)', line);
  assert.ok(escaped.includes('\\034\\092\\195\\169'));
  assert.throws(() => generateModule(source, 'Lean (version 3.0.0)', line), /expected Lean 4/);
});

test('reject missing, ambiguous, unsafe or lossy exports', () => {
  for (const invalid of [
    '', 'noise only', 'LUAN_EXPORT', 'LUAN_EXPORT A', 'LUAN_EXPORT A x=1 x=2',
    'LUAN_EXPORT A x=1\nLUAN_EXPORT A y=1', 'LUAN_EXPORT A x=1\nLUAN_EXPORT broken',
    'LUAN_EXPORT A x=1;print(1)', 'LUAN_EXPORT A b]=1', 'LUAN_EXPORT " x=2',
    'LUAN_EXPORT A x=1=2', 'LUAN_EXPORT A x', 'LUAN_EXPORT A x=1 ',
    ...['__proto__', 'constructor', 'prototype', 'toString'].flatMap(key => [
      `LUAN_EXPORT ${key} x=1`, `LUAN_EXPORT A ${key}=1`,
    ]),
    ...['NaN', 'Infinity', '-Infinity', '1e999', '1.00000000000000001', '0x2', '01', '-0',
      '+1', '9007199254740992', '-9007199254740992', ''].map(n => `LUAN_EXPORT A x=${n}`),
  ]) assert.throws(() => render(invalid), Error, invalid);
  const oversized = Array.from({ length: 5000 }, (_, i) => `LUAN_EXPORT T${i} x=1`).join('\n');
  assert.throws(() => render(oversized), /too large/);
});

test('CLI fails closed on bad arguments and missing executable', () => {
  const bad = cli([]);
  assert.equal(bad.status, 1);
  assert.match(bad.stderr, /usage:/);
  const missing = cli([example, output], join(scratch, 'missing-lean'));
  assert.equal(missing.status, 1);
  assert.match(missing.stderr, /LEAN/);
  assert.equal(existsSync(output), false);
});

test('Luau loads a self-contained deeply frozen module', t => {
  const local = join(tools, process.platform === 'win32' ? 'luau.exe' : 'luau');
  const luau = process.env.LUAU || (existsSync(local) ? local : 'luau');
  const values = generateModule(source, 'Lean (version 4.0.0, "\\é)',
    'LUAN_EXPORT end health=75 shield=0 low=-9007199254740991 high=9007199254740991');
  writeFileSync(join(scratch, 'values.luau'), values);
  const runner = join(scratch, 'check.luau');
  writeFileSync(runner, `local m = require("./values")
assert(table.isfrozen(m) and table.isfrozen(m.exports) and table.isfrozen(m.exports["end"]))
assert(m.exports["end"].health == 75 and m.exports["end"].shield == 0)
assert(m.exports["end"].low == -(2^53 - 1) and m.exports["end"].high == 2^53 - 1)
assert(m.leanVersion == [[Lean (version 4.0.0, "\\é)]])
assert(m.sourceSha256 == "${hash(source)}")
`);
  const result = run(luau, [runner]);
  if (!process.env.LUAU && result.error?.code === 'ENOENT') return t.skip('Luau CLI not installed');
  success(result);
});

test('official Lean CLI: proof, evaluations, failed proof, sorry, missing and invalid exports', t => {
  const probe = run(lean, ['--version']);
  if (!process.env.LEAN && lean === 'lean' && probe.error?.code === 'ENOENT') {
    return t.skip('Lean not installed; set LEAN to run official integration checks');
  }
  success(probe);
  success(cli([example, output]));
  const actual = readFileSync(output, 'utf8');
  const expected = generateModule(readFileSync(join(root, example)), probe.stdout.trim(), [
    'LUAN_EXPORT Glancing health=100 shield=25',
    'LUAN_EXPORT Heavy health=75 shield=0',
    'LUAN_EXPORT Overkill health=0 shield=0',
  ].join('\n'));
  assert.equal(actual, expected);

  const file = join(scratch, 'trusted fixture.lean');
  const valid = '#eval IO.println "LUAN_EXPORT T x=1"\r\n';
  for (const [program, diagnostic] of [
    [valid + 'example : False := by exact True.intro\n', /Lean failed/],
    [valid + 'theorem unfinished : False := by sorry\n', /sorry/i],
    ['#eval 42\n', /no LUAN_EXPORT/],
    ['#eval IO.println "LUAN_EXPORT T x=1.5"\n', /safe decimal integer/],
  ]) {
    writeFileSync(file, program);
    const failed = cli([file, output]);
    assert.equal(failed.status, 1, failed.stdout + failed.stderr);
    assert.match(failed.stderr, diagnostic);
    assert.equal(readFileSync(output, 'utf8'), actual, 'failure replaced previous build');
  }
  writeFileSync(file, valid);
  success(cli([file, output]));
  assert.ok(readFileSync(output, 'utf8').includes(hash(valid)));
});
