// Run identical source through both checkers. No syntax conversion or fallbacks.
import { readFileSync, writeFileSync, mkdirSync, mkdtempSync, rmSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
process.chdir(fileURLToPath(new URL('..', import.meta.url)));
const source = readFileSync('examples/Shared.lean', 'utf8');
execFileSync(process.env.LEAN || 'lean', ['-DwarningAsError=true', '--stdin'], {input:source, stdio:['pipe','inherit','inherit']});
if (source.includes(']===]')) throw Error('unexpected string delimiter');
mkdirSync('.tools', {recursive:true});
const dir = mkdtempSync('.tools/cross-');
try {
  const runner = join(dir, 'run.luau');
  writeFileSync(runner, `local db = require("../../dist/luan").new()
db:run([===[${source}]===])
assert(db:evalNat("payout",40,2,5)==85)
print("Shared.lean passed both checkers")
`);
  execFileSync(process.env.LUAU || 'luau', [runner], {stdio:'inherit'});
} finally {
  rmSync(dir,{recursive:true,force:true});
}
