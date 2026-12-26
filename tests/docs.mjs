// Run every native example in both guides against the distributed ModuleScript.
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
process.chdir(fileURLToPath(new URL('..', import.meta.url)));
mkdirSync('.tools', {recursive:true});
const dir = mkdtempSync('.tools/docs-');
try {
  const runner = join(dir, 'docs.luau');
  const scripts = ['local luan = require("../../dist/luan")'];
  let count = 0;
  for (const guide of ['README.md', 'LUAN_AGENT.md']) {
    const source = readFileSync(guide, 'utf8');
    for (const [, lang, code] of source.matchAll(/^```(luau|lean)\n([\s\S]*?)^```/gm)) {
      const body = lang === 'lean' ? `db:run([==[${code}]==])` : code
        .replace(/^local luan = require\(game:.*$/m, '')
        .replace(/^local db = luan.new\(\)$/m, '');
      scripts.push(`do\nlocal db = luan.new()\n${body}\nend`);
      count++;
    }
  }
  if (!count) throw Error('No examples found');
  writeFileSync(runner, scripts.join('\n'));
  execFileSync(process.env.LUAU || 'luau', [runner], {stdio:['ignore','ignore','inherit']});
  console.log(`${count} documentation examples passed`);
} finally {
  rmSync(dir, {recursive:true,force:true});
}
