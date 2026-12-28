// GitHub Pages 用に、デモと dist をまとめて _site/ に出力します。npm run build:site から起動します。
import { cp, mkdir, readFile, rm, writeFile } from 'node:fs/promises';
const root = new URL('../', import.meta.url), site = new URL('_site/', root);
await rm(site, { recursive: true, force: true });
await mkdir(site);
await cp(new URL('examples/index.html', root), new URL('index.html', site));
await cp(new URL('dist/', root), new URL('dist/', site), { recursive: true, filter: f => !f.endsWith('.d.ts') });
// 公開先では worker.js と dist/ が同じ階層に並ぶため、読み込み先を書き換えます。
const src = await readFile(new URL('examples/worker.js', root), 'utf8'), out = src.replace("'../dist/index.js'", "'./dist/index.js'");
if (out === src) throw new Error('examples/worker.js に ../dist/index.js の読み込みが見つかりません');
await writeFile(new URL('worker.js', site), out);
