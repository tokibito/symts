// 依存なしの静的サーバー。npm run demo から起動します。
import { createServer } from 'node:http';
import { readFile } from 'node:fs/promises';
import { extname, join, normalize, sep } from 'node:path';
import { fileURLToPath } from 'node:url';
const root = fileURLToPath(new URL('..', import.meta.url)), port = Number(process.env.PORT ?? 8080);
const types = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8' };
createServer(async (req, res) => {
  const p = decodeURIComponent(new URL(req.url, 'http://x').pathname), f = normalize(join(root, p === '/' ? 'examples/index.html' : p));
  if (p === '/') { res.writeHead(302, { location: '/examples/index.html' }); return res.end(); }
  if (!f.startsWith(join(root, 'examples') + sep) && !f.startsWith(join(root, 'dist') + sep)) { res.writeHead(404); return res.end(); }
  try { const b = await readFile(f); res.writeHead(200, { 'content-type': types[extname(f)] ?? 'application/octet-stream' }); res.end(b); } catch { res.writeHead(404); res.end(); }
}).listen(port, '127.0.0.1', () => console.log(`http://localhost:${port}/`));
