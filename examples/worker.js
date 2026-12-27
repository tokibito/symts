import { Session, format, toMathML } from '../dist/index.js';
const session = new Session();
onmessage = ({ data: { id, src } }) => {
  const t = performance.now();
  try { const v = session.run(src); postMessage({ id, text: format(v), mathml: toMathML(v), ms: Math.round(performance.now() - t) }); } catch (e) { postMessage({ id, error: e.message }); }
};
