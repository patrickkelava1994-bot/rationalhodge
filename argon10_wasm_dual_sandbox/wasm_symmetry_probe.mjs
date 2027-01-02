
import fs from "node:fs";
const req = JSON.parse(fs.readFileSync(0, "utf8"));
const bytes = fs.readFileSync(req.wasm);
const mod = await WebAssembly.compile(bytes);
const imports = WebAssembly.Module.imports(mod);
const instance = await WebAssembly.instantiate(mod, {});
const ex = instance.exports;
let m = new Int32Array(ex.memory.buffer);
ex.init_clean_baseline(req.seed | 0);
if (req.lut && req.lut.length === 256) {
  for (let i = 0; i < 256; i++) m[(0x1000 >> 2) + i] = req.lut[i] | 0;
  ex.snapshot_baseline();
}
const W0 = Array.from(m.slice(0, 1024));
const lutNow = Array.from(m.slice(0x1000 >> 2, (0x1000 >> 2) + 256));
let s = (req.seed ^ 0x9E3779B9) >>> 0;
const rnd = () => { s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0; return s; };
const steps = [];
for (let t = 0; t < req.steps; t++) {
  m = new Int32Array(ex.memory.buffer);
  for (let i = 0; i < 32; i++) m[(0x1800 >> 2) + i] = (rnd() % 101) - 50;
  const mode = 1 + (rnd() % 6);
  const gain = req.gains[t % req.gains.length] | 0;
  const ret = ex.step_ntm_tm(1024n, mode, 1, gain);
  m = new Int32Array(ex.memory.buffer);
  steps.push({ mode, gain, ret: Number(ret), resets: m[0x5018 >> 2], mod_val: m[0x5010 >> 2],
               W: Array.from(m.slice(0, 1024)) });
}
process.stdout.write(JSON.stringify({ n_imports: imports.length, W0, lut: lutNow, steps }));
