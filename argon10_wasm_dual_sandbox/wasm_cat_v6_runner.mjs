import fs from "node:fs";
const req = JSON.parse(fs.readFileSync(0, "utf8"));
const bytes = fs.readFileSync(req.wasm_path);
const { instance } = await WebAssembly.instantiate(bytes, {});
const m = new Int32Array(instance.exports.memory.buffer);
const tOff = 0x001000 >> 2;
for (let i = 0; i < req.T2_10.length; i++) m[tOff + i] = req.T2_10[i] | 0;
const sOff = 0x080000 >> 2;
const out = [];
for (const job of req.jobs) {
  for (let i = 0; i < job.socle.length; i++) m[sOff + i] = job.socle[i] | 0;
  const rk = instance.exports.assemble_and_rank_catalecticant(21, 3003, BigInt(job.p));
  out.push({ id: job.id, wasm_cat_rk: rk });
}
process.stdout.write(JSON.stringify({ ok: true, results: out }));
