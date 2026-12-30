#!/usr/bin/env node
/**
 * wasm_ntm_seam_v5_runner.mjs
 * Zero-import {} Dual-WASM v5 runner supporting:
 *   - OP 13: Generalized multi-hop (rk_1 in {1,2}, rk_q in {1,2,3}) + J_G(8)==1197 wall guard
 *   - OP 14: Out-of-core 4-KiB ring-tile streaming beyond 4 GiB (2^32 bytes) in 24 static pages
 */
import fs from "node:fs";

const req = JSON.parse(fs.readFileSync(0, "utf8"));
const l1Bytes = fs.readFileSync(req.layer1_wasm);
const l2Bytes = fs.readFileSync(req.layer2_wasm);

const { instance: l1 } = await WebAssembly.instantiate(l1Bytes, {});
let l2 = (await WebAssembly.instantiate(l2Bytes, {})).instance;

let m1 = new Int32Array(l1.exports.memory.buffer);
let m2 = new Int32Array(l2.exports.memory.buffer);
let m2_64 = new BigInt64Array(l2.exports.memory.buffer);

function refreshL2Views() {
  m2 = new Int32Array(l2.exports.memory.buffer);
  m2_64 = new BigInt64Array(l2.exports.memory.buffer);
}

function loadI32(arr, byteOffset) {
  const off = byteOffset >> 2;
  for (let i = 0; i < arr.length; i++) m2[off + i] = arr[i] | 0;
}

function loadM1(arr, byteOffset) {
  const off = byteOffset >> 2;
  for (let i = 0; i < arr.length; i++) m1[off + i] = arr[i] | 0;
}

function loadTables() {
  if (!req.tables) return;
  loadI32(req.tables.DERIV4_TAB, 0x001000);
  loadI32(req.tables.T_4_3, 0x003000);
  loadI32(req.tables.T_5_3, 0x010000);
  loadI32(req.tables.T_1_6, 0x026000);
  loadI32(req.tables.T_2_6, 0x029000);
  loadI32(req.tables.T_1_3, 0x033000);
  loadI32(req.tables.T_2_2, 0x034000);
  loadI32(req.tables.T_1_1, 0x035000);
}

loadTables();
l1.exports.init_clean_baseline((req.seed ?? 202612305) | 0);
if (req.custom_lut && req.custom_lut.length === 256) {
  loadM1(req.custom_lut, 0x1000);
  l1.exports.snapshot_baseline();
}

const results = [];
for (const job of req.jobs) {
  const t0 = performance.now();
  if (job.fresh_l2) {
    l2 = (await WebAssembly.instantiate(l2Bytes, {})).instance;
    refreshL2Views();
    if (job.load_tables !== false) loadTables();
  }
  if (job.reset_before) {
    l1.exports.init_clean_baseline((job.seed ?? req.seed ?? 202612305) | 0);
    if (req.custom_lut && req.custom_lut.length === 256) {
      loadM1(req.custom_lut, 0x1000);
      l1.exports.snapshot_baseline();
    }
  }
  if (job.x_raw) loadM1(job.x_raw, 0x1800);
  const fnvBefore = l1.exports.raw_bypass_fnv1a() >>> 0;

  const l1Ret = l1.exports.step_ntm_tm(
    BigInt(job.l1_fuel ?? 1024),
    (job.mode_cmd ?? 5) | 0,
    (job.rung ?? 1) | 0,
    (job.fault_inject_gain ?? 1) | 0,
  );
  const fnvAfter = l1.exports.raw_bypass_fnv1a() >>> 0;

  for (let i = 0; i < 128; i++) m2[i] = m1[(0x4000 >> 2) + i];

  if (job.G_mod) loadI32(job.G_mod, 0x040000);
  if (job.Sigma_mod) loadI32(job.Sigma_mod, 0x040400);
  if (job.stream_tile) loadI32(job.stream_tile, 0x038000);
  if (job.stream_num_tiles !== undefined) {
    m2[0x042010 >> 2] = job.stream_num_tiles | 0;
    m2[0x042014 >> 2] = job.stream_step_mult | 0;
  }

  const l2Ret = l2.exports.run_vm(BigInt(job.l2_fuel ?? 8000000), BigInt(job.mod_p ?? 1000000007));
  refreshL2Views();

  const s = 0x000200 >> 2;
  const status = {
    fuel_used: m2[s + 0],
    halted_clean: m2[s + 1] === 1,
    active_rung: m2[s + 2],
    ideal_rank: m2[s + 3],
    cofactor_bad_rows: m2[s + 4],
    cert_emitted_valid: m2[s + 5] === 1,
    jac_rank: m2[s + 6],
    ideal_piv_mask: m2[s + 7],
    cof_num_cols: m2[s + 8],
    cof_rank: m2[s + 9],
    reset_halted: m2[s + 10] === 1,
    mod_p: m2[s + 11],
    init_pages: m2[s + 12],
    grown_pages: m2[s + 13],
    peak_pages: m2[s + 14],
    wall_hit_flag: m2[s + 20] === 1,
    stream_digest_mod_p: m2[s + 21] >>> 0,
    stream_tiles: m2[s + 22] >>> 0,
    rk1_out: m2[s + 23],
  };

  let multihopCert = null;
  if (status.active_rung === 13 && status.cert_emitted_valid) {
    const rk1 = status.rk1_out;
    const rkQ = status.ideal_rank - rk1;
    const idOff = 0x050000 >> 2;
    const cfOff = 0x051000 >> 2;
    const Ls = [];
    for (let k = 0; k < rk1; k++) Ls.push(Array.from(m2.slice(idOff + k * 6, idOff + (k + 1) * 6)));
    const qBase = idOff + rk1 * 6;
    const Qs = [];
    for (let k = 0; k < rkQ; k++) Qs.push(Array.from(m2.slice(qBase + k * 21, qBase + (k + 1) * 21)));
    const As = [];
    for (let k = 0; k < rk1; k++) As.push(Array.from(m2.slice(cfOff + k * 56, cfOff + (k + 1) * 56)));
    const cBase = cfOff + rk1 * 56;
    const Cs = [];
    for (let k = 0; k < rkQ; k++) Cs.push(Array.from(m2.slice(cBase + k * 21, cBase + (k + 1) * 21)));
    multihopCert = { rk1, rk_q: rkQ, Ls, Qs, As, Cs };
  }

  let streamOut = null;
  if (status.active_rung === 14 && status.cert_emitted_valid) {
    streamOut = {
      tiles_streamed: status.stream_tiles,
      virtual_bytes_streamed: m2_64[0x055130 >> 3].toString(),
      digest_mod_p: status.stream_digest_mod_p,
      init_pages: status.init_pages,
      grown_pages: status.grown_pages,
      peak_pages: status.peak_pages,
    };
  }

  results.push({
    id: job.id,
    raw_bypass_intact: fnvBefore === fnvAfter,
    l1_ret: Number(l1Ret),
    l2_ret: Number(l2Ret),
    status,
    multihop_cert: multihopCert,
    stream_out: streamOut,
    elapsed_ms: Number((performance.now() - t0).toFixed(2)),
  });
}

process.stdout.write(JSON.stringify({ ok: true, results }));
