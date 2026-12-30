#!/usr/bin/env node
/**
 * wasm_zero_oracle_runner.mjs
 * Node V8 host bridge for the Zero-Oracle v2 Dual-WASM Hodge Turing Machine.
 * Enforces ZERO imports (`{}`) on both WebAssembly modules!
 * Reads one JSON command payload from stdin and writes JSON results to stdout.
 */
import fs from "node:fs";

const raw = fs.readFileSync(0, "utf8");
const req = JSON.parse(raw);

const l1Bytes = fs.readFileSync(req.layer1_wasm);
const l2Bytes = fs.readFileSync(req.layer2_wasm);

const { instance: l1 } = await WebAssembly.instantiate(l1Bytes, {});
const { instance: l2 } = await WebAssembly.instantiate(l2Bytes, {});

const m1 = new Int32Array(l1.exports.memory.buffer);
const m2 = new Int32Array(l2.exports.memory.buffer);

// Load universal P^5 polynomial ring algebra tables ONCE (independent of any variety!)
function loadI32(arr, byteOffset) {
  const off = byteOffset >> 2;
  for (let i = 0; i < arr.length; i++) m2[off + i] = arr[i] | 0;
}
loadI32(req.tables.DERIV4_TAB, 0x001000);
loadI32(req.tables.T_4_3, 0x003000);
loadI32(req.tables.T_5_3, 0x010000);
loadI32(req.tables.T_1_6, 0x026000);
loadI32(req.tables.T_2_6, 0x029000);
loadI32(req.tables.T_1_3, 0x033000);
loadI32(req.tables.T_2_2, 0x034000);

function writeL1Raw(xRaw) {
  const off = 0x1800 >> 2;
  for (let i = 0; i < 32; i++) m1[off + i] = (xRaw[i] || 0) | 0;
}

function writeL1Lut(lut) {
  const off = 0x1000 >> 2;
  for (let i = 0; i < 256; i++) m1[off + i] = lut[i] | 0;
}

function readL1Array(byteOffset, count) {
  const off = byteOffset >> 2;
  const out = [];
  for (let i = 0; i < count; i++) out.push(m1[off + i]);
  return out;
}

function copyTapeToL2() {
  const src = 0x4000 >> 2;
  for (let i = 0; i < 128; i++) m2[i] = m1[src + i];
}

function writeL2Problem(Gmod, Smod) {
  loadI32(Gmod, 0x040000);
  loadI32(Smod, 0x040400);
}

function readL2Status() {
  const s = 0x000200 >> 2;
  return {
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
  };
}

function readL2Cert(status) {
  const r = status.ideal_rank;
  const cs = status.active_rung === 1 ? 6 : 21;
  const dq = status.active_rung === 1 ? 56 : 21;
  const ideal = [];
  if (r > 0) {
    const off = 0x050000 >> 2;
    for (let i = 0; i < r * cs; i++) ideal.push(m2[off + i]);
  }
  const cofs = [];
  const ncof = r * dq;
  if (r > 0 && status.cofactor_bad_rows === 0) {
    const off = 0x051000 >> 2;
    for (let i = 0; i < ncof; i++) cofs.push(m2[off + i]);
  }
  const pivCols = [];
  if (status.cof_rank > 0 && status.cofactor_bad_rows === 0) {
    const off = 0x054000 >> 2;
    for (let i = 0; i < status.cof_rank; i++) pivCols.push(m2[off + i]);
  }
  return { cs, dq, ideal_flat: ideal, cofactors_flat: cofs, cof_piv_cols: pivCols };
}

// Optional custom LUT flashed by Master PyTorch harness
l1.exports.init_clean_baseline((req.seed ?? 20261230) | 0);
if (req.custom_lut && req.custom_lut.length === 256) {
  writeL1Lut(req.custom_lut);
  l1.exports.snapshot_baseline();
}

const results = [];
for (const job of req.jobs) {
  const t0 = performance.now();
  if (job.reset_before) {
    l1.exports.init_clean_baseline((job.seed ?? req.seed ?? 20261230) | 0);
    if (job.custom_lut && job.custom_lut.length === 256) {
      writeL1Lut(job.custom_lut);
      l1.exports.snapshot_baseline();
    }
  }
  if (job.override_sanity !== undefined) {
    l1.exports.override_sanity_bit(job.override_sanity | 0);
  }
  if (typeof job.noise_override_bp === "number") {
    l1.exports.set_noise_override(job.noise_override_bp | 0);
  }
  if (job.x_raw) {
    writeL1Raw(job.x_raw);
  }
  const fnvBefore = l1.exports.raw_bypass_fnv1a() >>> 0;
  const resetBefore = m1[0x5018 >> 2];
  const w0Head = readL1Array(0x0000, 16);

  let l1Ret = 0n;
  const ticks = job.ticks ?? 1;
  if (job.emit_mode === "loop_spin") {
    l1.exports.emit_loop_spin_bytecode();
    l1Ret = BigInt(job.l1_fuel ?? 1024);
  } else {
    for (let t = 0; t < ticks; t++) {
      l1Ret = l1.exports.step_neural_tm(
        BigInt(job.l1_fuel ?? 1024),
        (job.rung ?? 2) | 0,
        (job.fault_inject_gain ?? 1) | 0,
      );
    }
  }

  const fnvAfter = l1.exports.raw_bypass_fnv1a() >>> 0;
  const resetAfter = m1[0x5018 >> 2];
  const sanityBit = m1[0x500C >> 2];
  const modNeuronOut = m1[0x5010 >> 2];
  const wAfterHead = readL1Array(0x0000, 16);
  const wBaseHead = readL1Array(0x2000, 16);
  const xModHead = readL1Array(0x1880, 8);
  const yOutHead = readL1Array(0x1900, 8);

  let l2Ret = 0n;
  let status = null;
  let cert = null;
  if (!job.skip_l2) {
    copyTapeToL2();
    writeL2Problem(job.G_mod, job.Sigma_mod);
    l2Ret = l2.exports.run_vm(BigInt(job.l2_fuel ?? 5000000), BigInt(job.mod_p ?? 1000000007));
    status = readL2Status();
    if (l2Ret >= 0n) {
      cert = readL2Cert(status);
    }
  }

  results.push({
    id: job.id,
    fnv_before: fnvBefore,
    fnv_after: fnvAfter,
    raw_bypass_intact: fnvBefore === fnvAfter,
    reset_before: resetBefore,
    reset_after: resetAfter,
    sanity_bit_after: sanityBit,
    mod_neuron_out: modNeuronOut,
    l1_ret: Number(l1Ret),
    l2_ret: Number(l2Ret),
    trapped_out_of_fuel: !job.skip_l2 && l2Ret < 0n,
    w_before_head4: w0Head.slice(0, 4),
    w_after_head4: wAfterHead.slice(0, 4),
    w_matches_baseline: wAfterHead.every((v, i) => v === wBaseHead[i]),
    x_mod_head4: xModHead.slice(0, 4),
    y_out_head4: yOutHead.slice(0, 4),
    status,
    cert,
    elapsed_ms: Number((performance.now() - t0).toFixed(2)),
  });
}

process.stdout.write(JSON.stringify({ ok: true, results }));
