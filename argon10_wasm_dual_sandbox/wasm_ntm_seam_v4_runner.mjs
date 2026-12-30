#!/usr/bin/env node
/**
 * wasm_ntm_seam_v4_runner.mjs
 * Node V8 host bridge for the Zero-Oracle v4 Dual-WASM NTM:
 *   - Elastic memory.grow (24 -> 200 pages for OP 12; 24 static pages for OP 11)
 *   - Full 64-bit i64 Antithesis trans-horizon tape (up to 10^16 + 3!)
 *   - Period-alone first-order Bloch 1D curve-seam smoothing solver (OP 12)
 * Strictly enforces ZERO WebAssembly imports (`{}`) on both modules!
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
l1.exports.init_clean_baseline((req.seed ?? 20261230) | 0);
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
    l1.exports.init_clean_baseline((job.seed ?? req.seed ?? 20261230) | 0);
    if (req.custom_lut && req.custom_lut.length === 256) {
      loadM1(req.custom_lut, 0x1000);
      l1.exports.snapshot_baseline();
    }
  }
  if (job.x_raw) loadM1(job.x_raw, 0x1800);
  const fnvBefore = l1.exports.raw_bypass_fnv1a() >>> 0;
  const resetBefore = m1[0x5018 >> 2];

  let ntmAttended = null;
  if (job.ntm_write_vec) {
    loadM1(job.ntm_write_vec, 0x1A00);
    l1.exports.ntm_write_slot(job.ntm_slot ?? 2, job.ntm_erase_q16 ?? 65536, 0x1A00);
    ntmAttended = l1.exports.ntm_attention_slot(0x1A00);
    l1.exports.ntm_read_head(ntmAttended);
  }
  const ntmReadHead = Array.from(m1.slice(0x6400 >> 2, (0x6400 >> 2) + 16));

  let l1Ret = 0n;
  if (job.emit_mode === "loop_spin") {
    l1.exports.emit_loop_spin_bytecode();
    l1Ret = 1024n;
  } else {
    l1Ret = l1.exports.step_ntm_tm(
      BigInt(job.l1_fuel ?? 1024),
      (job.mode_cmd ?? 1) | 0,
      (job.rung ?? 1) | 0,
      (job.fault_inject_gain ?? 1) | 0,
    );
  }

  const fnvAfter = l1.exports.raw_bypass_fnv1a() >>> 0;
  const resetAfter = m1[0x5018 >> 2];
  const sanityBit = m1[0x500C >> 2];

  // Copy emitted bytecode tape L1[0x4000..0x41FF] -> L2[0x0000..0x01FF]
  for (let i = 0; i < 128; i++) m2[i] = m1[(0x4000 >> 2) + i];

  if (job.G_mod) loadI32(job.G_mod, 0x040000);
  if (job.dG_mod) loadI32(job.dG_mod, 0x040200);
  if (job.Sigma_mod) loadI32(job.Sigma_mod, 0x040400);
  if (job.antithesis_d0_str !== undefined) {
    m2_64[0x042000 >> 3] = BigInt(job.antithesis_d0_str);
    m2_64[0x042008 >> 3] = BigInt(job.antithesis_s0_str);
  } else if (job.antithesis_d0 !== undefined) {
    m2[0x042000 >> 2] = job.antithesis_d0 | 0;
    m2[0x042004 >> 2] = job.antithesis_s0 | 0;
  }

  let l2Ret = 0n;
  let status = null;
  let seamCert = null;
  let blochCert = null;
  let antithesisI64Out = null;

  if (!job.skip_l2) {
    l2Ret = l2.exports.run_vm(BigInt(job.l2_fuel ?? 5000000), BigInt(job.mod_p ?? 1000000007));
    // CRITICAL: Refresh typed-array views after potential memory.grow!
    refreshL2Views();
    const s = 0x000200 >> 2;
    status = {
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
      bloch_rank: m2[s + 15],
      bloch_bad_rows: m2[s + 16],
      bloch_valid: m2[s + 17] === 1,
      bloch_num_cols: m2[s + 18],
      zero_order_valid: m2[s + 19] === 1,
    };

    if ((status.active_rung === 3 && status.cert_emitted_valid) || (status.active_rung === 12 && status.zero_order_valid)) {
      const idOff = 0x050000 >> 2;
      const cfOff = 0x051000 >> 2;
      const pvOff = 0x054000 >> 2;
      const rkQ = status.ideal_rank - 2;
      seamCert = {
        rk_q: rkQ,
        L0: Array.from(m2.slice(idOff, idOff + 6)),
        L1: Array.from(m2.slice(idOff + 6, idOff + 12)),
        Q2: Array.from(m2.slice(idOff + 12, idOff + 33)),
        Q2b: rkQ === 2 ? Array.from(m2.slice(idOff + 33, idOff + 54)) : new Array(21).fill(0),
        A3: Array.from(m2.slice(cfOff, cfOff + 56)),
        B3: Array.from(m2.slice(cfOff + 56, cfOff + 112)),
        C2: Array.from(m2.slice(cfOff + 112, cfOff + 133)),
        D2: rkQ === 2 ? Array.from(m2.slice(cfOff + 133, cfOff + 154)) : new Array(21).fill(0),
        cof_piv_cols: Array.from(m2.slice(pvOff, pvOff + status.cof_rank)),
      };
    }

    if (status.active_rung === 12 && status.bloch_valid) {
      const xiOff = 0x052000 >> 2;
      const rkQ = status.ideal_rank - 2;
      const baseAb = 112 + rkQ * 21;
      const xi = Array.from(m2.slice(xiOff, xiOff + status.bloch_num_cols));
      blochCert = {
        rk_q: rkQ,
        dA3: xi.slice(0, 56),
        dB3: xi.slice(56, 112),
        Gamma_a: xi.slice(112, 133),
        Gamma_b: rkQ === 2 ? xi.slice(133, 154) : new Array(21).fill(0),
        dL0: xi.slice(baseAb, baseAb + 6),
        dL1: xi.slice(baseAb + 6, baseAb + 12),
        bloch_piv_cols: Array.from(m2.slice(0x054800 >> 2, (0x054800 >> 2) + status.bloch_rank)),
      };
    }

    if (status.active_rung === 11) {
      const hops = m2[0x055100 >> 2];
      const exactOk = m2[0x055104 >> 2] === 1;
      const log = [];
      for (let h = 0; h < hops; h++) {
        const hb = (0x055200 >> 3) + h * 8;
        log.push({
          plane_d: m2_64[hb + 0].toString(),
          plane_s: m2_64[hb + 1].toString(),
          q: m2_64[hb + 2].toString(),
          tau_after: m2_64[hb + 3].toString(),
          delta_before: m2_64[hb + 4].toString(),
          is_floor_hop: m2_64[hb + 5] === 1n,
        });
      }
      antithesisI64Out = {
        hops,
        exact_ok: exactOk,
        d_reconstructed: m2_64[0x055108 >> 3].toString(),
        s_reconstructed: m2_64[0x055110 >> 3].toString(),
        delta_reconstructed: m2_64[0x055118 >> 3].toString(),
        anchor_delta: m2_64[0x055120 >> 3].toString(),
        tape_log: log,
      };
    }
  }

  results.push({
    id: job.id,
    raw_bypass_intact: fnvBefore === fnvAfter,
    reset_before: resetBefore,
    reset_after: resetAfter,
    sanity_bit_after: sanityBit,
    ntm_attended_slot: ntmAttended,
    ntm_read_head: ntmReadHead,
    l1_ret: Number(l1Ret),
    l2_ret: Number(l2Ret),
    trapped_out_of_fuel: !job.skip_l2 && l2Ret < 0n,
    status,
    seam_cert: seamCert,
    bloch_cert: blochCert,
    antithesis_i64_out: antithesisI64Out,
    elapsed_ms: Number((performance.now() - t0).toFixed(2)),
  });
}

process.stdout.write(JSON.stringify({ ok: true, results }));
