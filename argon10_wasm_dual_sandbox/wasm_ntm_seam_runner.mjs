#!/usr/bin/env node
/**
 * wasm_ntm_seam_runner.mjs
 * Node V8 host bridge for the Zero-Oracle v3 Dual-WASM NTM Seam & Universal Floor VM.
 * Strictly enforces ZERO WebAssembly imports (`{}`) on both modules!
 */
import fs from "node:fs";

const req = JSON.parse(fs.readFileSync(0, "utf8"));
const l1Bytes = fs.readFileSync(req.layer1_wasm);
const l2Bytes = fs.readFileSync(req.layer2_wasm);

const { instance: l1 } = await WebAssembly.instantiate(l1Bytes, {});
const { instance: l2 } = await WebAssembly.instantiate(l2Bytes, {});

const m1 = new Int32Array(l1.exports.memory.buffer);
const m2 = new Int32Array(l2.exports.memory.buffer);

function loadI32(arr, byteOffset) {
  const off = byteOffset >> 2;
  for (let i = 0; i < arr.length; i++) m2[off + i] = arr[i] | 0;
}
function loadM1(arr, byteOffset) {
  const off = byteOffset >> 2;
  for (let i = 0; i < arr.length; i++) m1[off + i] = arr[i] | 0;
}

if (req.tables) {
  loadI32(req.tables.DERIV4_TAB, 0x001000);
  loadI32(req.tables.T_4_3, 0x003000);
  loadI32(req.tables.T_5_3, 0x010000);
  loadI32(req.tables.T_1_6, 0x026000);
  loadI32(req.tables.T_2_6, 0x029000);
  loadI32(req.tables.T_1_3, 0x033000);
  loadI32(req.tables.T_2_2, 0x034000);
  loadI32(req.tables.T_1_1, 0x035000);
}

l1.exports.init_clean_baseline((req.seed ?? 20261230) | 0);
if (req.custom_lut && req.custom_lut.length === 256) {
  loadM1(req.custom_lut, 0x1000);
  l1.exports.snapshot_baseline();
}

const results = [];
for (const job of req.jobs) {
  const t0 = performance.now();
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

  // Optional NTM write/read attention test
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
  if (job.Sigma_mod) loadI32(job.Sigma_mod, 0x040400);
  if (job.antithesis_d0 !== undefined) {
    m2[0x042000 >> 2] = job.antithesis_d0 | 0;
    m2[0x042004 >> 2] = job.antithesis_s0 | 0;
  }

  let l2Ret = 0n;
  let status = null;
  let seamCert = null;
  let antithesisOut = null;
  if (!job.skip_l2) {
    l2Ret = l2.exports.run_vm(BigInt(job.l2_fuel ?? 5000000), BigInt(job.mod_p ?? 1000000007));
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
    };
    if (status.active_rung === 3 && status.cert_emitted_valid) {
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
    if (status.active_rung === 10) {
      const aOff = 0x055100 >> 2;
      const hops = m2[aOff + 0];
      const log = [];
      for (let h = 0; h < hops; h++) {
        const hb = (0x055200 >> 2) + h * 8;
        log.push({
          plane_d: m2[hb + 0],
          plane_s: m2[hb + 1],
          q: m2[hb + 2],
          tau_after: m2[hb + 3],
          delta_before: m2[hb + 4],
          is_floor_hop: m2[hb + 5] === 1,
        });
      }
      antithesisOut = {
        hops,
        d_reconstructed: m2[aOff + 1],
        s_reconstructed: m2[aOff + 2],
        delta_reconstructed: m2[aOff + 3],
        anchor_delta: m2[aOff + 4],
        exact_ok: m2[aOff + 5] === 1,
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
    antithesis_out: antithesisOut,
    elapsed_ms: Number((performance.now() - t0).toFixed(2)),
  });
}

process.stdout.write(JSON.stringify({ ok: true, results }));