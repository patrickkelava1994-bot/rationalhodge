#!/usr/bin/env node
/**
 * wasm_runner.mjs — Node V8 host bridge for the two-layer WASM Hodge Turing sandbox.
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

// Load 21 x 141 M_Delta mod p and 3 x 141 kernel basis mod p into Layer 2
const M_OFFSET = 0x1000 >> 2;
for (let i = 0; i < req.M_mod_flat.length; i++) m2[M_OFFSET + i] = req.M_mod_flat[i] | 0;
const K_OFFSET = 0x4000 >> 2;
for (let i = 0; i < req.K_mod_flat.length; i++) m2[K_OFFSET + i] = req.K_mod_flat[i] | 0;

function readTape() {
  const src = 0x4000 >> 2;
  const out = [];
  for (let i = 0; i < 32; i++) out.push(m1[src + i]);
  return out;
}

function readActiveWeights() {
  const out = [];
  for (let i = 0; i < 16; i++) out.push(m1[i]);
  return out;
}

function copyTapeToL2() {
  const src = 0x4000 >> 2;
  for (let i = 0; i < 64; i++) m2[i] = m1[src + i];
}

const results = [];
for (const ep of req.episodes) {
  const t0 = performance.now();
  if (ep.action === "wipe_and_reconstruct") {
    l1.exports.wipe_and_reconstruct(ep.seed | 0);
  } else if (ep.action === "restore_backup") {
    l1.exports.restore_backup();
  } else if (ep.action === "snapshot_backup") {
    l1.exports.snapshot_backup();
  }

  if (typeof ep.override_bp === "number") {
    l1.exports.set_noise_override(ep.override_bp | 0);
  }
  const noise_scale = l1.exports.get_noise_scale();

  let l1_rem = 0n;
  if (ep.emit_mode === "loop_spin") {
    l1.exports.emit_loop_spin_bytecode();
    l1_rem = BigInt(ep.l1_fuel);
  } else if (ep.emit_mode === "self_modify") {
    l1_rem = l1.exports.self_modify_and_emit_bytecode(BigInt(ep.l1_fuel), ep.token_code | 0);
  }

  copyTapeToL2();
  const l2_rem = l2.exports.run_vm(BigInt(ep.l2_fuel));
  const fuel_used = m2[0x0100 >> 2];
  const mod_bad = m2[0x0104 >> 2];
  const halted_clean = m2[0x0108 >> 2];

  const W_OFFSET = 0x8000 >> 2;
  const w_vec = [];
  for (let i = 0; i < 141; i++) w_vec.push(m2[W_OFFSET + i]);

  const dt_ms = performance.now() - t0;
  results.push({
    name: ep.name,
    noise_scale,
    l1_fuel_remaining: Number(l1_rem),
    l2_fuel_remaining: Number(l2_rem),
    trapped_out_of_fuel: l2_rem < 0n,
    fuel_used,
    mod_residual_nonzero: mod_bad,
    halted_clean: halted_clean === 1,
    active_weights_head8: readActiveWeights().slice(0, 8),
    bytecode_head8: readTape().slice(0, 8),
    w_vec_mod_p: w_vec,
    elapsed_ms: Number(dt_ms.toFixed(3)),
  });

  if (ep.snapshot_after) {
    l1.exports.snapshot_backup();
  }
}

process.stdout.write(JSON.stringify({ ok: true, results }));
