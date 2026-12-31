#!/usr/bin/env node
// wasm_hypergraph_ext_runner.mjs — Zero-import V8 host runner for Layer-1/2 v3 Hypergraph Dijkstra
import fs from "node:fs";

const payload = JSON.parse(fs.readFileSync(0, "utf8"));
const l1Bytes = fs.readFileSync(payload.layer1_wasm);
const l2Bytes = fs.readFileSync(payload.layer2_wasm);

const { instance: l1 } = await WebAssembly.instantiate(l1Bytes, {});
const { instance: l2 } = await WebAssembly.instantiate(l2Bytes, {});

const mem1 = new DataView(l1.exports.memory.buffer);
const mem2 = new DataView(l2.exports.memory.buffer);
const u8_1 = new Uint8Array(l1.exports.memory.buffer);
const u8_2 = new Uint8Array(l2.exports.memory.buffer);

// Flash programmable 256-entry Q16.16 Siegert-Pade-Gabor activation LUT (0x1000..0x13FF)
const actLut = payload.act_lut_256 || Array.from({ length: 256 }, (_, i) => (i - 128) * 512);
for (let i = 0; i < 256; i++) {
  mem1.setInt32(0x1000 + 4 * i, actLut[i] | 0, true);
}
for (let i = 0; i < 32; i++) {
  mem1.setUint32(0x1800 + 4 * i, (1000 + i) >>> 0, true);
}
l1.exports.snapshot_baseline();
const fnvBefore = l1.exports.raw_bypass_fnv1a();

const results = [];
for (const ep of payload.episodes) {
  const numQ = ep.num_quotients;
  l1.exports.init_quotient_router(numQ, ep.bypass_gate_q16 ?? 32768, ep.triv_thresh_q16 ?? 24576);

  for (const item of ep.streams) {
    const seq = item.raw_stream;
    let reset = 1;
    let foldedQ = 0;
    for (let start = 0; start < Math.max(1, seq.length); start += 512) {
      const chunk = seq.slice(start, start + 512);
      for (let i = 0; i < chunk.length; i++) {
        mem1.setInt32(0x6000 + 4 * i, chunk[i] | 0, true);
      }
      foldedQ = l1.exports.fold_stream_chunk(chunk.length, reset);
      reset = 0;
    }
    const qId = item.quotient_id !== undefined ? item.quotient_id : foldedQ;
    l1.exports.triage_quotient_fiber(
      qId,
      item.represents_infinite_family ? 1 : 0,
      item.shallow_refutation_obstruction | 0,
      item.shallow_trivial_witness_ok | 0,
      item.argon10_margin_q16 | 0,
      item.estimated_deep_fuel ?? 512
    );
  }

  const fnvAfter = l1.exports.raw_bypass_fnv1a();
  if (fnvBefore !== fnvAfter) {
    throw new Error("Fenced raw bypass x_raw[32] integrity violation!");
  }

  const tgtBig = BigInt(ep.target_goal_mask_str);
  const tgtLo = Number(tgtBig & 0xffffffffn) | 0;
  const tgtHi = Number((tgtBig >> 32n) & 0xffffffffn) | 0;
  l1.exports.emit_hypergraph_bytecode(tgtLo, tgtHi, ep.hyperedges.length);

  // Copy 32x16B bytecode tape (0x4000 -> 0x000000) and triage tables (0x6900..0x6AFF -> 0x900100..0x9002FF)
  u8_2.set(u8_1.subarray(0x4000, 0x4200), 0x000000);
  mem2.setInt32(0x900000, numQ, true);
  mem2.setBigUint64(0x900008, mem1.getBigUint64(0x6810, true), true);
  u8_2.set(u8_1.subarray(0x6900, 0x6b00), 0x900100);

  for (let idx = 0; idx < ep.hyperedges.length; idx++) {
    const e = ep.hyperedges[idx];
    const wf = ((e.weight & 0xffff) | ((e.is_nontrivial_edge ? 1 : 0) << 16)) | 0;
    mem2.setBigUint64(0x900800 + 16 * idx, BigInt(e.tail_mask_str), true);
    mem2.setInt32(0x900800 + 16 * idx + 8, e.head | 0, true);
    mem2.setInt32(0x900800 + 16 * idx + 12, wf, true);
  }

  const fuelUsed = l2.exports.run_vm(ep.l2_fuel ?? 512);
  const nodeStatus = [];
  const nodeBaseCost = [];
  const dist = [];
  const parentEdge = [];
  for (let v = 0; v < numQ; v++) {
    nodeStatus.push(mem1.getInt32(0x6900 + 4 * v, true));
    nodeBaseCost.push(mem1.getInt32(0x6a00 + 4 * v, true));
    dist.push(mem2.getInt32(0x900300 + 4 * v, true));
    parentEdge.push(mem2.getInt32(0x900400 + 4 * v, true));
  }

  results.push({
    name: ep.name,
    fuel_used: fuelUsed,
    fuel_saved_by_skip: mem1.getInt32(0x680c, true),
    infinite_fiber_mask_str: mem1.getBigUint64(0x6810, true).toString(),
    node_status: nodeStatus,
    node_base_cost: nodeBaseCost,
    dist,
    parent_edge: parentEdge,
    max_target_cost: mem2.getInt32(0x900050, true),
    relax_steps: mem2.getInt32(0x900054, true),
    soundness_conflict: mem2.getInt32(0x900058, true),
    covers_infinite: mem2.getInt32(0x90005c, true),
    non_refutable: mem2.getInt32(0x900060, true),
    zero_nontrivial_bases: mem2.getInt32(0x900064, true),
    all_targets_finite: mem2.getInt32(0x900068, true),
    cert_infinite_collapsed_to_finite: mem2.getInt32(0x90006c, true),
    v2_status_cert_0x0214: mem2.getInt32(0x000214, true),
  });
}

process.stdout.write(JSON.stringify({ ok: true, results }, null, 2) + "\n");