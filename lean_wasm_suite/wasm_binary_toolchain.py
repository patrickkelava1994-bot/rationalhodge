"""
wasm_binary_toolchain.py
========================
Zero-dependency W3C WebAssembly 1.0 (.wat + .wasm) Binary Compiler, Validator,
Spec-Compliant Bytecode Virtual Machine, and Builder for:
  - layer1_quotient_triage_v3.{wat,wasm} (2 pages = 128 KiB, {} imports)
  - layer2_hypergraph_algebra_vm_v3.{wat,wasm} (32 pages = 2.0 MiB, {} imports)
"""
from __future__ import annotations

import struct
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

VALTYPE_I32 = 0x7F
VALTYPE_I64 = 0x7E
BLOCKTYPE_VOID = 0x40
NAME_TO_TYPE = {"i32": VALTYPE_I32, "i64": VALTYPE_I64, "void": BLOCKTYPE_VOID}
INF_DIST = 1073741823  # 2^30 - 1

OPCODES: dict[str, int] = {
    "unreachable": 0x00, "nop": 0x01, "block": 0x02, "loop": 0x03, "if": 0x04,
    "else": 0x05, "end": 0x0B, "br": 0x0C, "br_if": 0x0D, "return": 0x0F,
    "call": 0x10, "drop": 0x1A, "select": 0x1B, "local.get": 0x20,
    "local.set": 0x21, "local.tee": 0x22, "i32.load": 0x28, "i64.load": 0x29,
    "i32.store": 0x36, "i64.store": 0x37, "i32.const": 0x41, "i64.const": 0x42,
    "i32.eqz": 0x45, "i32.eq": 0x46, "i32.ne": 0x47, "i32.lt_s": 0x48,
    "i32.lt_u": 0x49, "i32.gt_s": 0x4A, "i32.gt_u": 0x4B, "i32.le_s": 0x4C,
    "i32.le_u": 0x4D, "i32.ge_s": 0x4E, "i32.ge_u": 0x4F, "i64.eqz": 0x50,
    "i64.eq": 0x51, "i64.ne": 0x52, "i64.lt_s": 0x53, "i64.lt_u": 0x54,
    "i64.gt_s": 0x55, "i64.gt_u": 0x56, "i64.le_s": 0x57, "i64.le_u": 0x58,
    "i64.ge_s": 0x59, "i64.ge_u": 0x5A, "i32.add": 0x6A, "i32.sub": 0x6B,
    "i32.mul": 0x6C, "i32.div_s": 0x6D, "i32.div_u": 0x6E, "i32.rem_s": 0x6F,
    "i32.rem_u": 0x70, "i32.and": 0x71, "i32.or": 0x72, "i32.xor": 0x73,
    "i32.shl": 0x74, "i32.shr_s": 0x75, "i32.shr_u": 0x76, "i64.add": 0x7C,
    "i64.sub": 0x7D, "i64.mul": 0x7E, "i64.div_s": 0x7F, "i64.div_u": 0x80,
    "i64.rem_s": 0x81, "i64.rem_u": 0x82, "i64.and": 0x83, "i64.or": 0x84,
    "i64.xor": 0x85, "i64.shl": 0x86, "i64.shr_s": 0x87, "i64.shr_u": 0x88,
    "i32.wrap_i64": 0xA7, "i64.extend_i32_s": 0xAC, "i64.extend_i32_u": 0xAD,
}
INV_OPCODES = {v: k for k, v in OPCODES.items()}


def encode_uleb128(val: int) -> bytes:
    if val < 0:
        raise ValueError(f"ULEB128 requires non-negative integer, got {val}")
    out = bytearray()
    while True:
        b = val & 0x7F
        val >>= 7
        if val != 0:
            out.append(b | 0x80)
        else:
            out.append(b)
            break
    return bytes(out)


def decode_uleb128(buf: bytes, pos: int) -> tuple[int, int]:
    res, shift = 0, 0
    while True:
        b = buf[pos]
        pos += 1
        res |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return res, pos
        shift += 7


def encode_sleb128(val: int, bits: int = 32) -> bytes:
    if bits == 32:
        val = ((val + (1 << 31)) & 0xFFFFFFFF) - (1 << 31)
    elif bits == 64:
        val = ((val + (1 << 63)) & 0xFFFFFFFFFFFFFFFF) - (1 << 63)
    out = bytearray()
    more = True
    while more:
        b = val & 0x7F
        val >>= 7
        sign_bit = (b & 0x40) != 0
        if (val == 0 and not sign_bit) or (val == -1 and sign_bit):
            more = False
        else:
            b |= 0x80
        out.append(b)
    return bytes(out)


def decode_sleb128(buf: bytes, pos: int, bits: int = 32) -> tuple[int, int]:
    res, shift = 0, 0
    while True:
        b = buf[pos]
        pos += 1
        res |= (b & 0x7F) << shift
        shift += 7
        if (b & 0x80) == 0:
            if shift < bits and (b & 0x40) != 0:
                res |= -(1 << shift)
            if bits == 32:
                res = ((res + (1 << 31)) & 0xFFFFFFFF) - (1 << 31)
            elif bits == 64:
                res = ((res + (1 << 63)) & 0xFFFFFFFFFFFFFFFF) - (1 << 63)
            return res, pos


def _section(sec_id: int, payload: bytes) -> bytes:
    return bytes([sec_id]) + encode_uleb128(len(payload)) + payload


@dataclass
class WasmFuncDef:
    name: str
    export_name: str | None
    params: list[tuple[str, str]]
    results: list[str]
    locals_decl: list[tuple[str, str]]
    instrs: list[tuple[Any, ...]]


class WasmModuleBuilder:
    def __init__(self, memory_pages: int, export_memory_name: str = "memory") -> None:
        self.memory_pages = int(memory_pages)
        self.export_memory_name = export_memory_name
        self.funcs: list[WasmFuncDef] = []

    def add_func(
        self,
        name: str,
        params: Sequence[tuple[str, str]],
        results: Sequence[str],
        locals_decl: Sequence[tuple[str, str]],
        instrs: Sequence[tuple[Any, ...]],
        export_name: str | None = None,
    ) -> None:
        self.funcs.append(
            WasmFuncDef(name, export_name, list(params), list(results), list(locals_decl), list(instrs))
        )

    def to_wat(self) -> str:
        lines = ["(module", f'  (memory (export "{self.export_memory_name}") {self.memory_pages})']
        for fn in self.funcs:
            hdr = f"  (func ${fn.name}" + (f' (export "{fn.export_name}")' if fn.export_name else "")
            for pn, pt in fn.params:
                hdr += f" (param ${pn} {pt})"
            for rt in fn.results:
                hdr += f" (result {rt})"
            lines.append(hdr)
            for ln, lt in fn.locals_decl:
                lines.append(f"    (local ${ln} {lt})")
            indent = 2
            for ins in fn.instrs:
                op = ins[0]
                if op in ("else", "end"):
                    indent = max(2, indent - 1)
                pad = "  " * indent
                if op in ("block", "loop", "if"):
                    bt = ins[1] if len(ins) > 1 else "void"
                    rp = f" (result {bt})" if bt in ("i32", "i64") else ""
                    lb = f" ${ins[2]}" if len(ins) > 2 and isinstance(ins[2], str) else ""
                    lines.append(f"{pad}{op}{lb}{rp}")
                    indent += 1
                elif op in ("else", "end"):
                    lines.append(f"{pad}{op}")
                    if op == "else":
                        indent += 1
                elif op in ("local.get", "local.set", "local.tee"):
                    lines.append(f"{pad}{op} ${ins[1]}")
                elif op == "call":
                    lines.append(f"{pad}call ${ins[1]}")
                elif op in ("br", "br_if"):
                    t = f"${ins[1]}" if isinstance(ins[1], str) else str(ins[1])
                    lines.append(f"{pad}{op} {t}")
                elif op in ("i32.const", "i64.const"):
                    lines.append(f"{pad}{op} {ins[1]}")
                elif op in ("i32.load", "i64.load", "i32.store", "i64.store"):
                    off = ins[2] if len(ins) > 2 else 0
                    lines.append(f"{pad}{op}" + (f" offset={off}" if off else ""))
                else:
                    lines.append(f"{pad}{op}")
            lines.append("  )")
        lines.append(")")
        return "\n".join(lines) + "\n"

    def to_wasm_bytes(self) -> bytes:
        func_index_by_name = {fn.name: idx for idx, fn in enumerate(self.funcs)}
        sig_list: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
        sig_to_idx: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
        func_type_indices: list[int] = []
        for fn in self.funcs:
            key = (
                tuple(NAME_TO_TYPE[t] for _, t in fn.params),
                tuple(NAME_TO_TYPE[t] for t in fn.results),
            )
            if key not in sig_to_idx:
                sig_to_idx[key] = len(sig_list)
                sig_list.append(key)
            func_type_indices.append(sig_to_idx[key])

        type_payload = bytearray(encode_uleb128(len(sig_list)))
        for psig, rsig in sig_list:
            type_payload.append(0x60)
            type_payload.extend(encode_uleb128(len(psig)) + bytes(psig))
            type_payload.extend(encode_uleb128(len(rsig)) + bytes(rsig))

        func_payload = bytearray(encode_uleb128(len(func_type_indices)))
        for tidx in func_type_indices:
            func_payload.extend(encode_uleb128(tidx))

        mem_payload = bytearray(encode_uleb128(1) + b"\x00" + encode_uleb128(self.memory_pages))
        exports: list[tuple[str, int, int]] = [(self.export_memory_name, 0x02, 0)] + [
            (fn.export_name, 0x00, fidx) for fidx, fn in enumerate(self.funcs) if fn.export_name
        ]
        exp_payload = bytearray(encode_uleb128(len(exports)))
        for ename, ekind, eidx in exports:
            eb = ename.encode("utf-8")
            exp_payload.extend(encode_uleb128(len(eb)) + eb + bytes([ekind]) + encode_uleb128(eidx))

        code_bodies: list[bytes] = []
        for fn in self.funcs:
            local_index = {p: i for i, (p, _) in enumerate(fn.params)}
            for l, _ in fn.locals_decl:
                local_index[l] = len(local_index)
            comp_locals: list[tuple[int, int]] = []
            for _, lt in fn.locals_decl:
                vt = NAME_TO_TYPE[lt]
                if comp_locals and comp_locals[-1][1] == vt:
                    comp_locals[-1] = (comp_locals[-1][0] + 1, vt)
                else:
                    comp_locals.append((1, vt))
            body = bytearray(encode_uleb128(len(comp_locals)))
            for cnt, vt in comp_locals:
                body.extend(encode_uleb128(cnt) + bytes([vt]))
            label_stack: list[str | None] = []
            for ins in fn.instrs:
                op = ins[0]
                body.append(OPCODES[op])
                if op in ("block", "loop", "if"):
                    body.append(NAME_TO_TYPE[ins[1] if len(ins) > 1 else "void"])
                    label_stack.append(ins[2] if len(ins) > 2 else None)
                elif op == "end":
                    label_stack.pop()
                elif op in ("br", "br_if"):
                    tgt = ins[1]
                    depth = (
                        tgt
                        if isinstance(tgt, int)
                        else next(i for i, l in enumerate(reversed(label_stack)) if l == tgt)
                    )
                    body.extend(encode_uleb128(depth))
                elif op in ("local.get", "local.set", "local.tee"):
                    body.extend(
                        encode_uleb128(ins[1] if isinstance(ins[1], int) else local_index[ins[1]])
                    )
                elif op == "call":
                    body.extend(
                        encode_uleb128(
                            ins[1] if isinstance(ins[1], int) else func_index_by_name[ins[1]]
                        )
                    )
                elif op == "i32.const":
                    body.extend(encode_sleb128(int(ins[1]), 32))
                elif op == "i64.const":
                    body.extend(encode_sleb128(int(ins[1]), 64))
                elif op in ("i32.load", "i32.store"):
                    al = int(ins[1]) if len(ins) > 1 else 2
                    of = int(ins[2]) if len(ins) > 2 else 0
                    body.extend(encode_uleb128(al) + encode_uleb128(of))
                elif op in ("i64.load", "i64.store"):
                    al = int(ins[1]) if len(ins) > 1 else 3
                    of = int(ins[2]) if len(ins) > 2 else 0
                    body.extend(encode_uleb128(al) + encode_uleb128(of))
            if label_stack:
                raise ValueError(f"Unclosed blocks in {fn.name}: {label_stack}")
            body.append(0x0B)
            code_bodies.append(encode_uleb128(len(body)) + bytes(body))

        code_payload = encode_uleb128(len(code_bodies)) + b"".join(code_bodies)
        return (
            b"\x00asm\x01\x00\x00\x00"
            + _section(1, bytes(type_payload))
            + _section(3, bytes(func_payload))
            + _section(5, bytes(mem_payload))
            + _section(7, bytes(exp_payload))
            + _section(10, code_payload)
        )


def _s32(u: int) -> int:
    u &= 0xFFFFFFFF
    return u - 0x100000000 if (u & 0x80000000) else u


def _u32(s: int) -> int:
    return s & 0xFFFFFFFF


def _s64(u: int) -> int:
    u &= 0xFFFFFFFFFFFFFFFF
    return u - 0x10000000000000000 if (u & 0x8000000000000000) else u


def _u64(s: int) -> int:
    return s & 0xFFFFFFFFFFFFFFFF


def _tdiv(a: int, b: int) -> int:
    if b == 0:
        raise ZeroDivisionError("Wasm integer divide by zero")
    return (-1 if ((a < 0) ^ (b < 0)) else 1) * (abs(a) // abs(b))


def _trem(a: int, b: int) -> int:
    return a - _tdiv(a, b) * b


class PurePythonWasmVM:
    """Decodes raw W3C .wasm bytes, enforces zero imports {}, and executes in linear memory."""

    def __init__(self, wasm_bytes: bytes, max_host_steps: int = 50_000_000) -> None:
        self.raw = bytes(wasm_bytes)
        self.max_host_steps = max_host_steps
        self.types: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
        self.func_type_idxs: list[int] = []
        self.exports: dict[str, tuple[int, int]] = {}
        self.funcs: list[tuple[Any, ...]] = []
        self.memory_pages = 0
        self._decode_and_validate()
        self.memory = bytearray(self.memory_pages * 65536)

    def _decode_and_validate(self) -> None:
        b = self.raw
        if len(b) < 8 or b[:8] != b"\x00asm\x01\x00\x00\x00":
            raise ValueError("Invalid W3C WebAssembly binary header")
        pos, last_sec = 8, 0
        raw_codes: list[bytes] = []
        while pos < len(b):
            sid = b[pos]
            pos += 1
            slen, pos = decode_uleb128(b, pos)
            send = pos + slen
            if sid == 2:
                raise ValueError("Zero-oracle violation: non-empty Import section (ID 2)!")
            if sid != 0:
                if sid <= last_sec:
                    raise ValueError(f"Out-of-order Wasm section {sid}")
                last_sec = sid
            if sid == 1:
                cnt, pos = decode_uleb128(b, pos)
                for _ in range(cnt):
                    if b[pos] != 0x60:
                        raise ValueError("Expected 0x60 functype")
                    pos += 1
                    np, pos = decode_uleb128(b, pos)
                    ps = tuple(b[pos : pos + np])
                    pos += np
                    nr, pos = decode_uleb128(b, pos)
                    rs = tuple(b[pos : pos + nr])
                    pos += nr
                    self.types.append((ps, rs))
            elif sid == 3:
                cnt, pos = decode_uleb128(b, pos)
                for _ in range(cnt):
                    ti, pos = decode_uleb128(b, pos)
                    self.func_type_idxs.append(ti)
            elif sid == 5:
                cnt, pos = decode_uleb128(b, pos)
                fl = b[pos]
                pos += 1
                self.memory_pages, pos = decode_uleb128(b, pos)
                if fl & 1:
                    _, pos = decode_uleb128(b, pos)
            elif sid == 7:
                cnt, pos = decode_uleb128(b, pos)
                for _ in range(cnt):
                    nl, pos = decode_uleb128(b, pos)
                    nm = b[pos : pos + nl].decode("utf-8")
                    pos += nl
                    kd = b[pos]
                    pos += 1
                    ei, pos = decode_uleb128(b, pos)
                    self.exports[nm] = (kd, ei)
            elif sid == 10:
                cnt, pos = decode_uleb128(b, pos)
                for _ in range(cnt):
                    bl, pos = decode_uleb128(b, pos)
                    raw_codes.append(b[pos : pos + bl])
                    pos += bl
            else:
                pos = send
            if pos != send:
                raise ValueError(f"Section {sid} length mismatch")

        for fidx, body in enumerate(raw_codes):
            ps, rs = self.types[self.func_type_idxs[fidx]]
            p = 0
            lvc, p = decode_uleb128(body, p)
            ltypes: list[int] = []
            for _ in range(lvc):
                c, p = decode_uleb128(body, p)
                ltypes.extend([body[p]] * c)
                p += 1
            instrs: list[tuple[Any, ...]] = []
            cstack: list[tuple[int, str, int, int]] = []
            bmap: dict[int, tuple[int, int, int]] = {}
            while p < len(body):
                op = INV_OPCODES[body[p]]
                p += 1
                if op in ("block", "loop", "if"):
                    bt = body[p]
                    p += 1
                    cstack.append((len(instrs), op, 0 if bt == 0x40 else 1, -1))
                    instrs.append((op, bt))
                elif op == "else":
                    opc, _, ar, _ = cstack.pop()
                    cstack.append((opc, "if", ar, len(instrs)))
                    instrs.append(("else",))
                elif op == "end":
                    epc = len(instrs)
                    instrs.append(("end",))
                    if cstack:
                        opc, _, ar, elpc = cstack.pop()
                        bmap[opc] = (elpc, epc, ar)
                elif op in ("br", "br_if", "local.get", "local.set", "local.tee", "call"):
                    imm, p = decode_uleb128(body, p)
                    instrs.append((op, imm))
                elif op == "i32.const":
                    imm, p = decode_sleb128(body, p, 32)
                    instrs.append((op, _u32(imm)))
                elif op == "i64.const":
                    imm, p = decode_sleb128(body, p, 64)
                    instrs.append((op, _u64(imm)))
                elif op in ("i32.load", "i64.load", "i32.store", "i64.store"):
                    al, p = decode_uleb128(body, p)
                    of, p = decode_uleb128(body, p)
                    instrs.append((op, al, of))
                else:
                    instrs.append((op,))
            self.funcs.append((ps, rs, tuple(ltypes), instrs, bmap))

    def read_i32(self, addr: int) -> int:
        return struct.unpack_from("<i", self.memory, addr)[0]

    def read_u32(self, addr: int) -> int:
        return struct.unpack_from("<I", self.memory, addr)[0]

    def write_i32(self, addr: int, val: int) -> None:
        struct.pack_into("<I", self.memory, addr, _u32(val))

    def read_u64(self, addr: int) -> int:
        return struct.unpack_from("<Q", self.memory, addr)[0]

    def write_u64(self, addr: int, val: int) -> None:
        struct.pack_into("<Q", self.memory, addr, _u64(val))

    def call_export(self, name: str, *args: int) -> int | None:
        fidx = self.exports[name][1]
        steps = [0]
        res = self._exec(fidx, list(args), steps)
        if not res:
            return None
        return _s32(res[0]) if self.funcs[fidx][1][0] == VALTYPE_I32 else _s64(res[0])

    def _exec(self, fidx: int, args: list[int], steps: list[int]) -> list[int]:
        ps, rs, ltypes, instrs, bmap = self.funcs[fidx]
        loc = [_u32(a) if t == VALTYPE_I32 else _u64(a) for a, t in zip(args, ps)] + [0] * len(ltypes)
        stack: list[int] = []
        labels: list[tuple[str, int, int, int, int]] = []
        pc = 0
        mem = self.memory
        n_ins = len(instrs) - 1

        def branch(d: int) -> int:
            if d >= len(labels):
                return n_ins
            for _ in range(d):
                labels.pop()
            kd, tpc, sh, ar, epc = labels[-1]
            if kd == "loop":
                del stack[sh:]
                return tpc
            vals = stack[-ar:] if ar else []
            del stack[sh:]
            stack.extend(vals)
            labels.pop()
            return epc + 1

        while pc < n_ins:
            steps[0] += 1
            if steps[0] > self.max_host_steps:
                raise RuntimeError("Host Wasm step budget exceeded")
            ins = instrs[pc]
            op = ins[0]
            if op == "nop":
                pc += 1
            elif op == "block":
                el, ep, ar = bmap[pc]
                labels.append(("block", ep + 1, len(stack), ar, ep))
                pc += 1
            elif op == "loop":
                el, ep, ar = bmap[pc]
                labels.append(("loop", pc + 1, len(stack), 0, ep))
                pc += 1
            elif op == "if":
                c = stack.pop()
                el, ep, ar = bmap[pc]
                labels.append(("if", ep + 1, len(stack), ar, ep))
                if c:
                    pc += 1
                elif el != -1:
                    pc = el + 1
                else:
                    labels.pop()
                    pc = ep + 1
            elif op == "else":
                _, _, sh, ar, ep = labels.pop()
                vals = stack[-ar:] if ar else []
                del stack[sh:]
                stack.extend(vals)
                pc = ep + 1
            elif op == "end":
                if labels and labels[-1][4] == pc:
                    labels.pop()
                pc += 1
            elif op == "br":
                pc = branch(ins[1])
            elif op == "br_if":
                pc = branch(ins[1]) if stack.pop() else pc + 1
            elif op == "return":
                break
            elif op == "call":
                cps = self.funcs[ins[1]][0]
                na = len(cps)
                ca = stack[-na:] if na else []
                if na:
                    del stack[-na:]
                stack.extend(self._exec(ins[1], ca, steps))
                pc += 1
            elif op == "drop":
                stack.pop()
                pc += 1
            elif op == "select":
                c, v2, v1 = stack.pop(), stack.pop(), stack.pop()
                stack.append(v1 if c else v2)
                pc += 1
            elif op == "local.get":
                stack.append(loc[ins[1]])
                pc += 1
            elif op == "local.set":
                loc[ins[1]] = stack.pop()
                pc += 1
            elif op == "local.tee":
                loc[ins[1]] = stack[-1]
                pc += 1
            elif op == "i32.load":
                stack.append(struct.unpack_from("<I", mem, stack.pop() + ins[2])[0])
                pc += 1
            elif op == "i64.load":
                stack.append(struct.unpack_from("<Q", mem, stack.pop() + ins[2])[0])
                pc += 1
            elif op == "i32.store":
                v, b_a = stack.pop(), stack.pop()
                struct.pack_into("<I", mem, b_a + ins[2], _u32(v))
                pc += 1
            elif op == "i64.store":
                v, b_a = stack.pop(), stack.pop()
                struct.pack_into("<Q", mem, b_a + ins[2], _u64(v))
                pc += 1
            elif op in ("i32.const", "i64.const"):
                stack.append(ins[1])
                pc += 1
            elif op == "i32.eqz":
                stack.append(1 if stack.pop() == 0 else 0)
                pc += 1
            elif op == "i32.eq":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if a_v == b_v else 0)
                pc += 1
            elif op == "i32.ne":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if a_v != b_v else 0)
                pc += 1
            elif op == "i32.lt_s":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if _s32(a_v) < _s32(b_v) else 0)
                pc += 1
            elif op == "i32.lt_u":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if a_v < b_v else 0)
                pc += 1
            elif op == "i32.gt_s":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if _s32(a_v) > _s32(b_v) else 0)
                pc += 1
            elif op == "i32.gt_u":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if a_v > b_v else 0)
                pc += 1
            elif op == "i32.le_s":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if _s32(a_v) <= _s32(b_v) else 0)
                pc += 1
            elif op == "i32.le_u":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if a_v <= b_v else 0)
                pc += 1
            elif op == "i32.ge_s":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if _s32(a_v) >= _s32(b_v) else 0)
                pc += 1
            elif op == "i32.ge_u":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if a_v >= b_v else 0)
                pc += 1
            elif op == "i64.eqz":
                stack.append(1 if stack.pop() == 0 else 0)
                pc += 1
            elif op == "i64.eq":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if a_v == b_v else 0)
                pc += 1
            elif op == "i64.ne":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(1 if a_v != b_v else 0)
                pc += 1
            elif op == "i32.add":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u32(a_v + b_v))
                pc += 1
            elif op == "i32.sub":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u32(a_v - b_v))
                pc += 1
            elif op == "i32.mul":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u32(a_v * b_v))
                pc += 1
            elif op == "i32.div_s":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u32(_tdiv(_s32(a_v), _s32(b_v))))
                pc += 1
            elif op == "i32.div_u":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u32(a_v // b_v))
                pc += 1
            elif op == "i32.rem_s":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u32(_trem(_s32(a_v), _s32(b_v))))
                pc += 1
            elif op == "i32.rem_u":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u32(a_v % b_v))
                pc += 1
            elif op == "i32.and":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(a_v & b_v)
                pc += 1
            elif op == "i32.or":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(a_v | b_v)
                pc += 1
            elif op == "i32.xor":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(a_v ^ b_v)
                pc += 1
            elif op == "i32.shl":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u32(a_v << (b_v & 31)))
                pc += 1
            elif op == "i32.shr_s":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u32(_s32(a_v) >> (b_v & 31)))
                pc += 1
            elif op == "i32.shr_u":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u32(a_v >> (b_v & 31)))
                pc += 1
            elif op == "i64.add":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u64(a_v + b_v))
                pc += 1
            elif op == "i64.sub":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u64(a_v - b_v))
                pc += 1
            elif op == "i64.mul":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u64(a_v * b_v))
                pc += 1
            elif op == "i64.rem_u":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u64(a_v % b_v))
                pc += 1
            elif op == "i64.and":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(a_v & b_v)
                pc += 1
            elif op == "i64.or":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(a_v | b_v)
                pc += 1
            elif op == "i64.xor":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(a_v ^ b_v)
                pc += 1
            elif op == "i64.shl":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u64(a_v << (b_v & 63)))
                pc += 1
            elif op == "i64.shr_u":
                b_v, a_v = stack.pop(), stack.pop()
                stack.append(_u64(a_v >> (b_v & 63)))
                pc += 1
            elif op == "i32.wrap_i64":
                stack.append(_u32(stack.pop()))
                pc += 1
            elif op == "i64.extend_i32_s":
                stack.append(_u64(_s32(stack.pop())))
                pc += 1
            elif op == "i64.extend_i32_u":
                stack.append(_u32(stack.pop()))
                pc += 1
            else:
                raise RuntimeError(f"Unhandled Wasm op {op}")
        return stack[-len(rs):] if rs else []


def build_layer1_module() -> WasmModuleBuilder:
    l1 = WasmModuleBuilder(memory_pages=2)
    l1.add_func("mem_zero_i32", [("addr", "i32"), ("byte_len", "i32")], [], [("i", "i32")], [
        ("i32.const", 0), ("local.set", "i"), ("block", "void", "done"), ("loop", "void", "lp"),
          ("local.get", "i"), ("local.get", "byte_len"), ("i32.ge_u",), ("br_if", "done"),
          ("local.get", "addr"), ("local.get", "i"), ("i32.add",), ("i32.const", 0), ("i32.store", 2, 0),
          ("local.get", "i"), ("i32.const", 4), ("i32.add",), ("local.set", "i"), ("br", "lp"),
        ("end",), ("end",)])
    l1.add_func("mem_copy_i32", [("dst", "i32"), ("src", "i32"), ("byte_len", "i32")], [], [("i", "i32")], [
        ("i32.const", 0), ("local.set", "i"), ("block", "void", "done"), ("loop", "void", "lp"),
          ("local.get", "i"), ("local.get", "byte_len"), ("i32.ge_u",), ("br_if", "done"),
          ("local.get", "dst"), ("local.get", "i"), ("i32.add",),
          ("local.get", "src"), ("local.get", "i"), ("i32.add",), ("i32.load", 2, 0), ("i32.store", 2, 0),
          ("local.get", "i"), ("i32.const", 4), ("i32.add",), ("local.set", "i"), ("br", "lp"),
        ("end",), ("end",)])
    l1.add_func("raw_bypass_fnv1a", [], ["i32"], [("i", "i32"), ("h", "i32")], [
        ("i32.const", 0), ("local.set", "i"), ("i32.const", -2128831035), ("local.set", "h"),
        ("block", "void", "done"), ("loop", "void", "lp"),
          ("local.get", "i"), ("i32.const", 128), ("i32.ge_u",), ("br_if", "done"),
          ("local.get", "h"), ("i32.const", 0x1800), ("local.get", "i"), ("i32.add",), ("i32.load", 2, 0),
          ("i32.xor",), ("i32.const", 16777619), ("i32.mul",), ("local.set", "h"),
          ("local.get", "i"), ("i32.const", 4), ("i32.add",), ("local.set", "i"), ("br", "lp"),
        ("end",), ("end",), ("local.get", "h")], export_name="raw_bypass_fnv1a")
    l1.add_func("snapshot_baseline", [], [], [], [
        ("i32.const", 0x2000), ("i32.const", 0x0000), ("i32.const", 5248), ("call", "mem_copy_i32")], export_name="snapshot_baseline")
    l1.add_func("restore_baseline", [], [], [], [
        ("i32.const", 0x0000), ("i32.const", 0x2000), ("i32.const", 5248), ("call", "mem_copy_i32"),
        ("i32.const", 0x500C), ("i32.const", 1), ("i32.store", 2, 0), ("i32.const", 0x5014), ("i32.const", 0), ("i32.store", 2, 0)], export_name="restore_baseline")
    l1.add_func("check_sanity_or_reset", [], ["i32"], [], [
        ("i32.const", 0x500C), ("i32.load", 2, 0), ("i32.eqz",), ("i32.const", 0x5014), ("i32.load", 2, 0), ("i32.const", 0), ("i32.ne",), ("i32.or",),
        ("if", "void"), ("call", "restore_baseline"), ("i32.const", 0x5018), ("i32.const", 0x5018), ("i32.load", 2, 0), ("i32.const", 1), ("i32.add",), ("i32.store", 2, 0), ("i32.const", 1), ("return",), ("end",),
        ("i32.const", 0)], export_name="check_sanity_or_reset")
    l1.add_func("cone_guard_update", [("dot_q16", "i32"), ("threshold_q16", "i32")], ["i32"], [], [
        ("local.get", "dot_q16"), ("local.get", "threshold_q16"), ("i32.lt_s",),
        ("if", "void"), ("i32.const", 0x500C), ("i32.const", 0), ("i32.store", 2, 0), ("i32.const", 0x5014), ("i32.const", 1), ("i32.store", 2, 0), ("end",),
        ("call", "check_sanity_or_reset")], export_name="cone_guard_update")
    l1.add_func("init_quotient_router", [("num_q", "i32"), ("gate_q16", "i32"), ("thresh_q16", "i32"), ("override_bp", "i32")], [], [("q", "i32")], [
        ("local.get", "num_q"), ("i32.const", 1), ("i32.lt_s",), ("if", "void"), ("i32.const", 1), ("local.set", "num_q"), ("end",),
        ("local.get", "num_q"), ("i32.const", 64), ("i32.gt_s",), ("if", "void"), ("i32.const", 64), ("local.set", "num_q"), ("end",),
        ("i32.const", 0x5000), ("local.get", "override_bp"), ("i32.store", 2, 0), ("i32.const", 0x5008), ("local.get", "gate_q16"), ("i32.store", 2, 0),
        ("i32.const", 0x500C), ("i32.const", 1), ("i32.store", 2, 0), ("i32.const", 0x5014), ("i32.const", 0), ("i32.store", 2, 0),
        ("i32.const", 0x6800), ("i32.const", -2128831035), ("i32.store", 2, 0), ("i32.const", 0x6804), ("local.get", "num_q"), ("i32.store", 2, 0),
        ("i32.const", 0x6808), ("local.get", "thresh_q16"), ("i32.store", 2, 0), ("i32.const", 0x680C), ("i32.const", 0), ("i32.store", 2, 0),
        ("i32.const", 0x6810), ("i64.const", 0), ("i64.store", 3, 0), ("i32.const", 0x6818), ("i64.const", 0), ("i64.store", 3, 0),
        ("i32.const", 0x6820), ("i64.const", 0), ("i64.store", 3, 0), ("i32.const", 0x6828), ("i64.const", 0), ("i64.store", 3, 0),
        ("i32.const", 0), ("local.set", "q"),
        ("block", "void", "done"), ("loop", "void", "lp"),
          ("local.get", "q"), ("i32.const", 64), ("i32.ge_u",), ("br_if", "done"),
          ("i32.const", 0x6900), ("local.get", "q"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", 0), ("i32.store", 2, 0),
          ("i32.const", 0x6A00), ("local.get", "q"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", INF_DIST), ("i32.store", 2, 0),
          ("i32.const", 0x6B00), ("local.get", "q"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", 0), ("i32.store", 2, 0),
          ("local.get", "q"), ("i32.const", 1), ("i32.add",), ("local.set", "q"), ("br", "lp"),
        ("end",), ("end",)], export_name="init_quotient_router")
    l1.add_func("fold_stream_chunk", [("chunk_words", "i32"), ("reset_acc", "i32")], ["i32"], [
        ("idx", "i32"), ("lane", "i32"), ("acc", "i32"), ("gate", "i32"), ("w_in", "i32"), ("raw_lane", "i32"), ("lut_i", "i32"), ("x_mod", "i32"), ("y_out", "i32"), ("num_q", "i32")
    ], [
        ("call", "check_sanity_or_reset"), ("drop",),
        ("local.get", "chunk_words"), ("i32.const", 512), ("i32.gt_s",), ("if", "void"), ("i32.const", 512), ("local.set", "chunk_words"), ("end",),
        ("local.get", "chunk_words"), ("i32.const", 0), ("i32.lt_s",), ("if", "void"), ("i32.const", 0), ("local.set", "chunk_words"), ("end",),
        ("local.get", "reset_acc"), ("i32.const", 0), ("i32.ne",), ("if", "void"), ("i32.const", -2128831035), ("local.set", "acc"), ("else",), ("i32.const", 0x6800), ("i32.load", 2, 0), ("local.set", "acc"), ("end",),
        ("i32.const", 0x5008), ("i32.load", 2, 0), ("local.set", "gate"), ("i32.const", 0), ("local.set", "idx"),
        ("block", "void", "done"), ("loop", "void", "lp"),
          ("local.get", "idx"), ("local.get", "chunk_words"), ("i32.ge_s",), ("br_if", "done"),
          ("local.get", "idx"), ("i32.const", 31), ("i32.and",), ("local.set", "lane"),
          ("i32.const", 0x6000), ("local.get", "idx"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "w_in"),
          ("i32.const", 0x1800), ("local.get", "lane"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "raw_lane"),
          ("local.get", "w_in"), ("local.get", "acc"), ("i32.const", 8), ("i32.shr_u",), ("i32.xor",), ("local.get", "raw_lane"), ("i32.add",), ("i32.const", 255), ("i32.and",), ("local.set", "lut_i"),
          ("i32.const", 0x1000), ("local.get", "lut_i"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "x_mod"),
          ("i32.const", 0x1880), ("local.get", "lane"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.get", "x_mod"), ("i32.store", 2, 0),
          ("local.get", "raw_lane"), ("local.get", "w_in"), ("i32.xor",), ("local.get", "gate"), ("local.get", "x_mod"), ("i32.mul",), ("i32.const", 16), ("i32.shr_s",), ("i32.add",), ("local.set", "y_out"),
          ("i32.const", 0x1900), ("local.get", "lane"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.get", "y_out"), ("i32.store", 2, 0),
          ("local.get", "acc"), ("local.get", "y_out"), ("i32.xor",), ("i32.const", 16777619), ("i32.mul",), ("local.set", "acc"),
          ("local.get", "idx"), ("i32.const", 1), ("i32.add",), ("local.set", "idx"), ("br", "lp"),
        ("end",), ("end",),
        ("i32.const", 0x6800), ("local.get", "acc"), ("i32.store", 2, 0), ("i32.const", 0x6804), ("i32.load", 2, 0), ("local.set", "num_q"),
        ("local.get", "acc"), ("local.get", "num_q"), ("i32.rem_u",)], export_name="fold_stream_chunk")
    l1.add_func("triage_quotient_fiber", [
        ("q_id", "i32"), ("is_infinite", "i32"), ("refute_obs", "i32"), ("shallow_ok", "i32"), ("margin_q16", "i32"), ("est_fuel", "i32")
    ], ["i32"], [("q_off", "i32"), ("bit", "i64"), ("thresh", "i32"), ("cost", "i32"), ("prev", "i32")], [
        ("call", "check_sanity_or_reset"), ("drop",),
        ("local.get", "q_id"), ("i32.const", 63), ("i32.and",), ("local.set", "q_id"),
        ("local.get", "q_id"), ("i32.const", 2), ("i32.shl",), ("local.set", "q_off"),
        ("i64.const", 1), ("local.get", "q_id"), ("i64.extend_i32_u",), ("i64.shl",), ("local.set", "bit"),
        ("i32.const", 0x6B00), ("local.get", "q_off"), ("i32.add",), ("i32.const", 0x6B00), ("local.get", "q_off"), ("i32.add",), ("i32.load", 2, 0), ("i32.const", 1), ("i32.add",), ("i32.store", 2, 0),
        ("local.get", "is_infinite"), ("i32.const", 0), ("i32.ne",),
        ("if", "void"), ("i32.const", 0x6810), ("i32.const", 0x6810), ("i64.load", 3, 0), ("local.get", "bit"), ("i64.or",), ("i64.store", 3, 0), ("end",),
        ("local.get", "refute_obs"), ("i32.const", 0), ("i32.ne",),
        ("if", "void"),
          ("i32.const", 0x6900), ("local.get", "q_off"), ("i32.add",), ("i32.const", 2), ("i32.store", 2, 0),
          ("i32.const", 0x6A00), ("local.get", "q_off"), ("i32.add",), ("i32.const", INF_DIST), ("i32.store", 2, 0),
          ("i32.const", 0x6820), ("i32.const", 0x6820), ("i64.load", 3, 0), ("local.get", "bit"), ("i64.or",), ("i64.store", 3, 0),
          ("i32.const", 2), ("return",),
        ("end",),
        ("i32.const", 0x6808), ("i32.load", 2, 0), ("local.set", "thresh"),
        ("local.get", "shallow_ok"), ("i32.const", 1), ("i32.eq",), ("local.get", "margin_q16"), ("local.get", "thresh"), ("i32.ge_s",), ("i32.and",),
        ("if", "void"),
          ("i32.const", 64), ("local.get", "margin_q16"), ("i32.const", 11), ("i32.shr_s",), ("i32.sub",), ("local.set", "cost"),
          ("local.get", "cost"), ("i32.const", 1), ("i32.lt_s",), ("if", "void"), ("i32.const", 1), ("local.set", "cost"), ("end",),
          ("local.get", "cost"), ("i32.const", 100), ("i32.gt_s",), ("if", "void"), ("i32.const", 100), ("local.set", "cost"), ("end",),
          ("i32.const", 0x6A00), ("local.get", "q_off"), ("i32.add",), ("i32.load", 2, 0), ("local.set", "prev"),
          ("local.get", "cost"), ("local.get", "prev"), ("i32.lt_s",), ("if", "void"), ("i32.const", 0x6A00), ("local.get", "q_off"), ("i32.add",), ("local.get", "cost"), ("i32.store", 2, 0), ("end",),
          ("i32.const", 0x6900), ("local.get", "q_off"), ("i32.add",), ("i32.const", 1), ("i32.store", 2, 0),
          ("i32.const", 0x6818), ("i32.const", 0x6818), ("i64.load", 3, 0), ("local.get", "bit"), ("i64.or",), ("i64.store", 3, 0),
          ("i32.const", 1), ("return",),
        ("end",),
        ("i32.const", 0x6900), ("local.get", "q_off"), ("i32.add",), ("i32.load", 2, 0), ("i32.eqz",),
        ("if", "void"),
          ("i32.const", 0x6900), ("local.get", "q_off"), ("i32.add",), ("i32.const", 3), ("i32.store", 2, 0),
          ("i32.const", 0x6A00), ("local.get", "q_off"), ("i32.add",), ("i32.const", INF_DIST), ("i32.store", 2, 0),
          ("i32.const", 0x6828), ("i32.const", 0x6828), ("i64.load", 3, 0), ("local.get", "bit"), ("i64.or",), ("i64.store", 3, 0),
          ("i32.const", 0x680C), ("i32.const", 0x680C), ("i32.load", 2, 0), ("local.get", "est_fuel"), ("i32.add",), ("i32.store", 2, 0),
        ("end",), ("i32.const", 3)], export_name="triage_quotient_fiber")
    l1.add_func("emit_l2_program", [("mode", "i32"), ("a0", "i32"), ("a1", "i32"), ("a2", "i32")], [], [("noise_delta", "i32")], [
        ("i32.const", 0x4000), ("i32.const", 512), ("call", "mem_zero_i32"),
        ("local.get", "mode"), ("i32.const", 0), ("i32.eq",),
        ("if", "void"),
          ("i32.const", 0x4000), ("i32.const", 1), ("i32.store", 2, 0), ("i32.const", 0x4010), ("i32.const", 9), ("i32.store", 2, 0),
          ("i32.const", 0x4014), ("local.get", "a0"), ("i32.store", 2, 0), ("i32.const", 0x4018), ("local.get", "a1"), ("i32.store", 2, 0), ("i32.const", 0x401C), ("local.get", "a2"), ("i32.store", 2, 0),
          ("i32.const", 0x4020), ("i32.const", 10), ("i32.store", 2, 0), ("i32.const", 0x4030), ("i32.const", 11), ("i32.store", 2, 0),
          ("i32.const", 0x4040), ("i32.const", 12), ("i32.store", 2, 0), ("i32.const", 0x4050), ("i32.const", 7), ("i32.store", 2, 0), ("return",),
        ("end",),
        ("local.get", "mode"), ("i32.const", 1), ("i32.eq",),
        ("if", "void"),
          ("i32.const", 10000), ("i32.const", 0x5000), ("i32.load", 2, 0), ("i32.sub",), ("i32.const", 100), ("i32.div_s",), ("local.set", "noise_delta"),
          ("local.get", "noise_delta"), ("i32.const", 0), ("i32.lt_s",), ("if", "void"), ("i32.const", 0), ("local.set", "noise_delta"), ("end",),
          ("i32.const", 0x4000), ("i32.const", 1), ("i32.store", 2, 0), ("i32.const", 0x4010), ("i32.const", 3), ("i32.store", 2, 0),
          ("i32.const", 0x4014), ("local.get", "a0"), ("i32.store", 2, 0), ("i32.const", 0x4018), ("local.get", "a1"), ("i32.store", 2, 0), ("i32.const", 0x401C), ("local.get", "a2"), ("i32.store", 2, 0),
          ("i32.const", 0x4020), ("i32.const", 4), ("i32.store", 2, 0), ("i32.const", 0x4024), ("i32.const", 0), ("i32.store", 2, 0),
          ("i32.const", 0x4028), ("local.get", "noise_delta"), ("i32.store", 2, 0), ("i32.const", 0x402C), ("local.get", "a2"), ("i32.store", 2, 0),
          ("i32.const", 0x4030), ("i32.const", 2), ("i32.store", 2, 0), ("i32.const", 0x4034), ("local.get", "a0"), ("i32.store", 2, 0),
          ("i32.const", 0x4038), ("local.get", "a1"), ("i32.store", 2, 0), ("i32.const", 0x403C), ("local.get", "a2"), ("i32.store", 2, 0),
          ("i32.const", 0x4040), ("i32.const", 7), ("i32.store", 2, 0), ("return",),
        ("end",),
        ("i32.const", 0x4000), ("i32.const", 1), ("i32.store", 2, 0), ("i32.const", 0x4010), ("i32.const", 6), ("i32.store", 2, 0),
        ("i32.const", 0x4014), ("i32.const", 1), ("i32.store", 2, 0), ("i32.const", 0x4020), ("i32.const", 7), ("i32.store", 2, 0)], export_name="emit_l2_program")
    return l1


def build_layer2_module(memory_pages: int = 32) -> WasmModuleBuilder:
    l2 = WasmModuleBuilder(memory_pages=memory_pages)
    l2.add_func("mod_mul", [("a", "i32"), ("b", "i32"), ("p", "i32")], ["i32"], [("p64", "i64")], [
        ("local.get", "p"), ("i64.extend_i32_u",), ("local.set", "p64"),
        ("local.get", "a"), ("i64.extend_i32_u",), ("local.get", "p64"), ("i64.rem_u",),
        ("local.get", "b"), ("i64.extend_i32_u",), ("local.get", "p64"), ("i64.rem_u",),
        ("i64.mul",), ("local.get", "p64"), ("i64.rem_u",), ("i32.wrap_i64",)])
    l2.add_func("mod_pow", [("base", "i32"), ("exp", "i32"), ("p", "i32")], ["i32"], [("res", "i32"), ("b", "i32"), ("e", "i32")], [
        ("i32.const", 1), ("local.set", "res"), ("local.get", "base"), ("local.get", "p"), ("i32.rem_u",), ("local.set", "b"), ("local.get", "exp"), ("local.set", "e"),
        ("block", "void", "done"), ("loop", "void", "lp"),
          ("local.get", "e"), ("i32.const", 0), ("i32.le_s",), ("br_if", "done"),
          ("local.get", "e"), ("i32.const", 1), ("i32.and",), ("if", "void"), ("local.get", "res"), ("local.get", "b"), ("local.get", "p"), ("call", "mod_mul"), ("local.set", "res"), ("end",),
          ("local.get", "b"), ("local.get", "b"), ("local.get", "p"), ("call", "mod_mul"), ("local.set", "b"),
          ("local.get", "e"), ("i32.const", 1), ("i32.shr_u",), ("local.set", "e"), ("br", "lp"),
        ("end",), ("end",), ("local.get", "res")])
    l2.add_func("op_mod_rref", [("rows", "i32"), ("cols", "i32"), ("p", "i32")], [], [
        ("i", "i32"), ("j", "i32"), ("r", "i32"), ("c", "i32"), ("piv_r", "i32"), ("rank", "i32"), ("val", "i32"), ("inv", "i32"), ("factor", "i32"), ("tmp", "i32"), ("addr1", "i32"), ("addr2", "i32"), ("piv_mask", "i64"), ("free_c", "i32"), ("mode", "i32")
    ], [
        ("i32.const", 0x022C), ("local.get", "p"), ("i32.store", 2, 0), ("i32.const", 0), ("local.set", "i"), ("local.get", "rows"), ("local.get", "cols"), ("i32.mul",), ("local.set", "j"),
        ("block", "void", "cp_done"), ("loop", "void", "cp_lp"),
          ("local.get", "i"), ("local.get", "j"), ("i32.ge_s",), ("br_if", "cp_done"),
          ("i32.const", 0x030000), ("local.get", "i"), ("i32.const", 2), ("i32.shl",), ("i32.add",),
          ("i32.const", 0x010000), ("local.get", "i"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.get", "p"), ("i32.rem_u",), ("i32.store", 2, 0),
          ("local.get", "i"), ("i32.const", 1), ("i32.add",), ("local.set", "i"), ("br", "cp_lp"),
        ("end",), ("end",),
        ("i32.const", 0), ("local.set", "i"),
        ("block", "void", "cpb_done"), ("loop", "void", "cpb_lp"),
          ("local.get", "i"), ("local.get", "rows"), ("i32.ge_s",), ("br_if", "cpb_done"),
          ("i32.const", 0x051800), ("local.get", "i"), ("i32.const", 2), ("i32.shl",), ("i32.add",),
          ("i32.const", 0x051000), ("local.get", "i"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.get", "p"), ("i32.rem_u",), ("i32.store", 2, 0),
          ("i32.const", 0x052000), ("local.get", "i"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", -1), ("i32.store", 2, 0),
          ("local.get", "i"), ("i32.const", 1), ("i32.add",), ("local.set", "i"), ("br", "cpb_lp"),
        ("end",), ("end",),
        ("i32.const", 0), ("local.set", "c"),
        ("block", "void", "cl_done"), ("loop", "void", "cl_lp"),
          ("local.get", "c"), ("local.get", "cols"), ("i32.ge_s",), ("br_if", "cl_done"),
          ("i32.const", 0x052800), ("local.get", "c"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", 0), ("i32.store", 2, 0),
          ("i32.const", 0x050000), ("local.get", "c"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", 0), ("i32.store", 2, 0),
          ("local.get", "c"), ("i32.const", 1), ("i32.add",), ("local.set", "c"), ("br", "cl_lp"),
        ("end",), ("end",),
        ("i32.const", 0), ("local.set", "rank"), ("i64.const", 0), ("local.set", "piv_mask"), ("i32.const", 0), ("local.set", "c"),
        ("block", "void", "col_done"), ("loop", "void", "col_lp"),
          ("local.get", "c"), ("local.get", "cols"), ("i32.ge_s",), ("br_if", "col_done"),
          ("local.get", "rank"), ("local.get", "rows"), ("i32.ge_s",), ("br_if", "col_done"),
          ("i32.const", -1), ("local.set", "piv_r"), ("local.get", "rank"), ("local.set", "r"),
          ("block", "void", "find_done"), ("loop", "void", "find_lp"),
            ("local.get", "r"), ("local.get", "rows"), ("i32.ge_s",), ("br_if", "find_done"),
            ("i32.const", 0x030000), ("local.get", "r"), ("local.get", "cols"), ("i32.mul",), ("local.get", "c"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",),
            ("i32.load", 2, 0), ("i32.const", 0), ("i32.ne",), ("if", "void"), ("local.get", "r"), ("local.set", "piv_r"), ("br", "find_done"), ("end",),
            ("local.get", "r"), ("i32.const", 1), ("i32.add",), ("local.set", "r"), ("br", "find_lp"),
          ("end",), ("end",),
          ("local.get", "piv_r"), ("i32.const", 0), ("i32.ge_s",),
          ("if", "void"),
            ("local.get", "piv_r"), ("local.get", "rank"), ("i32.ne",),
            ("if", "void"),
              ("i32.const", 0), ("local.set", "j"),
              ("block", "void", "sw_done"), ("loop", "void", "sw_lp"),
                ("local.get", "j"), ("local.get", "cols"), ("i32.ge_s",), ("br_if", "sw_done"),
                ("i32.const", 0x030000), ("local.get", "rank"), ("local.get", "cols"), ("i32.mul",), ("local.get", "j"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.set", "addr1"),
                ("i32.const", 0x030000), ("local.get", "piv_r"), ("local.get", "cols"), ("i32.mul",), ("local.get", "j"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.set", "addr2"),
                ("local.get", "addr1"), ("i32.load", 2, 0), ("local.set", "tmp"), ("local.get", "addr1"), ("local.get", "addr2"), ("i32.load", 2, 0), ("i32.store", 2, 0), ("local.get", "addr2"), ("local.get", "tmp"), ("i32.store", 2, 0),
                ("local.get", "j"), ("i32.const", 1), ("i32.add",), ("local.set", "j"), ("br", "sw_lp"),
              ("end",), ("end",),
              ("i32.const", 0x051800), ("local.get", "rank"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.set", "addr1"),
              ("i32.const", 0x051800), ("local.get", "piv_r"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.set", "addr2"),
              ("local.get", "addr1"), ("i32.load", 2, 0), ("local.set", "tmp"), ("local.get", "addr1"), ("local.get", "addr2"), ("i32.load", 2, 0), ("i32.store", 2, 0), ("local.get", "addr2"), ("local.get", "tmp"), ("i32.store", 2, 0),
            ("end",),
            ("i32.const", 0x030000), ("local.get", "rank"), ("local.get", "cols"), ("i32.mul",), ("local.get", "c"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "val"),
            ("local.get", "val"), ("local.get", "p"), ("i32.const", 2), ("i32.sub",), ("local.get", "p"), ("call", "mod_pow"), ("local.set", "inv"),
            ("i32.const", 0), ("local.set", "j"),
            ("block", "void", "nm_done"), ("loop", "void", "nm_lp"),
              ("local.get", "j"), ("local.get", "cols"), ("i32.ge_s",), ("br_if", "nm_done"),
              ("i32.const", 0x030000), ("local.get", "rank"), ("local.get", "cols"), ("i32.mul",), ("local.get", "j"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.set", "addr1"),
              ("local.get", "addr1"), ("local.get", "addr1"), ("i32.load", 2, 0), ("local.get", "inv"), ("local.get", "p"), ("call", "mod_mul"), ("i32.store", 2, 0),
              ("local.get", "j"), ("i32.const", 1), ("i32.add",), ("local.set", "j"), ("br", "nm_lp"),
            ("end",), ("end",),
            ("i32.const", 0x051800), ("local.get", "rank"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.set", "addr1"),
            ("local.get", "addr1"), ("local.get", "addr1"), ("i32.load", 2, 0), ("local.get", "inv"), ("local.get", "p"), ("call", "mod_mul"), ("i32.store", 2, 0),
            ("i32.const", 0), ("local.set", "r"),
            ("block", "void", "el_done"), ("loop", "void", "el_lp"),
              ("local.get", "r"), ("local.get", "rows"), ("i32.ge_s",), ("br_if", "el_done"),
              ("local.get", "r"), ("local.get", "rank"), ("i32.ne",),
              ("if", "void"),
                ("i32.const", 0x030000), ("local.get", "r"), ("local.get", "cols"), ("i32.mul",), ("local.get", "c"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "factor"),
                ("local.get", "factor"), ("i32.const", 0), ("i32.ne",),
                ("if", "void"),
                  ("i32.const", 0), ("local.set", "j"),
                  ("block", "void", "ej_done"), ("loop", "void", "ej_lp"),
                    ("local.get", "j"), ("local.get", "cols"), ("i32.ge_s",), ("br_if", "ej_done"),
                    ("i32.const", 0x030000), ("local.get", "r"), ("local.get", "cols"), ("i32.mul",), ("local.get", "j"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.set", "addr1"),
                    ("i32.const", 0x030000), ("local.get", "rank"), ("local.get", "cols"), ("i32.mul",), ("local.get", "j"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0),
                    ("local.get", "factor"), ("local.get", "p"), ("call", "mod_mul"), ("local.set", "tmp"),
                    ("local.get", "addr1"), ("local.get", "addr1"), ("i32.load", 2, 0), ("local.get", "p"), ("i32.add",), ("local.get", "tmp"), ("i32.sub",), ("local.get", "p"), ("i32.rem_u",), ("i32.store", 2, 0),
                    ("local.get", "j"), ("i32.const", 1), ("i32.add",), ("local.set", "j"), ("br", "ej_lp"),
                  ("end",), ("end",),
                  ("i32.const", 0x051800), ("local.get", "r"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.set", "addr1"),
                  ("i32.const", 0x051800), ("local.get", "rank"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.get", "factor"), ("local.get", "p"), ("call", "mod_mul"), ("local.set", "tmp"),
                  ("local.get", "addr1"), ("local.get", "addr1"), ("i32.load", 2, 0), ("local.get", "p"), ("i32.add",), ("local.get", "tmp"), ("i32.sub",), ("local.get", "p"), ("i32.rem_u",), ("i32.store", 2, 0),
                ("end",),
              ("end",),
              ("local.get", "r"), ("i32.const", 1), ("i32.add",), ("local.set", "r"), ("br", "el_lp"),
            ("end",), ("end",),
            ("i32.const", 0x052000), ("local.get", "rank"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.get", "c"), ("i32.store", 2, 0),
            ("i32.const", 0x052800), ("local.get", "c"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", 1), ("i32.store", 2, 0),
            ("local.get", "c"), ("i32.const", 64), ("i32.lt_s",),
            ("if", "void"), ("local.get", "piv_mask"), ("i64.const", 1), ("local.get", "c"), ("i64.extend_i32_u",), ("i64.shl",), ("i64.or",), ("local.set", "piv_mask"), ("end",),
            ("local.get", "rank"), ("i32.const", 1), ("i32.add",), ("local.set", "rank"),
          ("end",),
          ("local.get", "c"), ("i32.const", 1), ("i32.add",), ("local.set", "c"), ("br", "col_lp"),
        ("end",), ("end",),
        ("i32.const", 0x0208), ("local.get", "rank"), ("i32.store", 2, 0), ("i32.const", 0x0218), ("local.get", "piv_mask"), ("i64.store", 3, 0),
        ("i32.const", 0x0220), ("i32.load", 2, 0), ("local.set", "mode"), ("local.get", "mode"), ("i32.const", 1), ("i32.eq",),
        ("if", "void"),
          ("i32.const", 0), ("local.set", "r"),
          ("block", "void", "ps_done"), ("loop", "void", "ps_lp"),
            ("local.get", "r"), ("local.get", "rank"), ("i32.ge_s",), ("br_if", "ps_done"),
            ("i32.const", 0x052000), ("local.get", "r"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "c"),
            ("i32.const", 0x050000), ("local.get", "c"), ("i32.const", 2), ("i32.shl",), ("i32.add",),
            ("i32.const", 0x051800), ("local.get", "r"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.store", 2, 0),
            ("local.get", "r"), ("i32.const", 1), ("i32.add",), ("local.set", "r"), ("br", "ps_lp"),
          ("end",), ("end",),
        ("else",),
          ("i32.const", -1), ("local.set", "free_c"), ("i32.const", 0), ("local.set", "c"),
          ("block", "void", "fc_done"), ("loop", "void", "fc_lp"),
            ("local.get", "c"), ("local.get", "cols"), ("i32.ge_s",), ("br_if", "fc_done"),
            ("i32.const", 0x052800), ("local.get", "c"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.eqz",),
            ("if", "void"), ("local.get", "c"), ("local.set", "free_c"), ("br", "fc_done"), ("end",),
            ("local.get", "c"), ("i32.const", 1), ("i32.add",), ("local.set", "c"), ("br", "fc_lp"),
          ("end",), ("end",),
          ("i32.const", 0x0224), ("local.get", "free_c"), ("i32.store", 2, 0),
          ("local.get", "free_c"), ("i32.const", 0), ("i32.ge_s",),
          ("if", "void"),
            ("i32.const", 0x050000), ("local.get", "free_c"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", 1), ("i32.store", 2, 0),
            ("i32.const", 0), ("local.set", "r"),
            ("block", "void", "ns_done"), ("loop", "void", "ns_lp"),
              ("local.get", "r"), ("local.get", "rank"), ("i32.ge_s",), ("br_if", "ns_done"),
              ("i32.const", 0x052000), ("local.get", "r"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "c"),
              ("i32.const", 0x030000), ("local.get", "r"), ("local.get", "cols"), ("i32.mul",), ("local.get", "free_c"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "val"),
              ("i32.const", 0x050000), ("local.get", "c"), ("i32.const", 2), ("i32.shl",), ("i32.add",),
              ("local.get", "p"), ("local.get", "val"), ("i32.sub",), ("local.get", "p"), ("i32.rem_u",), ("i32.store", 2, 0),
              ("local.get", "r"), ("i32.const", 1), ("i32.add",), ("local.set", "r"), ("br", "ns_lp"),
            ("end",), ("end",),
          ("end",),
        ("end",)])
    l2.add_func("op_perturb_witness", [("idx", "i32"), ("delta", "i32"), ("p", "i32")], [], [("addr", "i32")], [
        ("local.get", "delta"), ("i32.const", 0), ("i32.ne",),
        ("if", "void"),
          ("i32.const", 0x050000), ("local.get", "idx"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.set", "addr"),
          ("local.get", "addr"), ("local.get", "addr"), ("i32.load", 2, 0), ("local.get", "delta"), ("i32.add",), ("local.get", "p"), ("i32.rem_u",), ("i32.store", 2, 0),
        ("end",)])
    l2.add_func("op_mod_matvec_residual", [("rows", "i32"), ("cols", "i32"), ("p", "i32")], [], [
        ("r", "i32"), ("c", "i32"), ("acc", "i32"), ("bad", "i32"), ("nz", "i32"), ("rhs", "i32"), ("mode", "i32")
    ], [
        ("i32.const", 0), ("local.set", "bad"), ("i32.const", 0), ("local.set", "nz"), ("i32.const", 0x0220), ("i32.load", 2, 0), ("local.set", "mode"),
        ("i32.const", 0), ("local.set", "c"),
        ("block", "void", "nz_done"), ("loop", "void", "nz_lp"),
          ("local.get", "c"), ("local.get", "cols"), ("i32.ge_s",), ("br_if", "nz_done"),
          ("i32.const", 0x050000), ("local.get", "c"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.const", 0), ("i32.ne",),
          ("if", "void"), ("local.get", "nz"), ("i32.const", 1), ("i32.add",), ("local.set", "nz"), ("end",),
          ("local.get", "c"), ("i32.const", 1), ("i32.add",), ("local.set", "c"), ("br", "nz_lp"),
        ("end",), ("end",),
        ("i32.const", 0), ("local.set", "r"),
        ("block", "void", "r_done"), ("loop", "void", "r_lp"),
          ("local.get", "r"), ("local.get", "rows"), ("i32.ge_s",), ("br_if", "r_done"),
          ("i32.const", 0), ("local.set", "acc"), ("i32.const", 0), ("local.set", "c"),
          ("block", "void", "c_done"), ("loop", "void", "c_lp"),
            ("local.get", "c"), ("local.get", "cols"), ("i32.ge_s",), ("br_if", "c_done"),
            ("i32.const", 0x010000), ("local.get", "r"), ("local.get", "cols"), ("i32.mul",), ("local.get", "c"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0),
            ("i32.const", 0x050000), ("local.get", "c"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0),
            ("local.get", "p"), ("call", "mod_mul"), ("local.get", "acc"), ("i32.add",), ("local.get", "p"), ("i32.rem_u",), ("local.set", "acc"),
            ("local.get", "c"), ("i32.const", 1), ("i32.add",), ("local.set", "c"), ("br", "c_lp"),
          ("end",), ("end",),
          ("local.get", "mode"), ("i32.const", 1), ("i32.eq",),
          ("if", "i32"), ("i32.const", 0x051000), ("local.get", "r"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.get", "p"), ("i32.rem_u",),
          ("else",), ("i32.const", 0), ("end",), ("local.set", "rhs"),
          ("local.get", "acc"), ("local.get", "rhs"), ("i32.ne",), ("if", "void"), ("local.get", "bad"), ("i32.const", 1), ("i32.add",), ("local.set", "bad"), ("end",),
          ("local.get", "r"), ("i32.const", 1), ("i32.add",), ("local.set", "r"), ("br", "r_lp"),
        ("end",), ("end",),
        ("i32.const", 0x020C), ("local.get", "bad"), ("i32.store", 2, 0), ("i32.const", 0x0210), ("local.get", "nz"), ("i32.store", 2, 0),
        ("i32.const", 0x0214), ("local.get", "bad"), ("i32.eqz",), ("local.get", "mode"), ("i32.const", 1), ("i32.eq",), ("local.get", "nz"), ("i32.const", 0), ("i32.gt_s",), ("i32.or",), ("i32.and",), ("i32.store", 2, 0)])
    l2.add_func("op_csr_hypergraph_init", [("target_lo", "i32"), ("target_hi", "i32"), ("cost_model", "i32")], [], [
        ("n", "i32"), ("m_e", "i32"), ("v", "i32"), ("e", "i32"), ("inc", "i32"), ("toff", "i32"), ("tlen", "i32"), ("k", "i32"), ("u", "i32"), ("t_mask", "i64"), ("tgt_cnt", "i32")
    ], [
        ("i32.const", 0x100000), ("i32.load", 2, 0), ("local.set", "n"), ("i32.const", 0x100004), ("i32.load", 2, 0), ("local.set", "m_e"),
        ("i32.const", 0x100008), ("local.get", "cost_model"), ("i32.store", 2, 0),
        ("local.get", "target_lo"), ("i64.extend_i32_u",), ("local.get", "target_hi"), ("i64.extend_i32_u",), ("i64.const", 32), ("i64.shl",), ("i64.or",), ("local.set", "t_mask"),
        ("local.get", "t_mask"), ("i64.const", 0), ("i64.ne",), ("if", "void"), ("i32.const", 0x100018), ("local.get", "t_mask"), ("i64.store", 3, 0), ("else",), ("i32.const", 0x100018), ("i64.load", 3, 0), ("local.set", "t_mask"), ("end",),
        ("i32.const", 0), ("local.set", "v"), ("i32.const", 0), ("local.set", "tgt_cnt"),
        ("block", "void", "v_done"), ("loop", "void", "v_lp"),
          ("local.get", "v"), ("local.get", "n"), ("i32.ge_s",), ("br_if", "v_done"),
          ("i32.const", 0x105000), ("local.get", "v"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", 0), ("i32.store", 2, 0),
          ("i32.const", 0x108000), ("local.get", "v"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", 0), ("i32.store", 2, 0),
          ("i32.const", 0x10A000), ("local.get", "v"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", -1), ("i32.store", 2, 0),
          ("i32.const", 0x107000), ("local.get", "v"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.const", 0), ("i32.ne",),
          ("if", "void"), ("local.get", "tgt_cnt"), ("i32.const", 1), ("i32.add",), ("local.set", "tgt_cnt"), ("end",),
          ("local.get", "v"), ("i32.const", 1), ("i32.add",), ("local.set", "v"), ("br", "v_lp"),
        ("end",), ("end",),
        ("i32.const", 0x10000C), ("local.get", "tgt_cnt"), ("i32.store", 2, 0),
        ("i32.const", 0), ("local.set", "inc"), ("i32.const", 0), ("local.set", "e"),
        ("block", "void", "e_done"), ("loop", "void", "e_lp"),
          ("local.get", "e"), ("local.get", "m_e"), ("i32.ge_s",), ("br_if", "e_done"),
          ("i32.const", 0x110000), ("local.get", "e"), ("i32.const", 4), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "toff"),
          ("i32.const", 0x110000), ("local.get", "e"), ("i32.const", 4), ("i32.shl",), ("i32.add",), ("i32.load", 2, 4), ("local.set", "tlen"),
          ("i32.const", 0x120000), ("local.get", "e"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.get", "tlen"), ("i32.store", 2, 0),
          ("i32.const", 0), ("local.set", "k"),
          ("block", "void", "k_done"), ("loop", "void", "k_lp"),
            ("local.get", "k"), ("local.get", "tlen"), ("i32.ge_s",), ("br_if", "k_done"),
            ("i32.const", 0x122000), ("local.get", "toff"), ("local.get", "k"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "u"),
            ("i32.const", 0x130000), ("local.get", "inc"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.get", "e"), ("i32.store", 2, 0),
            ("i32.const", 0x138000), ("local.get", "inc"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", 0x10A000), ("local.get", "u"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.store", 2, 0),
            ("i32.const", 0x10A000), ("local.get", "u"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.get", "inc"), ("i32.store", 2, 0),
            ("local.get", "inc"), ("i32.const", 1), ("i32.add",), ("local.set", "inc"), ("local.get", "k"), ("i32.const", 1), ("i32.add",), ("local.set", "k"), ("br", "k_lp"),
          ("end",), ("end",),
          ("local.get", "e"), ("i32.const", 1), ("i32.add",), ("local.set", "e"), ("br", "e_lp"),
        ("end",), ("end",)])
    l2.add_func("op_csr_seed_bases", [], [], [("n", "i32"), ("v", "i32"), ("off", "i32"), ("st", "i32"), ("bc", "i32")], [
        ("i32.const", 0x100000), ("i32.load", 2, 0), ("local.set", "n"), ("i32.const", 0), ("local.set", "v"),
        ("block", "void", "done"), ("loop", "void", "lp"),
          ("local.get", "v"), ("local.get", "n"), ("i32.ge_s",), ("br_if", "done"),
          ("local.get", "v"), ("i32.const", 2), ("i32.shl",), ("local.set", "off"),
          ("i32.const", 0x101000), ("local.get", "off"), ("i32.add",), ("i32.load", 2, 0), ("local.set", "st"),
          ("i32.const", 0x102000), ("local.get", "off"), ("i32.add",), ("i32.load", 2, 0), ("local.set", "bc"),
          ("local.get", "st"), ("i32.const", 1), ("i32.eq",), ("local.get", "bc"), ("i32.const", INF_DIST), ("i32.lt_s",), ("i32.and",),
          ("if", "void"), ("i32.const", 0x103000), ("local.get", "off"), ("i32.add",), ("local.get", "bc"), ("i32.store", 2, 0), ("i32.const", 0x104000), ("local.get", "off"), ("i32.add",), ("i32.const", -1), ("i32.store", 2, 0),
          ("else",), ("i32.const", 0x103000), ("local.get", "off"), ("i32.add",), ("i32.const", INF_DIST), ("i32.store", 2, 0), ("i32.const", 0x104000), ("local.get", "off"), ("i32.add",), ("i32.const", -2), ("i32.store", 2, 0), ("end",),
          ("local.get", "v"), ("i32.const", 1), ("i32.add",), ("local.set", "v"), ("br", "lp"),
        ("end",), ("end",)])
    l2.add_func("op_csr_sbt_dijkstra", [], [], [
        ("n", "i32"), ("cmodel", "i32"), ("pass", "i32"), ("v", "i32"), ("best_u", "i32"), ("best_d", "i32"), ("dv", "i32"), ("inc", "i32"), ("e", "i32"), ("e_addr", "i32"), ("rem", "i32"), ("toff", "i32"), ("tlen", "i32"), ("head", "i32"), ("wf", "i32"), ("w", "i32"), ("k", "i32"), ("tu", "i32"), ("dtu", "i32"), ("agg", "i32"), ("poison", "i32"), ("total", "i32"), ("relax_cnt", "i32"), ("conflict", "i32")
    ], [
        ("i32.const", 0x100000), ("i32.load", 2, 0), ("local.set", "n"), ("i32.const", 0x100008), ("i32.load", 2, 0), ("local.set", "cmodel"),
        ("i32.const", 0), ("local.set", "relax_cnt"), ("i32.const", 0), ("local.set", "conflict"), ("i32.const", 0), ("local.set", "pass"),
        ("block", "void", "outer_done"), ("loop", "void", "outer_lp"),
          ("local.get", "pass"), ("local.get", "n"), ("i32.ge_s",), ("br_if", "outer_done"),
          ("i32.const", -1), ("local.set", "best_u"), ("i32.const", INF_DIST), ("local.set", "best_d"), ("i32.const", 0), ("local.set", "v"),
          ("block", "void", "find_done"), ("loop", "void", "find_lp"),
            ("local.get", "v"), ("local.get", "n"), ("i32.ge_s",), ("br_if", "find_done"),
            ("i32.const", 0x105000), ("local.get", "v"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.eqz",),
            ("if", "void"),
              ("i32.const", 0x103000), ("local.get", "v"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "dv"),
              ("local.get", "dv"), ("local.get", "best_d"), ("i32.lt_s",), ("if", "void"), ("local.get", "dv"), ("local.set", "best_d"), ("local.get", "v"), ("local.set", "best_u"), ("end",),
            ("end",), ("local.get", "v"), ("i32.const", 1), ("i32.add",), ("local.set", "v"), ("br", "find_lp"),
          ("end",), ("end",),
          ("local.get", "best_u"), ("i32.const", 0), ("i32.lt_s",), ("br_if", "outer_done"),
          ("i32.const", 0x105000), ("local.get", "best_u"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", 1), ("i32.store", 2, 0),
          ("i32.const", 0x10A000), ("local.get", "best_u"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "inc"),
          ("block", "void", "fs_done"), ("loop", "void", "fs_lp"),
            ("local.get", "inc"), ("i32.const", 0), ("i32.lt_s",), ("br_if", "fs_done"),
            ("i32.const", 0x130000), ("local.get", "inc"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "e"),
            ("i32.const", 0x120000), ("local.get", "e"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.const", 1), ("i32.sub",), ("local.set", "rem"),
            ("i32.const", 0x120000), ("local.get", "e"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.get", "rem"), ("i32.store", 2, 0),
            ("local.get", "rem"), ("i32.eqz",),
            ("if", "void"),
              ("i32.const", 0x110000), ("local.get", "e"), ("i32.const", 4), ("i32.shl",), ("i32.add",), ("local.set", "e_addr"),
              ("local.get", "e_addr"), ("i32.load", 2, 0), ("local.set", "toff"), ("local.get", "e_addr"), ("i32.load", 2, 4), ("local.set", "tlen"),
              ("local.get", "e_addr"), ("i32.load", 2, 8), ("local.set", "head"), ("local.get", "e_addr"), ("i32.load", 2, 12), ("local.set", "wf"),
              ("local.get", "wf"), ("i32.const", 65536), ("i32.and",), ("i32.eqz",),
              ("if", "void"),
                ("i32.const", 0), ("local.set", "poison"), ("i32.const", 0), ("local.set", "agg"), ("i32.const", 0), ("local.set", "k"),
                ("block", "void", "tk_done"), ("loop", "void", "tk_lp"),
                  ("local.get", "k"), ("local.get", "tlen"), ("i32.ge_s",), ("br_if", "tk_done"),
                  ("i32.const", 0x122000), ("local.get", "toff"), ("local.get", "k"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "tu"),
                  ("i32.const", 0x101000), ("local.get", "tu"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.const", 2), ("i32.eq",),
                  ("if", "void"), ("i32.const", 1), ("local.set", "poison"), ("br", "tk_done"), ("end",),
                  ("i32.const", 0x103000), ("local.get", "tu"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "dtu"),
                  ("local.get", "cmodel"), ("i32.const", 1), ("i32.eq",),
                  ("if", "void"), ("local.get", "dtu"), ("local.get", "agg"), ("i32.gt_s",), ("if", "void"), ("local.get", "dtu"), ("local.set", "agg"), ("end",),
                  ("else",), ("local.get", "agg"), ("local.get", "dtu"), ("i32.add",), ("local.set", "agg"), ("local.get", "agg"), ("i32.const", INF_DIST), ("i32.ge_s",), ("if", "void"), ("i32.const", INF_DIST), ("local.set", "agg"), ("end",), ("end",),
                  ("local.get", "k"), ("i32.const", 1), ("i32.add",), ("local.set", "k"), ("br", "tk_lp"),
                ("end",), ("end",),
                ("local.get", "poison"), ("i32.eqz",),
                ("if", "void"),
                  ("local.get", "relax_cnt"), ("i32.const", 1), ("i32.add",), ("local.set", "relax_cnt"),
                  ("i32.const", 0x101000), ("local.get", "head"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.const", 2), ("i32.eq",),
                  ("if", "void"), ("i32.const", 1), ("local.set", "conflict"),
                  ("else",),
                    ("local.get", "wf"), ("i32.const", 65535), ("i32.and",), ("local.set", "w"),
                    ("local.get", "w"), ("i32.const", 1), ("i32.lt_s",), ("if", "void"), ("i32.const", 1), ("local.set", "w"), ("end",),
                    ("local.get", "w"), ("local.get", "agg"), ("i32.add",), ("local.set", "total"),
                    ("local.get", "total"), ("i32.const", INF_DIST), ("i32.lt_s",),
                    ("if", "void"),
                      ("local.get", "total"), ("i32.const", 0x103000), ("local.get", "head"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.lt_s",),
                      ("if", "void"),
                        ("i32.const", 0x103000), ("local.get", "head"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.get", "total"), ("i32.store", 2, 0),
                        ("i32.const", 0x104000), ("local.get", "head"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.get", "e"), ("i32.store", 2, 0),
                      ("end",),
                    ("end",),
                  ("end",),
                ("end",),
              ("end",),
            ("end",),
            ("i32.const", 0x138000), ("local.get", "inc"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "inc"), ("br", "fs_lp"),
          ("end",), ("end",),
          ("local.get", "pass"), ("i32.const", 1), ("i32.add",), ("local.set", "pass"), ("br", "outer_lp"),
        ("end",), ("end",),
        ("i32.const", 0x100024), ("local.get", "relax_cnt"), ("i32.store", 2, 0), ("i32.const", 0x100028), ("local.get", "conflict"), ("i32.store", 2, 0)])
    l2.add_func("op_csr_verify_cert", [], [], [
        ("n", "i32"), ("v", "i32"), ("sp", "i32"), ("curr", "i32"), ("pe", "i32"), ("dv", "i32"), ("dcurr", "i32"), ("max_c", "i32"), ("toff", "i32"), ("tlen", "i32"), ("k", "i32"), ("tu", "i32"), ("st", "i32"), ("unreach", "i32"), ("ref_touch", "i32"), ("skip_base", "i32"), ("inf_cov", "i32"), ("order_bad", "i32"), ("f_inf", "i32"), ("f_nonref", "i32"), ("f_triv", "i32"), ("f_fin", "i32"), ("cert", "i32")
    ], [
        ("i32.const", 0x100000), ("i32.load", 2, 0), ("local.set", "n"),
        ("i32.const", 0), ("local.set", "sp"), ("i32.const", 0), ("local.set", "max_c"), ("i32.const", 0), ("local.set", "unreach"), ("i32.const", 0), ("local.set", "ref_touch"), ("i32.const", 0), ("local.set", "skip_base"), ("i32.const", 0), ("local.set", "inf_cov"), ("i32.const", 0), ("local.set", "order_bad"),
        ("i32.const", 0), ("local.set", "v"),
        ("block", "void", "init_done"), ("loop", "void", "init_lp"),
          ("local.get", "v"), ("local.get", "n"), ("i32.ge_s",), ("br_if", "init_done"),
          ("i32.const", 0x107000), ("local.get", "v"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.const", 0), ("i32.ne",),
          ("if", "void"),
            ("i32.const", 0x106000), ("local.get", "v"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.const", 0), ("i32.ne",), ("if", "void"), ("i32.const", 1), ("local.set", "inf_cov"), ("end",),
            ("i32.const", 0x101000), ("local.get", "v"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.const", 2), ("i32.eq",), ("if", "void"), ("i32.const", 1), ("local.set", "ref_touch"), ("end",),
            ("i32.const", 0x103000), ("local.get", "v"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "dv"),
            ("local.get", "dv"), ("i32.const", INF_DIST), ("i32.ge_s",), ("if", "void"), ("local.get", "unreach"), ("i32.const", 1), ("i32.add",), ("local.set", "unreach"),
            ("else",), ("local.get", "dv"), ("local.get", "max_c"), ("i32.gt_s",), ("if", "void"), ("local.get", "dv"), ("local.set", "max_c"), ("end",),
              ("i32.const", 0x109000), ("local.get", "sp"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.get", "v"), ("i32.store", 2, 0), ("local.get", "sp"), ("i32.const", 1), ("i32.add",), ("local.set", "sp"), ("end",),
          ("end",), ("local.get", "v"), ("i32.const", 1), ("i32.add",), ("local.set", "v"), ("br", "init_lp"),
        ("end",), ("end",),
        ("block", "void", "dfs_done"), ("loop", "void", "dfs_lp"),
          ("local.get", "sp"), ("i32.const", 0), ("i32.le_s",), ("br_if", "dfs_done"),
          ("local.get", "sp"), ("i32.const", 1), ("i32.sub",), ("local.set", "sp"),
          ("i32.const", 0x109000), ("local.get", "sp"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "curr"),
          ("i32.const", 0x108000), ("local.get", "curr"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.eqz",),
          ("if", "void"),
            ("i32.const", 0x108000), ("local.get", "curr"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.const", 1), ("i32.store", 2, 0),
            ("i32.const", 0x101000), ("local.get", "curr"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "st"),
            ("local.get", "st"), ("i32.const", 2), ("i32.eq",), ("if", "void"), ("i32.const", 1), ("local.set", "ref_touch"), ("end",),
            ("i32.const", 0x103000), ("local.get", "curr"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "dcurr"),
            ("i32.const", 0x104000), ("local.get", "curr"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "pe"),
            ("local.get", "pe"), ("i32.const", -1), ("i32.eq",),
            ("if", "void"), ("local.get", "st"), ("i32.const", 1), ("i32.ne",), ("if", "void"), ("i32.const", 1), ("local.set", "skip_base"), ("end",),
            ("else",),
              ("local.get", "pe"), ("i32.const", 0), ("i32.ge_s",),
              ("if", "void"),
                ("i32.const", 0x110000), ("local.get", "pe"), ("i32.const", 4), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "toff"),
                ("i32.const", 0x110000), ("local.get", "pe"), ("i32.const", 4), ("i32.shl",), ("i32.add",), ("i32.load", 2, 4), ("local.set", "tlen"),
                ("i32.const", 0), ("local.set", "k"),
                ("block", "void", "pk_done"), ("loop", "void", "pk_lp"),
                  ("local.get", "k"), ("local.get", "tlen"), ("i32.ge_s",), ("br_if", "pk_done"),
                  ("i32.const", 0x122000), ("local.get", "toff"), ("local.get", "k"), ("i32.add",), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.set", "tu"),
                  ("i32.const", 0x103000), ("local.get", "tu"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("local.get", "dcurr"), ("i32.ge_s",),
                  ("if", "void"), ("i32.const", 1), ("local.set", "order_bad"), ("end",),
                  ("i32.const", 0x108000), ("local.get", "tu"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("i32.load", 2, 0), ("i32.eqz",),
                  ("if", "void"), ("local.get", "sp"), ("i32.const", 1024), ("i32.lt_s",), ("if", "void"), ("i32.const", 0x109000), ("local.get", "sp"), ("i32.const", 2), ("i32.shl",), ("i32.add",), ("local.get", "tu"), ("i32.store", 2, 0), ("local.get", "sp"), ("i32.const", 1), ("i32.add",), ("local.set", "sp"), ("end",), ("end",),
                  ("local.get", "k"), ("i32.const", 1), ("i32.add",), ("local.set", "k"), ("br", "pk_lp"),
                ("end",), ("end",),
              ("else",), ("i32.const", 1), ("local.set", "skip_base"), ("end",),
            ("end",),
          ("end",), ("br", "dfs_lp"),
        ("end",), ("end",),
        ("i32.const", 0x100020), ("local.get", "max_c"), ("i32.store", 2, 0),
        ("local.get", "inf_cov"), ("local.set", "f_inf"),
        ("local.get", "ref_touch"), ("i32.eqz",), ("i32.const", 0x100028), ("i32.load", 2, 0), ("i32.eqz",), ("i32.and",), ("local.get", "order_bad"), ("i32.eqz",), ("i32.and",), ("local.set", "f_nonref"),
        ("local.get", "skip_base"), ("i32.eqz",), ("local.set", "f_triv"),
        ("i32.const", 0x10000C), ("i32.load", 2, 0), ("i32.const", 0), ("i32.gt_s",), ("local.get", "unreach"), ("i32.eqz",), ("i32.and",), ("local.set", "f_fin"),
        ("local.get", "f_inf"), ("local.get", "f_nonref"), ("i32.and",), ("local.get", "f_triv"), ("local.get", "f_fin"), ("i32.and",), ("i32.and",), ("local.set", "cert"),
        ("i32.const", 0x10002C), ("local.get", "f_inf"), ("i32.store", 2, 0), ("i32.const", 0x100030), ("local.get", "f_nonref"), ("i32.store", 2, 0),
        ("i32.const", 0x100034), ("local.get", "f_triv"), ("i32.store", 2, 0), ("i32.const", 0x100038), ("local.get", "cert"), ("i32.store", 2, 0),
        ("i32.const", 0x10003C), ("local.get", "f_fin"), ("i32.store", 2, 0), ("i32.const", 0x000214), ("local.get", "cert"), ("i32.store", 2, 0)])
    l2.add_func("run_vm", [("max_fuel", "i32")], ["i32"], [
        ("pc", "i32"), ("fuel", "i32"), ("base", "i32"), ("op", "i32"), ("a0", "i32"), ("a1", "i32"), ("a2", "i32")
    ], [
        ("i32.const", 0), ("local.set", "pc"), ("i32.const", 0), ("local.set", "fuel"),
        ("i32.const", 0x0200), ("i32.const", 0), ("i32.store", 2, 0), ("i32.const", 0x0204), ("i32.const", 0), ("i32.store", 2, 0), ("i32.const", 0x0228), ("i32.const", 0), ("i32.store", 2, 0),
        ("block", "void", "vm_exit"), ("loop", "void", "vm_step"),
          ("local.get", "pc"), ("i32.const", 32), ("i32.ge_u",), ("if", "void"), ("i32.const", 0x0200), ("local.get", "fuel"), ("i32.store", 2, 0), ("i32.const", 0x0204), ("i32.const", 1), ("i32.store", 2, 0), ("local.get", "fuel"), ("return",), ("end",),
          ("local.get", "fuel"), ("local.get", "max_fuel"), ("i32.ge_s",), ("if", "void"), ("i32.const", 0x0200), ("local.get", "fuel"), ("i32.store", 2, 0), ("i32.const", 0x0204), ("i32.const", 0), ("i32.store", 2, 0), ("i32.const", -1), ("return",), ("end",),
          ("local.get", "fuel"), ("i32.const", 1), ("i32.add",), ("local.set", "fuel"),
          ("local.get", "pc"), ("i32.const", 4), ("i32.shl",), ("local.set", "base"),
          ("local.get", "base"), ("i32.load", 2, 0), ("local.set", "op"), ("local.get", "base"), ("i32.load", 2, 4), ("local.set", "a0"),
          ("local.get", "base"), ("i32.load", 2, 8), ("local.set", "a1"), ("local.get", "base"), ("i32.load", 2, 12), ("local.set", "a2"),
          ("local.get", "op"), ("i32.const", 1), ("i32.eq",), ("if", "void"), ("i32.const", 0x0214), ("i32.const", 0), ("i32.store", 2, 0), ("i32.const", 0x100038), ("i32.const", 0), ("i32.store", 2, 0), ("end",),
          ("local.get", "op"), ("i32.const", 2), ("i32.eq",), ("if", "void"), ("local.get", "a0"), ("local.get", "a1"), ("local.get", "a2"), ("call", "op_mod_matvec_residual"), ("end",),
          ("local.get", "op"), ("i32.const", 3), ("i32.eq",), ("if", "void"), ("local.get", "a0"), ("local.get", "a1"), ("local.get", "a2"), ("call", "op_mod_rref"), ("end",),
          ("local.get", "op"), ("i32.const", 4), ("i32.eq",), ("if", "void"), ("local.get", "a0"), ("local.get", "a1"), ("local.get", "a2"), ("call", "op_perturb_witness"), ("end",),
          ("local.get", "op"), ("i32.const", 5), ("i32.eq",), ("if", "void"), ("i32.const", 0x0220), ("i32.const", 1), ("i32.store", 2, 0), ("local.get", "a0"), ("local.get", "a1"), ("local.get", "a2"), ("call", "op_mod_rref"), ("local.get", "a0"), ("local.get", "a1"), ("local.get", "a2"), ("call", "op_mod_matvec_residual"), ("end",),
          ("local.get", "op"), ("i32.const", 6), ("i32.eq",), ("if", "void"), ("i32.const", 0x0214), ("i32.load", 2, 0), ("i32.eqz",), ("if", "void"), ("local.get", "a0"), ("i32.const", 31), ("i32.and",), ("local.set", "pc"), ("br", "vm_step"), ("end",), ("end",),
          ("local.get", "op"), ("i32.const", 7), ("i32.eq",), ("if", "void"), ("i32.const", 0x0200), ("local.get", "fuel"), ("i32.store", 2, 0), ("i32.const", 0x0204), ("i32.const", 1), ("i32.store", 2, 0), ("local.get", "fuel"), ("return",), ("end",),
          ("local.get", "op"), ("i32.const", 8), ("i32.eq",), ("if", "void"), ("i32.const", 0x0200), ("local.get", "fuel"), ("i32.store", 2, 0), ("i32.const", 0x0204), ("i32.const", 0), ("i32.store", 2, 0), ("i32.const", 0x0228), ("i32.const", 1), ("i32.store", 2, 0), ("local.get", "fuel"), ("return",), ("end",),
          ("local.get", "op"), ("i32.const", 9), ("i32.eq",), ("if", "void"), ("local.get", "a0"), ("local.get", "a1"), ("local.get", "a2"), ("call", "op_csr_hypergraph_init"), ("end",),
          ("local.get", "op"), ("i32.const", 10), ("i32.eq",), ("if", "void"), ("call", "op_csr_seed_bases"), ("end",),
          ("local.get", "op"), ("i32.const", 11), ("i32.eq",), ("if", "void"), ("call", "op_csr_sbt_dijkstra"), ("end",),
          ("local.get", "op"), ("i32.const", 12), ("i32.eq",), ("if", "void"), ("call", "op_csr_verify_cert"), ("end",),
          ("local.get", "pc"), ("i32.const", 1), ("i32.add",), ("local.set", "pc"), ("br", "vm_step"),
        ("end",), ("end",), ("local.get", "fuel")], export_name="run_vm")
    return l2


def materialize_wasm_artifacts(out_dir: Path) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    l1 = build_layer1_module()
    l2 = build_layer2_module(memory_pages=32)
    l1_wat, l1_wasm = l1.to_wat(), l1.to_wasm_bytes()
    l2_wat, l2_wasm = l2.to_wat(), l2.to_wasm_bytes()
    (out_dir / "layer1_quotient_triage_v3.wat").write_text(l1_wat, encoding="utf-8")
    (out_dir / "layer1_quotient_triage_v3.wasm").write_bytes(l1_wasm)
    (out_dir / "layer2_hypergraph_algebra_vm_v3.wat").write_text(l2_wat, encoding="utf-8")
    (out_dir / "layer2_hypergraph_algebra_vm_v3.wasm").write_bytes(l2_wasm)
    vm1 = PurePythonWasmVM(l1_wasm)
    vm2 = PurePythonWasmVM(l2_wasm)
    return {
        "layer1_wasm_bytes": len(l1_wasm),
        "layer2_wasm_bytes": len(l2_wasm),
        "clean_room_seed_plus_wasm_bits": (len(l1_wasm) + len(l2_wasm) + 8) * 8,
        "layer1_exports": sorted(vm1.exports.keys()),
        "layer2_exports": sorted(vm2.exports.keys()),
    }
