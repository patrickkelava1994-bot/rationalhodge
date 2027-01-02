"""Named coefficient-level controls. Their geometric labels are external inputs."""

from __future__ import annotations

import json
from .zero_residual import fermat114_problem


def kummer_problem():
    """Compute the target from the three published elimination coefficients."""
    def multiply(*factors):
        out = {(0, 0): 1}
        for poly in factors:
            product = {}
            for (i, j), x in out.items():
                for (k, l), y in poly.items():
                    key = (i + k, j + l)
                    product[key] = product.get(key, 0) + x*y
            out = product
        return out

    a2 = {(0, 2): 4, (2, 0): 4, (2, 2): -4}
    a1 = {(2, 0): -4, (0, 2): -4}
    # v²(u² - 1)² + u²(v² + 1)²
    a0 = {(4, 2): 1, (2, 4): 1, (0, 2): 1, (2, 0): 1}
    delta = multiply(a1, a1)
    for key, c in multiply(a2, a0).items():
        delta[key] = delta.get(key, 0) - 4*c
    target = []
    for (u, v), c in sorted(delta.items()):
        if c:
            if min(u, v) < 2 or c % 16:
                raise ArithmeticError("Cannot divide discriminant by 16u²v²")
            target.append([c // 16, [u - 2, v - 2]])
    basis = [[[1, e]] for e in ([4, 2], [2, 4], [4, 0], [0, 4], [2, 2], [2, 0], [0, 2])]
    return {"variables": ["u", "v"], "basis": basis, "target": target}


def controls():
    # The same sextic support is used for both positive and negative examples.
    kummer = kummer_problem()
    nonkummer = {**kummer, "target": [[-1, [5, 1]], [-1, [0, 5]], [-1, [0, 0]]]}
    tiny = {**kummer, "target": kummer["target"] + [["1/100000000000000", [0, 0]]]}
    return {
        "kummer_chart": {"problem": kummer, "training": {"expand_every": 8, "device": "cpu"}},
        "non_kummer_double_sextic": {"problem": nonkummer, "candidate_q": [1, 1, -1, -1, -2, 1, 1]},
        "tiny_constant": {"problem": tiny, "training": {"device": "cpu"}},
        "fermat114_euler": {"problem": fermat114_problem(), "training": {"device": "cpu"}},
        "unresolved_nonhalting": {"problem": kummer, "candidate_q": [1, 1, -1, -1, -2, 1, 1],
                                  "unresolved_obligations": ["nonhalting remains unproved"]},
        "degree_limit": {"problem": fermat114_problem(), "degree_rung": 113},
    }


def calls():
    for label, arguments in controls().items():
        yield {"jsonrpc": "2.0", "method": "tools/call", "id": label,
               "params": {"name": "glove_symbolic_gradient", "arguments": arguments}}


if __name__ == "__main__":
    for call in calls():
        print(json.dumps(call, separators=(",", ":")))
