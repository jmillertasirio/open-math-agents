"""Emit self-contained Lean proof modules from the integer parameters in plans.tsv."""

from pathlib import Path

TARGET = 10**9


def ordinary(m, x):
    return (m-2)*x*(x-1)//2+x


def tag(g, j, k):
    return f"Row{g}_{j}_{k}"


def row_source(g, j, k, choices):
    name = tag(g, j, k)
    m = f"OeisA255916.IsSumOfGmPjPk {g} n {j} {k}"
    body = f"""import ABand

/-! Every integer through 10^9 for the triple ({g}, {j}, {k}). -/
namespace Mixed.{name}

"""
    last = 0
    for i, (b, l, h, x, z, d) in enumerate(choices):
        if not 0 <= b <= l == last < h:
            raise ValueError((g, j, k, b, l, h, last))
        last = h
        body += f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000000 in
theorem part{i} : ∀ n : ℕ, {ordinary(j, l)}≤n → n<{ordinary(j, h)} → {m} :=
  band (m:={g}) (j:={j}) (k:={k}) (b:={b}) (skip:={l-b}) (count:={h-b})
    (blocks:={x}) (shifts:={z}) (d:={d}) (by decide +kernel)

"""
    if ordinary(j, last)<=TARGET:
        raise ValueError(f'Incomplete plan for {name}')

    def tree(lo, hi):
        if lo + 1 == hi:
            return f"part{lo}"
        mid = (lo + hi) // 2
        return f"(glue {tree(lo, mid)} {tree(mid, hi)})"
    return body+f"""theorem billion (n : ℕ) (h : n≤{TARGET}) : {m} :=
  {tree(0, len(choices))} n (Nat.zero_le n) (by omega)

end Mixed.{name}
"""


def generate():
    plans = {}
    src = Path(__file__).with_name("plans.tsv")
    for line in src.read_text().splitlines()[1:]:
        g, j, k, *params = map(int,line.split())
        plans.setdefault((g, j, k), []).append(params)
    for row, choices in plans.items():
        yield tag(*row), row_source(*row, choices)
