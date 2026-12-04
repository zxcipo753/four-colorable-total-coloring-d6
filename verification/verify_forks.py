"""Check the explicit recolorings in Table 1 for every labelled pentagon layout."""
from itertools import permutations, product
from pathlib import Path


ORDER = tuple(range(5))
ROWS = {
    # Rim blocks U, V, (W), followed by the two spoke blocks.
    "distinct": ("32302", "01202", "13013", "10121", "010-3"),
    1: ("01213", "31012", "12302", "23030"),
    2: ("01232", "20321", "32011", "13300"),
}


def check(edges, colors, allowed, blanks):
    if len(edges) != len(colors) or colors.count("-") != blanks:
        raise ValueError("Incorrect number of edges or blanks")
    if len({frozenset(e) for e in edges}) != len(edges):
        raise ValueError("Repeated edge")
    used = [set() for _ in allowed]
    for (u, v), symbol in zip(edges, colors):
        if u == v:
            raise ValueError("Loop")
        if symbol == "-":
            continue
        hue = int(symbol)
        if any(hue not in allowed[x] or hue in used[x] for x in (u, v)):
            raise ValueError("Conflict or hue unavailable at an endpoint")
        used[u].add(hue)
        used[v].add(hue)


def rim(block, transform):
    return [(5 * block + transform(i), 5 * block + transform((i + 1) % 5))
            for i in ORDER]


def legal(p):
    return all((p[(i + 1) % 5] - p[i]) % 5 in (2, 3) for i in ORDER)


def certify(p, q, shared):
    # An isomorphism sends normalized source label i to sign*i and normalized
    # target labels 2*i to p[sign*i]. For distinct targets use q separately.
    for sign in (1, -1):
        src = lambda i: (sign * i) % 5
        first = lambda j: p[src((3 * j) % 5)]
        second = first if shared else lambda j: q[src((3 * j) % 5)]
        for kind, row in ROWS.items():
            if (kind == "distinct") == shared:
                continue
            shift = kind if shared else 0
            if any(q[src(i)] != second((2 * i + shift) % 5) for i in ORDER):
                continue
            v, w = 1, 1 if shared else 2
            edges = rim(0, src) + rim(v, first)
            if not shared:
                edges += rim(w, second)
            edges += [(src(i), 5 * v + p[src(i)]) for i in ORDER]
            edges += [(src(i), 5 * w + q[src(i)]) for i in ORDER]
            palette = [set(range(4)) for _ in range(10 if shared else 15)]
            if not shared:
                palette[5:10] = [{0, 1, 2} for _ in ORDER]
                palette[10:15] = [{0, 1, 3} for _ in ORDER]
            physical = rim(0, lambda i: i) + rim(v, lambda i: i)
            if not shared:
                physical += rim(w, lambda i: i)
            physical += [(i, 5 * v + p[i]) for i in ORDER]
            physical += [(i, 5 * w + q[i]) for i in ORDER]
            if {frozenset(e) for e in edges} != {frozenset(e) for e in physical}:
                raise ValueError("Relabeling did not preserve the physical graph")
            check(edges, "".join(row), palette, 0 if shared else 1)
            return kind
    raise ValueError("Missing normalized layout")


def main():
    maps = [p for p in permutations(ORDER) if legal(p)]
    accepted = {"distinct": 0, 1: 0, 2: 0}
    if len(maps) != 10:
        raise ValueError("Incorrect enumeration of spoke bijections")
    for p, q in product(maps, repeat=2):
        accepted[certify(p, q, False)] += 1
        if all(p[i] != q[i] for i in ORDER):
            accepted[certify(p, q, True)] += 1
    if accepted != {"distinct": 100, 1: 20, 2: 20}:
        raise ValueError("Incorrect layout counts")
    # Compare with the typeset certificate, including every digit and blank.
    manuscript = Path(__file__).resolve().parents[1] / "four-colorable-total-coloring-d6.tex"
    source = manuscript.read_text(encoding="utf-8")
    for kind, row in ROWS.items():
        cells = tuple(row) if kind == "distinct" else (*row[:2], r"\textnormal{--}", *row[2:])
        if " & ".join(cells) not in source:
            raise ValueError("Printed and executable certificates differ")
    print("120 spoke permutations screened; 10 avoid aligned spokes.")
    print("100 distinct-target and 40 shared-target ordered layouts passed.")
    print("All edge incidences, exterior palettes, blanks and printed rows passed.")


if __name__ == "__main__":
    main()

