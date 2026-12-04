"""Exercise the simultaneous construction in Lemma 3.1 on explicit rim systems."""
from itertools import permutations


def edge(x, y):
    return (min(x, y), max(x, y))


def rim_edges(rim):
    return {edge(v, rim[(i+1) % len(rim)]) for i, v in enumerate(rim)}


def chords(rim):
    return [edge(rim[i-1], rim[(i+1) % len(rim)]) for i in range(len(rim))]


def exposed_matching(rim, i):
    # The active color misses site i and covers the path obtained by deleting i.
    n = len(rim)
    return {edge(rim[(i+j) % n], rim[(i+j+1) % n]) for j in range(1, n, 2)}


def prepare(groups, fixed=((), ())):
    potential = []
    for rims, fixed_edges in zip(groups, fixed):
        occupied = set()
        edges = set()
        for rim in rims:
            if len(rim) < 5 or len(rim) % 2 == 0 or len(set(rim)) != len(rim) or occupied.intersection(rim):
                raise ValueError("Invalid same-color rim system")
            occupied.update(rim)
            edges.update(rim_edges(rim))
        for a, b in fixed_edges:
            if a == b or a in occupied or b in occupied:
                raise ValueError("Fixed color fails the matching condition")
            occupied.update((a,b))
            edges.add(edge(a,b))
        potential.append(edges)
    if potential[0] & potential[1]:
        raise ValueError("An active edge occurs in both initial supports")
    choice = {}
    dependent = []
    for color, rims in enumerate(groups):
        for i, rim in enumerate(rims):
            pairs = chords(rim)
            universal = [k for k, ab in enumerate(pairs) if ab not in potential[1-color]]
            if universal:
                choice[color, i] = universal[0]
                continue
            mates = [j for j, other in enumerate(groups[1-color]) if rim_edges(other) == set(pairs)]
            if len(mates) != 1 or len(rim) < 7:
                raise ValueError("Unresolved cycle component or five-clique")
            dependent.append((color, i, mates[0]))
    for color, i, j in dependent:
        other = groups[1-color][j]
        occupied = exposed_matching(other, choice[1-color, j])
        choice[color, i] = next(k for k, ab in enumerate(chords(groups[color][i])) if ab not in occupied)
    actual = [set(map(lambda ab: edge(*ab), es)) for es in fixed]
    for color, rims in enumerate(groups):
        for i, rim in enumerate(rims):
            actual[color].update(exposed_matching(rim, choice[color, i]))
    for color, rims in enumerate(groups):
        for i, rim in enumerate(rims):
            opposite = chords(rim)[choice[color, i]]
            if opposite in actual[0] or opposite in actual[1]:
                raise ValueError("Dirty chord after simultaneous rotation")
    return len(dependent)


def main():
    # All edge-disjoint second rims of the same size, up to its orientation
    # and origin, with the source cycle fixed at orders seven and nine.
    counts = {}
    for n in (7, 9):
        first = tuple(range(n))
        used = rim_edges(first)
        tested = 0
        for tail in permutations(range(1, n)):
            if tail[0] > tail[-1]:
                continue
            second = (0,) + tail
            if not rim_edges(second) & used:
                prepare(([first], [second]))
                tested += 1
        counts[n] = tested
    if any(n < 1 for n in counts.values()):
        raise ValueError("Empty test family")
    print("Edge-disjoint second rims checked at orders 7 and 9:", counts)
    # Disjoint copies allow any number of exceptional rims in both active hues.
    groups = ([], [])
    offset = 0
    for k, n in enumerate(range(7, 102, 2)):
        a = tuple(range(offset, offset+n))
        b = tuple(a[2*i % n] for i in range(n))
        groups[k % 2].append(a)
        groups[1-k % 2].append(b)
        offset += n
    if prepare(groups) != 48:
        raise ValueError("Missing dependent rim in an odd-square family")
    # On a sparse overlap each of the opposite rims can own different chords.
    # Complete partial runs to cycles using private vertices. Single edges
    # can also be fixed, including in a system of any number of other rims.
    for n in (5, 7, 9, 11):
        order = tuple(range(n))
        chord_order = tuple(2*i % n for i in range(n))
        for mask in range((1 << n)-1):
            start = next(i for i in range(n) if not (mask >> i) & 1)
            runs = []
            run = []
            for t in range(1, n+1):
                i = (start+t) % n
                if (mask >> i) & 1:
                    if not run:
                        run.append(chord_order[i])
                    run.append(chord_order[(i+1) % n])
                elif run:
                    runs.append(run)
                    run = []
            other, fixed_edges = [], []
            for j, path in enumerate(runs):
                if len(path) == 2 and j % 2 == 0:
                    fixed_edges.append(tuple(path))
                else:
                    padding = max(2, 7-len(path))
                    padding += (len(path)+padding+1) % 2
                    other.append(tuple(path) + tuple(n+20*j+t for t in range(padding)))
            prepare(([order], other), ((), fixed_edges))
    print("All proper subsets of possible chords checked at orders 5, 7, 9 and 11.")
    print("48 independently paired odd squares at orders 7 through 101 passed.")


if __name__ == "__main__":
    main()
