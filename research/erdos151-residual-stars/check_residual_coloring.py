"""Check the finite link and cut arguments for small residual colorings."""

from itertools import combinations, product


def realizations(degrees):
    """Generate every labeled simple graph with the specified degree sequence."""
    if not degrees:
        yield ()
        return
    if degrees[0] > sum(d > 0 for d in degrees[1:]):
        return
    if sum(degrees) % 2 or max(degrees, default=0) >= len(degrees):
        return
    for neighbors in combinations(
        (i for i, degree in enumerate(degrees[1:], 1) if degree), degrees[0]
    ):
        rest = tuple(d - (i in neighbors) for i, d in enumerate(degrees[1:], 1))
        for edges in realizations(rest):
            yield tuple((0, i) for i in neighbors) + tuple(
                (i + 1, j + 1) for i, j in edges
            )


def triangle_free(edges):
    present = set(edges)
    return all(
        not ({(a, b), (a, c), (b, c)} <= present)
        for a, b, c in combinations(range(8), 3)
    )


def at_most_one_uncut_edge(edges):
    return any(
        sum(((side >> x) ^ (side >> y)) & 1 == 0 for x, y in edges) <= 1
        for side in range(128)
    )


def check_links():
    # Minimum degree two and at most nine edges leave at most two
    # excess degrees. Relabeling puts the high degrees first.
    for degrees in ((2,) * 8, (3, 3) + (2,) * 6, (4,) + (2,) * 7):
        count = 0
        for edges in realizations(degrees):
            if not triangle_free(edges):
                continue
            assert at_most_one_uncut_edge(edges), edges
            count += 1
        assert count > 0
        print(degrees, count)


def check_cut():
    """A three-step auxiliary path between two root edges forces a K4."""
    count = 0
    for inside in product(range(4), repeat=4):
        for outside in product(range(4, 8), repeat=4):
            if outside[0] != outside[3] or outside[0] in outside[1:3]:
                continue
            cut_edges = tuple(zip(inside, outside))
            if len(set(cut_edges)) != 4:
                continue

            required_edges = set(cut_edges)
            for (x, y), (u, v) in zip(cut_edges, cut_edges[1:]):
                if x == u:
                    required_edges.add(tuple(sorted((y, v))))
                elif y == v:
                    required_edges.add(tuple(sorted((x, u))))
                else:
                    break
            else:
                assert any(
                    all(edge in required_edges for edge in combinations(vertices, 2))
                    for vertices in combinations(range(8), 4)
                ), cut_edges
                count += 1
    assert count > 0
    print("Four-edge cut patterns forcing a K4:", count)


if __name__ == "__main__":
    check_links()
    check_cut()
