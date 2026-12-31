"""Exact arithmetic checks and finite enumerations for the site-perimeter limit paper."""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import product
import math

from ouropen_emit import Emitter

DIR = ((1, 0), (0, 1), (-1, 0), (0, -1))
Z = (0, 0)
z, J, B, K, H = (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def nbr(p):
    return {add(p, q) for q in DIR}


def flood(s, start):
    seen, stack = {start}, [start]
    while stack:
        for q in (nbr(stack.pop()) & s) - seen:
            stack.append(q)
            seen.add(q)
    return seen


def measure_polyomino(p):
    if not p or flood(p, next(iter(p))) != p:
        return None
    xs, ys = zip(*p)
    minx, maxx = min(xs) - 1, max(xs) + 1
    miny, maxy = min(ys) - 1, max(ys) + 1
    outside = set(product(range(minx, maxx + 1), range(miny, maxy + 1))) - p
    if flood(outside, (minx, miny)) != outside:
        return None
    c = Counter(q for u in p for q in nbr(u) - p)
    sides, sites = sum(c.values()), len(c)
    D = 8 * sites - 3 * sides
    return sides, sites, D, c


def enumerate_small_polyominoes(max_n=10):
    best_by_p = {}
    min_D = 10**9
    total_fixed = 0
    total_adm = 0
    all_bound_ok = True

    def rec(poly, untried):
        nonlocal min_D, total_fixed, total_adm, all_bound_ok
        total_fixed += 1
        res = measure_polyomino(poly)
        if res is not None:
            total_adm += 1
            p_val, b_val, D, _ = res
            if D < min_D:
                min_D = D
            if p_val not in best_by_p or b_val < best_by_p[p_val]:
                best_by_p[p_val] = b_val
            if Q(p_val) > Q(1, 39) * D * D + 200 * D:
                all_bound_ok = False
        if len(poly) == max_n:
            return
        new_untried = list(untried)
        while new_untried:
            cell = new_untried.pop()
            x, y = cell
            added = []
            for nx, ny in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
                if (
                    (ny > 0 or (ny == 0 and nx >= 0))
                    and (nx, ny) not in poly
                    and (nx, ny) not in untried
                ):
                    if not any(
                        (nx + dx, ny + dy) in poly for dx, dy in DIR
                    ):
                        added.append((nx, ny))
            poly.add(cell)
            rec(poly, new_untried + added)
            poly.remove(cell)

    rec({(0, 0)}, [(1, 0), (0, 1)])
    return total_fixed, total_adm, min_D, best_by_p, all_bound_ok


def flat(a, b, u):
    return (a, b, add(a, u), add(b, u))


def templates():
    family = []
    link = {(x, -1) for x in (-2, -1, 1, 2)}
    holes = {Z, (0, 1), (0, -1), (0, -2), (0, -3), z, (-1, 0), (1, -2), (-1, -2)}
    left = (-1, 1)

    def put(kind, P, E, requests, cap=0):
        P = link | P
        E = holes | E
        assert not (P & E)
        family.append((kind, P, E, requests, cap))

    put("one", {left}, {J}, [(z, Z, J), ((0, 1), Z, J)])
    put("single", set(), {J, left, B}, [flat(z, B, (0, -1)), (z, B, J)])
    put("exception", {K}, {J, left, B, (3, 0)}, [(z, J, B), (z, J, Z)])
    for l in (0, 1, 2):
        req = [(z, Z, J)]
        P = {B, (-2, 0)}
        E = {left, J}
        if l:
            req.append((z, J, Z))
            E |= {(0, 2), (1, 2), (1, 3), H}
        if l == 1:
            step = req + [(J, (0, 1), z)]
            assert 2 * len(step) >= 2 + 3 * l
            put("step", P | {K}, E, step, l)
        if l:
            E.add(K)
            req.append((K, J, H))
        if l == 2:
            E |= {(2, 3), (3, 2)}
            req.append((K, H, J))
        assert 2 * len(req) >= 2 + 3 * l
        put("cap" + str(l), P, E, req, l)
    return family


def transforms(p):
    x, y = p
    return [
        (sx * i, sy * j)
        for i, j in ((x, y), (y, x))
        for sx, sy in product((-1, 1), repeat=2)
    ]


def canonical(req):
    if len(req) == 3:
        return req
    a, b, c, d = req
    return min((a, b, c, d), (b, a, d, c))


def audit_local_pairs():
    rules = templates()

    def possible(kind, P, E):
        if kind == "single" and K in P and (3, 0) in E:
            return False
        return True

    def free_of_opposite(kind, P, E, q):
        if kind == "single" and q == B:
            return True  # Assumed, not tested: the case hypothesis is that B is no opposite.
        for e in DIR[:2]:
            a, b = add(q, e), sub(q, e)
            if not ({a, b} & E) and not (P & (nbr(q) - {a, b})):
                return False
        return True

    for kind, P, E, R, _l in rules:
        for r in R:
            if len(r) == 3:
                site, a, b = r
                if not ({a, b, site} <= E):
                    return 0, False
                if not (sub(add(site, site), a) in P or sub(add(site, site), b) in P):
                    return 0, False
                if not free_of_opposite(kind, P, E, a):
                    return 0, False
            else:
                if not (set(r[:2]) <= E and set(r[2:]) <= P):
                    return 0, False
                if not all(free_of_opposite(kind, P, E, q) for q in r[:2]):
                    return 0, False

    count = 0
    for kind, P, E, R, l in rules:
        for name, A, D, T, k in rules:
            for i in range(8):
                def rot(v):
                    return transforms(v)[i]

                for a in R:
                    for b in T:
                        if len(a) != len(b):
                            continue
                        for dst in (a[:1] if len(a) == 3 else a[:2]):
                            origin = sub(dst, rot(b[0]))

                            def tr(v):
                                return add(origin, rot(v))

                            if canonical(a) != canonical(tuple(map(tr, b))):
                                continue
                            count += 1
                            U = P | set(map(tr, A))
                            V = E | set(map(tr, D))
                            if U & V or origin == Z:
                                continue
                            if not possible(kind, U, V):
                                continue
                            if name == "single" and tr(K) in U and tr((3, 0)) in V:
                                continue
                            component = flood(U, next(iter(U)))
                            if component != U:
                                parts = set(U)
                                isolated = False
                                while parts:
                                    c = flood(parts, next(iter(parts)))
                                    parts -= c
                                    if all(nbr(v) <= V | c for v in c):
                                        isolated = True
                                        break
                                if isolated:
                                    continue
                            if kind.startswith(("cap", "step")) and name.startswith(("cap", "step")):
                                def inside(q, org, xdir, ydir):
                                    aa, bb = sub(q, org)
                                    xx = aa * xdir[0] + bb * xdir[1]
                                    yy = aa * ydir[0] + bb * ydir[1]
                                    return abs(xx) < yy < 2

                                pts = [(Q(1, 2), 2), (Q(3, 2), 2)]
                                if (
                                    sum(not inside(q, origin, rot(z), rot((0, 1))) for q in pts) < l
                                    or sum(not inside(tr(q), Z, z, (0, 1)) for q in pts) < k
                                ):
                                    continue
                            return count, False
    return count, True


def audit_outline_witness(P):
    p_val, b_val, D, _ = measure_polyomino(P)
    xs, ys = zip(*P)
    x0, x1 = min(xs) - 4, max(xs) + 4
    y0, y1 = min(ys) - 4, max(ys) + 4
    outside = set(product(range(x0, x1 + 1), range(y0, y1 + 1))) - P
    dist = {(x0, y0): 0}
    queue = deque(dist)
    while queue:
        u = queue.popleft()
        for v in nbr(u) & outside:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    zeros = {u for u in outside if not (P & nbr(u))}
    linkgraph = {}
    for u in outside:
        v = nbr(u) & zeros
        if len(v) == 2 and len(nbr(u) & P) == 2:
            a, b = v
            if add(a, b) == add(u, u):
                linkgraph.setdefault(a, set()).add(b)
                linkgraph.setdefault(b, set()).add(a)
    chains = 0
    caps = []
    todo = set(linkgraph)
    while todo:
        a = todo.pop()
        comp = {a}
        stack = [a]
        while stack:
            u = stack.pop()
            for v in linkgraph[u] - comp:
                comp.add(v)
                todo.remove(v)
                stack.append(v)
        chains += 1
        u = min(comp, key=lambda v: (dist[v], v))
        if len(linkgraph[u]) != 1:
            continue
        a, b = sub(u, next(iter(linkgraph[u])))
        dx, dy = a // 2, b // 2
        side = (-dy, dx)
        if (
            all(add(u, (dx + i * side[0], dy + i * side[1])) not in P for i in (-1, 1))
            and all(add(u, (i * side[0], i * side[1])) in P for i in (-2, 2))
        ):
            caps.append((u, (dx, dy)))

    def stencil(test):
        for i, j, d in product(range(-2, 2), range(-2, 2), range(4)):
            dx, dy = DIR[d]
            if test(6 * i + 3 + 2 * dx, 6 * j + 3 + 2 * dy):
                yield i, j, d

    diamond = list(stencil(lambda a, b: abs(a) + abs(b) < 12))
    filled = {(x + i, y + j, d) for x, y in P for i, j, d in diamond}
    for (x, y), (u, v) in caps:
        for i, j, d in stencil(lambda a, b: abs(a * v - b * u) < a * u + b * v < 12):
            filled.add((x + i, y + j, d))
    start = (x0, y0, 0)
    seen = {start}
    stack = [start]
    L2 = f = 0
    exposed = set()
    while stack:
        x, y, d = stack.pop()
        dx, dy = DIR[d]
        for i, j, g in ((x + dx, y + dy, (d + 2) % 4), (x, y, (d + 1) % 4), (x, y, (d - 1) % 4)):
            if not (x0 <= i < x1 and y0 <= j < y1):
                continue
            if (i, j, g) in filled:
                axial = (i, j) != (x, y)
                L2 += 1 + axial
                f += axial
                if axial:
                    exposed.add((x, y, d))
            elif (i, j, g) not in seen:
                seen.add((i, j, g))
                stack.append((i, j, g))
    budget_ok = 2 * chains <= D - 4 and 2 * L2 + 4 * chains - f <= 2 * (D - 4)
    return p_val, b_val, D, chains, f, exposed, budget_ok


def check_54_cell_witness():
    P = set(product(range(-4, 6), range(-4, 1)))
    P.update(product(range(2, 6), range(1, 5)))
    P.add((1, 4))
    for u in (Z, (0, -2), (1, 2), (3, 2)):
        P -= {u} | nbr(u)
    p_val, b_val, D, chains, f, exposed, budget_ok = audit_outline_witness(P)
    T = (0, 1)

    def requests(kind, tr):
        [(A, E, R)] = [(A, E, R) for name, A, E, R, _l in templates() if name == kind]
        if not (set(map(tr, A)) <= P and not (set(map(tr, E)) & P)):
            return None
        return {canonical(tuple(map(tr, r))) for r in R}

    north = requests("step", lambda u: u)
    west = requests("single", lambda u: (1 - u[1], 2 - u[0]))
    details_ok = (
        budget_ok
        and (chains, f) == (2, 3)
        and exposed == {(x, 2, 3) for x in (-2, -1, 0)}
        and K in P
        and (2, 3) in P
        and not (nbr(T) & P)
        and (nbr(J) & P) == {K}
        and north is not None
        and west is not None
        and (J, T, z) in north
        and (J, z, T) in west
        and north.isdisjoint(west)
        and canonical(flat(z, J, (1, 0))) in west
    )
    return len(P), p_val, b_val, D, details_ok


def check_gadget_families():
    ok = True
    for m in (1, 2, 5, 11, 20):
        box = set(product(range(4 * m + 7), range(-6 * m - 6, 1)))
        p0, b0, d0, _ = measure_polyomino(box)
        P = box.copy()
        total = 0
        for i in range(m):
            g = 4 * i + 5
            j = m + i
            total += j
            P -= {(g, -u) for u in range(2 * j + 2)}
            P -= {(g + s, -2 * u) for s in (-1, 1) for u in range(j + 1)}
        p, b, d, _ = measure_polyomino(P)
        if (p, b, d) != (p0 + 8 * total + 4 * m, b0 + 3 * total, d0 - 12 * m):
            ok = False
        base = set(product(range(-12, 4 * m + 10), range(-6 * m - 15, 12)))
        base -= {(x, 0) for x in range(-12, -3)}
        for x in range(-4, 4 * m + 1, 2):
            base -= {(x, 0)} | nbr((x, 0))
        p0, b0, d0, _ = measure_polyomino(base)
        for i in range(m):
            x = 4 * i
            j = m + i
            for k in range(j):
                v = (x, -3 - 2 * k)
                base -= {v} | nbr(v)
        p, b, d, _ = measure_polyomino(base)
        if not (p - p0 == 8 * total + 2 * m and d - d0 == 2 * m):
            ok = False
    return ok


def check_holes_counterexample(M):
    pts = {(x, y) for x in range(M) for y in range(M)}
    for x in range(1, M - 1, 2):
        for y in range(1, M - 1, 2):
            pts.discard((x, y))
    connected_occ = bool(pts) and flood(pts, next(iter(pts))) == pts
    outside = set(product(range(-1, M + 1), range(-1, M + 1))) - pts
    has_holes = flood(outside, (-1, -1)) != outside
    b_set = set()
    p_val = 0
    for x, y in pts:
        for nb in nbr((x, y)):
            if nb not in pts:
                p_val += 1
                b_set.add(nb)
    b_val = len(b_set)
    D = 8 * b_val - 3 * p_val
    return p_val, b_val, D, connected_occ, has_holes


def check_diamond_holes_family():
    for R in (8, 12):
        P = {(x, y) for x in range(-R, R + 1) for y in range(-R, R + 1) if abs(x) + abs(y) <= R}
        p0, b0, _, _ = measure_polyomino(P)
        if (p0, b0) != (8 * R + 4, 4 * R + 4):
            return False
        holes = [
            (x, y)
            for (x, y) in P
            if abs(x) + abs(y) <= R - 2 and (x - y) % 3 == 0
        ]
        Q_set = P - set(holes)
        if flood(Q_set, (R, 0)) != Q_set:
            return False
        b_set = set()
        p_val = 0
        for u in Q_set:
            for nb in nbr(u):
                if nb not in Q_set:
                    p_val += 1
                    b_set.add(nb)
        if p_val != p0 + 4 * len(holes) or len(b_set) != b0 + len(holes):
            return False

    # Verify the full target-p construction (largest mod-3 class, floor((p-p0)/4) deletions, +2 outward tip)
    for target_p in (200, 202, 500, 502):
        R = math.ceil(math.sqrt(3 * target_p / 8)) + 2
        P = {(x, y) for x in range(-R, R + 1) for y in range(-R, R + 1) if abs(x) + abs(y) <= R}
        p0, b0, _, _ = measure_polyomino(P)
        if (p0, b0) != (8 * R + 4, 4 * R + 4) or target_p < p0:
            return False
        classes = [
            sorted(
                (x, y)
                for (x, y) in P
                if abs(x) + abs(y) <= R - 2 and (x - y) % 3 == rem
            )
            for rem in (0, 1, 2)
        ]
        largest = max(classes, key=len)
        if 3 * len(largest) < 2 * (R - 2) * (R - 2):
            return False
        dels = (target_p - p0) // 4
        if dels > len(largest):
            return False
        Q_set = P - set(largest[:dels])
        need_tip = (target_p - p0) % 4 == 2
        if need_tip:
            Q_set.add((R + 1, 0))
        if flood(Q_set, (R, 0)) != Q_set:
            return False
        b_set = set()
        p_val = 0
        for u in Q_set:
            for nb in nbr(u):
                if nb not in Q_set:
                    p_val += 1
                    b_set.add(nb)
        expected_b = b0 + dels + (2 if need_tip else 0)
        if p_val != target_p or len(b_set) != expected_b:
            return False
    return True


def main():
    e = Emitter()

    # 1. Exhaustive small-n enumeration (up to n=10 cells, complete for p <= 12)
    total_fixed, total_adm, min_D, best_by_p, all_bound_ok = enumerate_small_polyominoes(10)
    e.check("small_polyomino_bound", all_bound_ok and min_D == 20)
    e.emit("fixed_polyominoes_10", total_fixed, note="Total fixed polyominoes with at most 10 cells")
    e.emit("admissible_polyominoes_10", total_adm, note="Hole-free admissible fixed polyominoes with at most 10 cells")
    e.emit("min_D_10", min_D, note="Minimum D = 8b - 3p over admissible polyominoes with at most 10 cells")
    for p_val in (4, 6, 8, 10, 12):
        e.emit(f"B_{p_val}", best_by_p[p_val], note=f"Exact minimum site perimeter B({p_val})")

    # 2. Local budget collision check and 54-cell witness
    pair_count, pairs_ok = audit_local_pairs()
    e.check("local_pair_collisions", pairs_ok)
    e.emit("local_request_pairs", pair_count, note="Coincident local request pairs verified across symmetries")

    w_n, w_p, w_b, w_D, w_ok = check_54_cell_witness()
    e.check("witness_54_cell", w_ok and (w_n, w_p, w_b, w_D) == (54, 62, 45, 174))
    e.emit("witness_cells", w_n, note="Cell count of perpendicular-departure witness")
    e.emit("witness_p", w_p, note="Edge perimeter of 54-cell witness")
    e.emit("witness_b", w_b, note="Site perimeter of 54-cell witness")
    e.emit("witness_D", w_D, note="Value of D = 8b - 3p for 54-cell witness")

    # 3. Direct and interior gadget families
    e.check("gadget_families", check_gadget_families())

    # 4. Exact rational continuum packings: 1/39 (clipped diamond) and 2/77 (heptagon)
    for n in (1, 2, 8, 32, 128):
        area = sum(min(7 * n, 9 * n - i) + 9 * n - i for i in range(1, 8 * n + 1)) * 2
        e.check(f"clipped_diamond_sum_{n}", area == 156 * n * n - 14 * n)
    e.check("clipped_diamond_limit", Q(156, 78 * 78) == Q(1, 39))

    # Unclipped-bottom heptagon: |x|+|y|<=1, |x|<=8/9, y<=7/9, L=4, W=10/9, C=77/9
    a_ub, t_ub, b_ub = Q(2, 9), Q(7, 9), Q(1, 9)
    C_ub = 2 * Q(4) + (t_ub - a_ub)  # paid width W = 2*(t_ub - a_ub) = 10/9, so W/2 = 5/9
    e.check("heptagon_cost", C_ub == Q(77, 9))
    for k in (1, 5, 28, 100):
        A_f1 = sum(2 * (a_ub / k) * ((1 - a_ub) + (1 - Q(j, k) * a_ub)) for j in range(1, k + 1))
        dx = (t_ub - a_ub) / k
        A_p = sum(2 * dx * 2 * (1 - (a_ub + j * dx)) for j in range(1, k + 1))
        A_f2 = 4 * b_ub * (1 - b_ub - t_ub)
        A_tot = A_f1 + A_p + A_f2
        e.check(f"heptagon_area_{k}", A_tot == Q(154, 81) - Q(2, 3 * k))
        e.check(f"heptagon_ratio_{k}", A_tot / (C_ub * C_ub) == Q(2, 77) - Q(54, 5929 * k))
    k_thresh = next(k for k in range(1, 100) if Q(2, 77) - Q(54, 5929 * k) > Q(1, 39))
    val_k28 = Q(2, 77) - Q(54, 5929 * k_thresh)
    val_k100 = Q(2, 77) - Q(54, 5929 * 100)
    s402_floor_int = (val_k100.numerator * 10**6) // val_k100.denominator
    s402_floor_str = f"{s402_floor_int / 10**6:.6f}"
    e.check("heptagon_beats_1_39_at_k28", val_k28 > Q(1, 39) and (Q(2, 77) - Q(54, 5929 * (k_thresh - 1))) < Q(1, 39))
    e.check("heptagon_below_upper", Q(2, 77) < Q(15, 512))
    e.check("heptagon_k100_floor", Q(s402_floor_int, 10**6) < val_k100 and val_k100 == Q(7673, 296450))
    e.emit("heptagon_k_threshold", k_thresh, note="Least k for which the equal-k (4k+2)-rectangle heptagon family beats 1/39")
    e.emit("heptagon_m_threshold", 4 * k_thresh + 2, note="Rectangle count 4k+2 at the equal-k threshold k=28 beating 1/39")
    e.emit("S_402_frac", f"{val_k100.numerator}/{val_k100.denominator}", note="Exact reduced rational lower bound on S_402 from k=100 equal-k heptagon packing")
    e.emit("S_402_dec", s402_floor_str, note="Six-decimal floor lower bound on S_402 from k=100 equal-k heptagon packing")

    # 5. Decimal approximations of the limiting constant endpoints
    e.emit("lim_low_dec", f"{math.sqrt(8 / 15):.4f}", note="Four-decimal approximation of sqrt(8/15)")
    e.emit("lim_hept_dec", f"{math.sqrt(154) / 16:.4f}", note="Four-decimal approximation of sqrt(154)/16 = 1/(8*sqrt(2/77))")
    e.emit("lim_high_dec", f"{math.sqrt(39) / 8:.4f}", note="Four-decimal approximation of sqrt(39)/8")
    e.emit("lim_conj_dec", f"{3 / (2 * math.sqrt(2)):.4f}", note="Four-decimal approximation of refuted 3/(2*sqrt(2))")

    # 6. Hypothesis sharpness: 4-connected 25x25 square with 144 odd-odd holes, and diamond-mod-3 family
    hp, hb, hD, h_conn, h_holes = check_holes_counterexample(25)
    e.check("holes_25x25", h_conn and h_holes and (hp, hb, hD) == (676, 244, -76) and hD < 0)
    e.check("diamond_holes_family", check_diamond_holes_family())
    e.emit("holes_p", hp, note="Edge perimeter of 4-connected 25x25 odd-odd-hole polyomino")
    e.emit("holes_b", hb, note="Site perimeter of 4-connected 25x25 odd-odd-hole polyomino")
    e.emit("holes_D", hD, note="Negative D = 8b - 3p for 4-connected 25x25 odd-odd-hole polyomino")

    e.save()


if __name__ == "__main__":
    main()
