#!/usr/bin/env python3
"""
Independent zero-dependency Python verification script for `vizing-bound`:
  1. Exact Fraction verification of all 11 vertex types in E[Phi(I)] <= |D|.
  2. Stress test of the 8-case 4D optimization across 200,000 points.
  3. Exact brute-force Cartesian product audit on small graphs (K1, K2, P4, P5, C5, sun6).
  4. Exact verification of the 10-vertex k=3 packing-hierarchy obstruction G10.
"""

from fractions import Fraction
import itertools
import math
import random


def audit_1_eleven_vertex_types():
    print("=== AUDIT 1: Exact Fraction verification of all 11 vertex types ===")
    c_types = {
        "1. P2":            Fraction(1),
        "2. N[P2]\\P2":     Fraction(3, 4) + Fraction(1, 4),
        "3. P1_iso":        Fraction(1),
        "4. P1_pair":       Fraction(1, 2) * Fraction(5, 4)
                            + Fraction(1, 2) * (Fraction(1, 2) + Fraction(1, 4)),
        "5a. (0,0)":        Fraction(1),
        "5b. (1,0)":        Fraction(3, 8) + Fraction(1, 4),
        "5c. (2,0)":        2 * Fraction(3, 8) + Fraction(1, 4),
        "5d. (0,1)":        Fraction(1, 2) * (Fraction(1, 2) + Fraction(1, 4))
                            + Fraction(1, 2) * Fraction(1),
        "5e. (1,1)":        Fraction(3, 8) + Fraction(1, 2) * Fraction(1, 2) + Fraction(1, 4),
        "5f. (0,2) same":   Fraction(1, 2) + Fraction(1, 4),
        "5g. (0,2) diff":   Fraction(1, 4) * (2 * Fraction(1, 2) + Fraction(1, 4))
                            + Fraction(1, 2) * (Fraction(1, 2) + Fraction(1, 4))
                            + Fraction(1, 4) * Fraction(1),
    }
    for name, val in c_types.items():
        print(f"  {name:18s}: E[c_x(I)] = {str(val):6s}  (8*E = {str(8 * val):5s} <= 8: {val <= 1})")
        assert val <= 1, f"Vertex type {name} exceeded 1: {val}"
    print("  [PASS] All 11 vertex types satisfy E[c_x(I)] <= 1 exactly!\n")


def audit_2_four_dim_optimization():
    print("=== AUDIT 2: 200,000-point stress test of the 8-case 4D optimization ===")
    random.seed(20261223)
    t = (9.0 - math.sqrt(21.0)) / 10.0
    c = (39.0 - math.sqrt(21.0)) / 50.0
    assert abs(5 * t * t - 9 * t + 3) < 1e-15
    assert abs((2 * t - t * t) - c) < 1e-15
    assert abs((0.75 - 0.25 * t + 0.25 * t * t) - c) < 1e-15
    assert c > 2.0 / 3.0

    def F(x1, x2, y1, y2):
        return 0.75 - 0.5 * x2 + y2 * (0.5 - 0.25 * x1) - y1 * max(0.0, 0.25 - 0.5 * x2)

    def H(x1, y2):
        return x1 + y2 * (1.0 - x1)

    case_counts = {k: 0 for k in range(1, 9)}
    min_val = 10.0
    eps = 1e-12
    for trial in range(200_000):
        if trial < 20_000:
            mode = trial % 5
            if mode == 0:
                x1, x2 = sorted(random.choice([0.0, t, 0.5, 1.0, random.random()]) for _ in range(2))
                y1, y2 = sorted(random.choice([0.0, t, 0.5, 1.0, random.random()]) for _ in range(2))
            else:
                x1, x2 = sorted(min(1.0, max(0.0, t + random.uniform(-0.02, 0.02))) for _ in range(2))
                y1, y2 = sorted(min(1.0, max(0.0, t + random.uniform(-0.02, 0.02))) for _ in range(2))
        else:
            x1, x2 = sorted((random.random(), random.random()))
            y1, y2 = sorted((random.random(), random.random()))

        F1, F2 = F(x1, x2, y1, y2), F(y1, y2, x1, x2)
        H1, H2 = H(x1, y2), H(y1, x2)
        val = max(F1, F2, H1, H2)
        if val < min_val:
            min_val = val

        if x1 >= t and y2 >= t:
            case_counts[1] += 1
            assert H1 >= c - eps
        elif y1 >= t and x2 >= t:
            case_counts[2] += 1
            assert H2 >= c - eps
        elif x1 >= t and y2 < t:
            case_counts[3] += 1
            assert F2 >= c - eps
        elif y1 >= t and x2 < t:
            case_counts[4] += 1
            assert F1 >= c - eps
        else:
            assert x1 < t and y1 < t
            if x2 <= y2:
                a1, a2, b1, b2, Fa, Fb, Ha, Hb = x1, x2, y1, y2, F1, F2, H1, H2
            else:
                a1, a2, b1, b2, Fa, Fb, Ha, Hb = y1, y2, x1, x2, F2, F1, H2, H1
            if a2 <= t and b2 <= t:
                case_counts[5] += 1
                assert Fa >= c - eps
            elif a2 <= t < b2:
                case_counts[6] += 1
                assert Fa >= c - eps
            elif t < a2 <= 0.5:
                case_counts[7] += 1
                assert Fa >= c - eps
            else:
                assert a2 > 0.5 and b2 > 0.5
                case_counts[8] += 1
                if Ha < c and Hb < c:
                    assert a1 * b2 <= t * t + eps and b1 * a2 <= t * t + eps
                    assert 0.5 * (Fa + Fb) >= c - eps
                else:
                    assert max(Ha, Hb) >= c - eps

    print(f"  Min max(H1, H2, F1, F2) observed: {min_val:.10f} (exact c = {c:.10f})")
    print(f"  Case distribution: {case_counts}")
    print("  [PASS] All 200,000 points certified by Cases 1-8!\n")


def exact_dom_bitmask(n, nbr_masks, target_mask=None):
    """Exact minimum dominating set size & witness via BFS over subset sizes."""
    if target_mask is None:
        target_mask = (1 << n) - 1
    if target_mask == 0:
        return 0, ()
    for k in range(1, n + 1):
        for comb in itertools.combinations(range(n), k):
            cov = 0
            for v in comb:
                cov |= nbr_masks[v]
            if (cov & target_mask) == target_mask:
                return k, comb
    raise RuntimeError("No dominating set found")


def exact_k_pack(n, adj_sets, k):
    """Exact maximum k-packing function via branch-and-bound."""
    best = [0]
    best_f = [[0] * n]
    f = [0] * n
    rem_cap = [k] * n

    def dfs(i, cur_sum):
        if i == n:
            if cur_sum > best[0]:
                best[0] = cur_sum
                best_f[0] = f[:]
            return
        # Upper bound: each remaining vertex can take at most min(rem_cap[u] for u in N[j])
        ub = cur_sum
        for j in range(i, n):
            ub += min(rem_cap[u] for u in adj_sets[j])
        if ub <= best[0]:
            return
        max_v = min(rem_cap[u] for u in adj_sets[i])
        for val in range(max_v, -1, -1):
            f[i] = val
            for u in adj_sets[i]:
                rem_cap[u] -= val
            dfs(i + 1, cur_sum + val)
            for u in adj_sets[i]:
                rem_cap[u] += val
        f[i] = 0

    dfs(0, 0)
    return best[0], best_f[0]


def make_graph_nbrs(kind):
    if kind == "K1":
        n, edges = 1, []
    elif kind == "K2":
        n, edges = 2, [(0, 1)]
    elif kind == "P4":
        n, edges = 4, [(0, 1), (1, 2), (2, 3)]
    elif kind == "P5":
        n, edges = 5, [(0, 1), (1, 2), (2, 3), (3, 4)]
    elif kind == "C5":
        n, edges = 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    elif kind == "sun6":
        n = 6
        edges = [(3, 4), (4, 5), (3, 5), (3, 0), (3, 1), (4, 1), (4, 2), (5, 0), (5, 2)]
    else:
        raise ValueError(kind)
    adj = [{v} for v in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    masks = [sum(1 << u for u in adj[v]) for v in range(n)]
    return n, adj, masks


def audit_3_cartesian_products():
    print("=== AUDIT 3: Exact end-to-end verification on Cartesian products G □ H ===")
    c_const = (39.0 - math.sqrt(21.0)) / 50.0
    small_G = ["K1", "K2", "P4", "P5", "C5", "sun6"]
    small_H = ["K1", "K2", "P4", "P5", "C5"]
    checked = 0
    for nameG in small_G:
        nG, adjG, maskG = make_graph_nbrs(nameG)
        gG, _ = exact_dom_bitmask(nG, maskG)
        r1G, _ = exact_k_pack(nG, adjG, 1)
        r2G, _ = exact_k_pack(nG, adjG, 2)
        for nameH in small_H:
            nH, adjH, maskH = make_graph_nbrs(nameH)
            if nG * nH > 20:
                continue
            gH, _ = exact_dom_bitmask(nH, maskH)
            r1H, _ = exact_k_pack(nH, adjH, 1)
            r2H, fH = exact_k_pack(nH, adjH, 2)

            # Build Cartesian product G □ H
            nP = nG * nH
            maskP = []
            for g in range(nG):
                for h in range(nH):
                    m = 0
                    for g2 in adjG[g]:
                        m |= 1 << (g2 * nH + h)
                    for h2 in adjH[h]:
                        m |= 1 << (g * nH + h2)
                    maskP.append(m)
            gGH, D_comb = exact_dom_bitmask(nP, maskP)
            d_h = [0] * nH
            for idx in D_comb:
                d_h[idx % nH] += 1
            assert sum(d_h) == gGH

            # Decompose fH
            P2 = [v for v in range(nH) if fH[v] == 2]
            P1 = [v for v in range(nH) if fH[v] == 1]
            P1_iso, edges, vis = [], [], set()
            for v in P1:
                if v in vis:
                    continue
                nbrs = [u for u in P1 if u != v and u in adjH[v]]
                assert len(nbrs) <= 1
                if not nbrs:
                    P1_iso.append(v)
                    vis.add(v)
                else:
                    edges.append((v, nbrs[0]))
                    vis.add(v)
                    vis.add(nbrs[0])

            # Exact average over all 2^re realizations
            phi8_sum = 0
            num_out = 1 << len(edges)
            for mask in range(num_out):
                R = [edges[j][(mask >> j) & 1] for j in range(len(edges))]
                I_set = set(P2) | set(P1_iso) | set(R)
                B_set = {v for v in range(nH) if v not in I_set and any(h in adjH[v] for h in I_set)}
                W_set = {v for v in range(nH) if v not in I_set and v not in B_set}
                b_I = sum(d_h[v] for v in B_set)
                w_I = sum(d_h[v] for v in W_set)

                def bh(h):
                    return sum(d_h[u] for u in adjH[h] if u != h)

                phi8 = (
                    sum(8 * d_h[h] + 6 * bh(h) for h in P2)
                    + sum(8 * d_h[h] + 3 * bh(h) for h in P1_iso)
                    + sum(10 * d_h[h] + 4 * bh(h) for h in R)
                    + 8 * w_I + 2 * b_I
                )
                phi8_sum += phi8
                W_mask = sum(1 << v for v in W_set)
                s_I, _ = exact_dom_bitmask(nH, maskH, W_mask)
                assert len(I_set) + s_I >= gH
                assert 4 * w_I + b_I >= s_I * (3 * gG - r2G)
                rhs8 = (
                    2 * (3 * gG - r2G) * gH
                    + (2 * gG - r1G) * r2H
                    - 2 * max(0, gG - r2G) * r1H
                )
                assert phi8 >= rhs8

            assert phi8_sum <= 8 * num_out * gGH
            thmA = (
                Fraction(3 * gG - r2G, 4) * gH
                + Fraction(2 * gG - r1G, 8) * r2H
                - Fraction(max(0, gG - r2G), 4) * r1H
            )
            hl = Fraction(r1G * gH) + Fraction(r2H * (gG - r1G), 2)
            assert gGH >= thmA
            assert gGH >= hl
            assert gGH >= c_const * gG * gH - 1e-12
            checked += 1

    print(f"  [PASS] All {checked} exact Cartesian products passed every inequality, Theorem A, Hou-Lu, and Main Theorem!\n")


def audit_4_obstruction_G10():
    print("=== AUDIT 4: Exact verification of 10-vertex k=3 obstruction G10 ===")
    n = 10
    adj = [{i} for i in range(n)]
    for i in range(5):
        for j in range(5):
            adj[i].add(j)
    cross_edges = [
        (5, 2), (5, 3), (5, 4),
        (6, 0), (6, 4),
        (7, 0), (7, 2),
        (8, 1), (8, 2), (8, 4),
        (9, 1), (9, 3),
    ]
    for u, v in cross_edges:
        adj[u].add(v)
        adj[v].add(u)
    masks = [sum(1 << u for u in adj[v]) for v in range(n)]
    S = {5, 6, 7, 8, 9}
    S_mask = sum(1 << s for s in S)

    # 1. Max |N[v] cap S| <= 3
    deg_S = [len(adj[v] & S) for v in range(n)]
    assert max(deg_S) == 3, f"Expected max |N[v] cap S| = 3, got {deg_S}"

    # 2. Exact domination numbers
    gS, witS = exact_dom_bitmask(n, masks, S_mask)
    gV, witV = exact_dom_bitmask(n, masks)
    assert gS == 3 and gV == 3

    # 3. Exact packing numbers via primal-dual certificates AND branch-and-bound
    g_dom4 = [3, 2, 1, 2, 1, 0, 0, 0, 0, 0]
    p_pack4 = [0, 0, 0, 0, 0, 1, 2, 2, 1, 3]
    assert sum(g_dom4) == 9 and all(sum(g_dom4[u] for u in adj[v]) >= 4 for v in range(n))
    assert sum(p_pack4) == 9 and all(sum(p_pack4[u] for u in adj[v]) <= 4 for v in range(n))

    r1, _ = exact_k_pack(n, adj, 1)
    r2, _ = exact_k_pack(n, adj, 2)
    r3, _ = exact_k_pack(n, adj, 3)
    assert (r1, r2, r3) == (2, 4, 6), f"Got {(r1, r2, r3)}"

    # 4. Both refutations
    gamma_f = Fraction(9, 4)
    lhs = 4 * gS
    rhs_k3 = len(S) + r3 + r2 - 2 * r1
    rhs_frac = len(S) + 3 * gamma_f
    assert lhs == 12 and rhs_k3 == 11 and lhs > rhs_k3
    assert rhs_frac == Fraction(47, 4) and lhs > rhs_frac

    print(f"  |N[v] cap S| = {deg_S} (max = 3)")
    print(f"  |S| = {len(S)}, gamma_G(S) = {gS} (witness {witS}), gamma(G10) = {gV}")
    print(f"  rho = {r1}, rho^2 = {r2}, rho^3 = {r3}, gamma_f = {gamma_f}")
    print(f"  Refutation 1: 4*gamma_G(S) = {lhs} > {rhs_k3} = |S| + rho^3 + rho^2 - 2*rho")
    print(f"  Refutation 2: 4*gamma_G(S) = {lhs} > {rhs_frac} = |S| + 3*gamma_f")
    print("  [PASS] G10 obstruction verified 100%!\n")


if __name__ == "__main__":
    audit_1_eleven_vertex_types()
    audit_2_four_dim_optimization()
    audit_3_cartesian_products()
    audit_4_obstruction_G10()
    print("ALL INDEPENDENT PYTHON AUDITS PASSED 100%!")
