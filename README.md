# Breaking the Two-Thirds Barrier for Vizing's Conjecture via Randomized Two-Packing Decomposition

> **Rolu Labs Research** · Formal Mathematics Catalog: [rolulabs.xyz/research/formal-math](https://rolulabs.xyz/research/formal-math)

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000034.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000034)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25573774.svg)](https://doi.org/10.5281/zenodo.25573774)

Machine-checked Lean 4 formalization (`v4.36.0` / Mathlib `v4.36.0`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) establishing a new universal lower bound on Vizing's 1968 conjecture that strictly breaks the $\frac{2}{3}$ barrier of Aliabadi and Krop (`arXiv:2607.01109v3`).

## Main Results

1. **Main Theorem (`VizingBound/Optimization.lean` — `vizing_world_record`):**
   For **all** finite simple graphs $G$ and $H$ (including empty and disconnected graphs):
   $$\gamma(G \square H) \;\ge\; \frac{39 - \sqrt{21}}{50}\,\gamma(G)\gamma(H) \;\approx\; 0.6883484861\,\gamma(G)\gamma(H),$$
   strictly improving the $\frac{2}{3}$ universal bound by $+0.02168$ (closing $6.5\%$ of the remaining gap to $1$).

2. **Theorem A (`VizingBound/RandomizedPacking.lean` — `theorem_A_asymmetric_bound`):**
   For **all** finite simple graphs $G$ and $H$:
   $$\gamma(G \square H) \;\ge\; \frac{3\gamma(G) - \rho^{\{2\}}(G)}{4}\,\gamma(H) + \frac{2\gamma(G) - \rho(G)}{8}\,\rho^{\{2\}}(H) - \frac{\max\bigl(0,\, \gamma(G) - \rho^{\{2\}}(G)\bigr)}{4}\,\rho(H),$$
   proved via structural decomposition of a maximum $2$-packing function and pure finite averaging over $2^{r_e}$ outcomes (zero measure theory).

3. **100% Self-Contained Auxiliary Results (zero external axioms):**
   - `VizingBound/SubsetDom.lean`: Brešar's greedy subset-domination lemma ($2\gamma_G(S) \le |S| + \rho_G(S)$), König's theorem derived from Mathlib's Hall's Marriage Theorem, Steiner's Lemmas 2.1 and 2.3 ($3\gamma_G(S) \le |S| + \rho^{\{2\}}(G)$), and the 3-line hybrid lemma ($6\gamma_G(S) \le 2|S| + \rho^{\{2\}}(G) + 3\rho_G(S)$).
   - `VizingBound/HouLu.lean`: 15-line maximal-independent-set proof of Hou–Lu (2009) and Steiner Corollary 3.3: $\gamma(G \square H) \ge \rho(G)\gamma(H) + \frac{\rho^{\{2\}}(H)}{2}(\gamma(G) - \rho(G))$.
   - `VizingBound/Optimization.lean`: Complete 8-case elementary 4D optimization around $t = \frac{9 - \sqrt{21}}{10}$.

4. **Theorem B (`VizingBound/Obstruction10.lean`):**
   Explicit 10-vertex graph $G_{10}$ with a 5-vertex independent set $S$ satisfying $|N_{G_{10}}[v] \cap S| \le 3$ everywhere, $\gamma_{G_{10}}(S) = \gamma(G_{10}) = 3$, $\rho(G_{10}) = 2$, $\rho^{\{2\}}(G_{10}) = 4$, $\rho^{\{3\}}(G_{10}) = 6$, and exact fractional domination number $\gamma_f(G_{10}) = 9/4$ — refuting both $4\gamma_G(S) \le |S| + \rho^{\{3\}}(G) + \rho^{\{2\}}(G) - 2\rho(G)$ ($12 > 11$) and $4\gamma_G(S) \le |S| + 3\gamma_f(G)$ ($12 > 11.75$), and proving that any valid linear $k = 3$ packing-hierarchy inequality has leftover slope strictly weaker than Steiner's $k = 2$ slope at $t = \frac{9 - \sqrt{21}}{10}$.

## Repository Structure

| Path | Description |
|------|-------------|
| `VizingBound/Basic.lean` | Graph products, neighborhoods, domination/packing numbers, LP duality |
| `VizingBound/SubsetDom.lean` | Brešar's lemma, König's theorem, Steiner Lemmas 2.1 & 2.3, hybrid lemma |
| `VizingBound/HouLu.lean` | Self-contained Hou–Lu (2009) and Steiner Corollary 3.3 |
| `VizingBound/RandomizedPacking.lean` | Per-vertex & leftover bounds, finite 11-type averaging, Theorem A |
| `VizingBound/Optimization.lean` | 8-case 4D optimization and Main Theorem (`vizing_world_record`) |
| `VizingBound/Obstruction10.lean` | 10-vertex $k=3$ obstruction $G_{10}$ and Theorem B |
| `CheckAxioms.lean` | Axiom audit across all 32 headline theorems |
| `scripts/verify_all.py` | Independent zero-dependency Python verification suite |
| `paper/vizing_bound.tex` | Full AMS LaTeX manuscript |

## Independent Verification

```bash
python3 scripts/verify_all.py
lake build VizingBound && lake env lean CheckAxioms.lean
```
