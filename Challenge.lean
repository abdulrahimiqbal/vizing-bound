module

public import Mathlib

/-!
# Breaking the Two-Thirds Barrier for Vizing's Conjecture via Randomized Two-Packing Decomposition

Self-contained Challenge specification for the Lean 4 + Mathlib formalization of
Abdul Rahim Iqbal, *"Breaking the Two-Thirds Barrier for Vizing's Conjecture via
Randomized Two-Packing Decomposition"* (Zenodo, `doi:10.5281/zenodo.25573774`):

- **Main Theorem (`vizing_world_record`, `vizing_world_record_beats_two_thirds`,
  `cOpt_decimal_bracket`):** For all finite simple graphs `G` and `H` (including empty and
  disconnected graphs), `γ(G □ H) ≥ ((39 - √21) / 50) * γ(G) * γ(H)`, strictly exceeding
  `2 / 3` and bracketed in `(0.688348, 0.688349)`.
- **Theorem A (`theorem_A_asymmetric_bound`) & 4D Optimization (`four_dim_optimization`):**
  Asymmetric randomized two-packing decomposition bound proved via exact finite averaging,
  paired with the elementary 8-case bound `max(H₁, H₂, F₁, F₂) ≥ (39 - √21) / 50`.
- **Self-Contained Auxiliary Theorems:** Brešar's lemma (`bresar_subsetDom_lemma`),
  Steiner's Lemmas 2.1 & 2.3 (`steiner_lemma_2_1`, `steiner_lemma_2_3`), hybrid lemma
  (`subsetDom_miracle_lemma`), and Hou–Lu / Steiner Corollary 3.3 (`hou_lu_bound`,
  `steiner_cor_3_3`, `steiner_cor_3_3_real`).
- **Theorem B (`G10` obstruction):** Explicit 10-vertex graph `G10` with `S10 = {5, 6, 7, 8, 9}`
  satisfying `|N_{G10}[v] ∩ S10| ≤ 3`, `γ_{G10}(S10) = γ(G10) = 3`, `ρ(G10) = 2`,
  `ρ^{{2}}(G10) = 4`, `ρ^{{3}}(G10) = 6`, and exact fractional domination number `γ_f(G10) = 9/4`
  (`G10_fracDom_exact`), refuting both candidate `k = 3` bounds and proving the linear `k = 3`
  slope obstruction at `tOpt = (9 - √21) / 10`.
-/

@[expose] public section

namespace VizingBound

/-- Cartesian product `G □ H` of two simple graphs (alias of Mathlib's `SimpleGraph.boxProd`). -/
abbrev boxProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) :=
  SimpleGraph.boxProd G H

section Neighborhoods
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
section ClosedNbr
variable [DecidableEq V]

/-- Closed neighborhood `N_G[v] = {v} ∪ N_G(v)`. -/
def closedNbr (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ G.Adj v u)

end ClosedNbr
end Neighborhoods

section Domination
variable {V : Type*} (G : SimpleGraph V)

/-- `D` dominates `S` in `G` if every vertex of `S` equals or is adjacent to some vertex of `D`. -/
def Dominates (D S : Finset V) : Prop :=
  ∀ v ∈ S, ∃ d ∈ D, v = d ∨ G.Adj d v

/-- Subset domination number `γ_G(S)`: minimum cardinality of a set dominating `S` in `G`. -/
noncomputable def subsetDomNum (S : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ Dominates G D S}

/-- Domination number `γ(G) = γ_G(V(G))`. -/
noncomputable def domNum [Fintype V] : ℕ :=
  subsetDomNum G Finset.univ

end Domination

section Packing
variable {V : Type*} (G : SimpleGraph V)

/-- `P` is a `2`-packing in `G` if distinct vertices of `P` have disjoint closed neighborhoods. -/
def IsTwoPacking (P : Finset V) : Prop :=
  ∀ u ∈ P, ∀ w ∈ P, u ≠ w → ∀ v : V, ¬((v = u ∨ G.Adj u v) ∧ (v = w ∨ G.Adj w v))

/-- Subset `2`-packing number `ρ_G(S)`: maximum size of a `2`-packing of `G` contained in `S`. -/
noncomputable def subsetPackingNum (S : Finset V) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset V, P ⊆ S ∧ IsTwoPacking G P ∧ P.card = m}

end Packing

section KPackingAndKDom
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A `k`-packing function on `G`: nonnegative integer weights with closed-neighborhood sums `≤ k`. -/
def IsKPackingFn (k : ℕ) (f : V → ℕ) : Prop :=
  ∀ v : V, ∑ u ∈ closedNbr G v, f u ≤ k

/-- A `k`-dominating function on `G`: nonnegative integer weights with closed-neighborhood sums `≥ k`. -/
def IsKDomFn (k : ℕ) (g : V → ℕ) : Prop :=
  ∀ v : V, k ≤ ∑ u ∈ closedNbr G v, g u

/-- `k`-packing number `ρ^{{k}}(G)`: maximum total weight of a `k`-packing function. -/
noncomputable def kPackingNum (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ f : V → ℕ, IsKPackingFn G k f ∧ ∑ u : V, f u = m}

/-- `k`-domination number `γ^{{k}}(G)`: minimum total weight of a `k`-dominating function. -/
noncomputable def kDomNum (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ g : V → ℕ, IsKDomFn G k g ∧ ∑ u : V, g u = m}

/-- `2`-packing number `ρ(G) = ρ^{{1}}(G)`. -/
noncomputable abbrev packingNum : ℕ := kPackingNum G 1

/-- `2`-packing-function number `ρ^{{2}}(G)`. -/
noncomputable abbrev twoPackingNum : ℕ := kPackingNum G 2

/-- `3`-packing-function number `ρ^{{3}}(G)`. -/
noncomputable abbrev threePackingNum : ℕ := kPackingNum G 3

end KPackingAndKDom

/-- Critical parameter `t = (9 - √21) / 10 ≈ 0.4417424305`. -/
noncomputable def tOpt : ℝ := (9 - Real.sqrt 21) / 10

/-- Universal Vizing constant `c = (39 - √21) / 50 ≈ 0.6883484861`. -/
noncomputable def cOpt : ℝ := (39 - Real.sqrt 21) / 50

/-- Normalized Hou–Lu / Steiner Corollary 3.3 bound `H(x₁, y₂) = x₁ + y₂(1 - x₁)`. -/
def HBound (x₁ y₂ : ℝ) : ℝ := x₁ + y₂ * (1 - x₁)

/-- Normalized Theorem A bound `F(x₁, x₂, y₁, y₂)`. -/
noncomputable def FBound (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  3 / 4 - x₂ / 2 + y₂ * (1 / 2 - x₁ / 4) - y₁ * max 0 (1 / 4 - x₂ / 2)

/-- Adjacency predicate for the 10-vertex `k = 3` obstruction graph `G10`. -/
def g10Adj (u v : Fin 10) : Bool :=
  if u == v then false
  else if u.val < 5 && v.val < 5 then true
  else
    let a := min u.val v.val
    let b := max u.val v.val
    (b == 5 && (a == 2 || a == 3 || a == 4)) ||
    (b == 6 && (a == 0 || a == 4)) ||
    (b == 7 && (a == 0 || a == 2)) ||
    (b == 8 && (a == 1 || a == 2 || a == 4)) ||
    (b == 9 && (a == 1 || a == 3))

/-- The 10-vertex obstruction graph `G10` on `Fin 10`. -/
def G10 : SimpleGraph (Fin 10) where
  Adj u v := g10Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelG10Adj : DecidableRel G10.Adj :=
  fun u v => inferInstanceAs (Decidable (g10Adj u v = true))

/-- The 5-vertex independent target subset `S10 = {5, 6, 7, 8, 9}` of `G10`. -/
def S10 : Finset (Fin 10) := {5, 6, 7, 8, 9}

/-- Fractional dominating function on a finite simple graph `G`. -/
def IsFracDomFn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ w v) ∧ ∀ v : V, 1 ≤ ∑ u ∈ closedNbr G v, w u

/-- **Main Theorem (Theorem 1.1):** `γ(G □ H) ≥ ((39 - √21) / 50) * γ(G) * γ(H)`. -/
theorem vizing_world_record {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((39 - Real.sqrt 21) / 50) * (domNum G : ℝ) * (domNum H : ℝ) ≤ (domNum (boxProd G H) : ℝ) := by
  sorry

/-- Strict improvement of `cOpt = (39 - √21) / 50` over `2/3`. -/
theorem vizing_world_record_beats_two_thirds : (2 : ℝ) / 3 < cOpt := by sorry

/-- Decimal bracket `0.688348 < (39 - √21) / 50 < 0.688349`. -/
theorem cOpt_decimal_bracket : (0.688348 : ℝ) < cOpt ∧ cOpt < (0.688349 : ℝ) := by sorry

/-- **Proposition 4.1 (8-Case 4D Optimization):** `max(H₁, H₂, F₁, F₂) ≥ cOpt`. -/
theorem four_dim_optimization {x₁ x₂ y₁ y₂ : ℝ}
    (hx0 : 0 ≤ x₁) (hx12 : x₁ ≤ x₂) (hx21 : x₂ ≤ 1)
    (hy0 : 0 ≤ y₁) (hy12 : y₁ ≤ y₂) (hy21 : y₂ ≤ 1) :
    cOpt ≤ max (max (HBound x₁ y₂) (HBound y₁ x₂))
               (max (FBound x₁ x₂ y₁ y₂) (FBound y₁ y₂ x₁ x₂)) := by sorry

/-- **Theorem A (Theorem 1.2 — Asymmetric Randomized Two-Packing Decomposition Bound):** -/
theorem theorem_A_asymmetric_bound {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((3 * (domNum G : ℝ) - (twoPackingNum G : ℝ)) / 4) * (domNum H : ℝ)
      + ((2 * (domNum G : ℝ) - (packingNum G : ℝ)) / 8) * (twoPackingNum H : ℝ)
      - (max 0 ((domNum G : ℝ) - (twoPackingNum G : ℝ)) / 4) * (packingNum H : ℝ)
      ≤ (domNum (boxProd G H) : ℝ) := by sorry

/-- **Brešar's Subset-Domination Lemma (Lemma 2.2):** `2γ_G(S) ≤ |S| + ρ_G(S)`. -/
theorem bresar_subsetDom_lemma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * subsetDomNum G S ≤ S.card + subsetPackingNum G S := by sorry

/-- **Steiner's Lemma 2.1 (Lemma 2.3(1)):** `|N_G[v] ∩ S| ≤ 2 → γ_G(S) + ρ_G(S) ≤ ρ^{{2}}(G)`. -/
theorem steiner_lemma_2_1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hdeg : ∀ v : V, (closedNbr G v ∩ S).card ≤ 2) :
    subsetDomNum G S + subsetPackingNum G S ≤ twoPackingNum G := by sorry

/-- **Steiner's Lemma 2.3 (Lemma 2.3(2)):** `3γ_G(S) ≤ |S| + ρ^{{2}}(G)`. -/
theorem steiner_lemma_2_3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    3 * subsetDomNum G S ≤ S.card + twoPackingNum G := by sorry

/-- **Hybrid Subset-Domination Estimate (Remark 2.4):** `6γ_G(S) ≤ 2|S| + ρ^{{2}}(G) + 3ρ_G(S)`. -/
theorem subsetDom_miracle_lemma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    6 * subsetDomNum G S ≤ 2 * S.card + twoPackingNum G + 3 * subsetPackingNum G S := by sorry

/-- **Hou–Lu Bound (Theorem 2.5, part 1):** `ρ(G)γ(H) + γ^{{γ(G) - ρ(G)}}(H) ≤ γ(G □ H)`. -/
theorem hou_lu_bound {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    packingNum G * domNum H + kDomNum H (domNum G - packingNum G) ≤ domNum (boxProd G H) := by
  sorry

/-- **Steiner Corollary 3.3 (Theorem 2.5, exact `ℕ` form):** -/
theorem steiner_cor_3_3 {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    2 * (packingNum G * domNum H) + twoPackingNum H * (domNum G - packingNum G) ≤
      2 * domNum (boxProd G H) := by sorry

/-- **Steiner Corollary 3.3 (Theorem 2.5, real form):** -/
theorem steiner_cor_3_3_real {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (packingNum G : ℝ) * (domNum H : ℝ) +
      ((twoPackingNum H : ℝ) / 2) * ((domNum G : ℝ) - (packingNum G : ℝ)) ≤
      (domNum (boxProd G H) : ℝ) := by sorry

/-- **Theorem B (`G10`):** Every vertex of `G10` dominates at most `3` vertices of `S10`. -/
theorem G10_max_nbr_in_S : ∀ v : Fin 10, (closedNbr G10 v ∩ S10).card ≤ 3 := by sorry

/-- **Theorem B (`G10`):** Exact subset domination number `γ_{G10}(S10) = 3`. -/
theorem G10_subsetDomNum : subsetDomNum G10 S10 = 3 := by sorry

/-- **Theorem B (`G10`):** Exact domination number `γ(G10) = 3`. -/
theorem G10_domNum : domNum G10 = 3 := by sorry

/-- **Theorem B (`G10`):** Exact `2`-packing number `ρ(G10) = 2`. -/
theorem G10_packingNum : packingNum G10 = 2 := by sorry

/-- **Theorem B (`G10`):** Exact `2`-packing-function number `ρ^{{2}}(G10) = 4`. -/
theorem G10_twoPackingNum : twoPackingNum G10 = 4 := by sorry

/-- **Theorem B (`G10`):** Exact `3`-packing-function number `ρ^{{3}}(G10) = 6`. -/
theorem G10_threePackingNum : threePackingNum G10 = 6 := by sorry

/-- **Theorem B (`G10`):** Exact fractional domination number `γ_f(G10) = 9/4`. -/
theorem G10_fracDom_exact :
    (∃ w : Fin 10 → ℝ, IsFracDomFn G10 w ∧ ∑ v : Fin 10, w v = 9 / 4) ∧
    (∀ w : Fin 10 → ℝ, IsFracDomFn G10 w → (9 / 4 : ℝ) ≤ ∑ v : Fin 10, w v) := by sorry

/-- **Theorem B (Part 1a):** Refutation of `4γ_G(S) ≤ |S| + ρ^{{3}}(G) + ρ^{{2}}(G) - 2ρ(G)`. -/
theorem G10_refutes_k3_packing_ineq :
    S10.card + threePackingNum G10 + twoPackingNum G10 - 2 * packingNum G10 <
      4 * subsetDomNum G10 S10 := by sorry

/-- **Theorem B (Part 1b):** Refutation of `4γ_G(S) ≤ |S| + 3γ_f(G)` (`γ_f(G10) = 9/4`). -/
theorem G10_refutes_fractional_k3_ineq :
    (S10.card : ℝ) + 3 * (9 / 4 : ℝ) < 4 * (subsetDomNum G10 S10 : ℝ) := by sorry

/-- **Theorem B (Part 2 — Linear `k = 3` Packing-Hierarchy Slope Obstruction):** -/
theorem G10_k3_hierarchy_slope_obstruction (α₁ α₂ α₃ : ℝ)
    (hvalid : 4 * (subsetDomNum G10 S10 : ℝ) ≤
      (S10.card : ℝ) + α₃ * (threePackingNum G10 : ℝ) +
      α₂ * (twoPackingNum G10 : ℝ) + α₁ * (packingNum G10 : ℝ)) :
    (7 / 2 : ℝ) ≤ 3 * α₃ + 2 * α₂ + α₁ ∧
    (4 / 5 : ℝ) * (1 - ((3 * α₃ + 2 * α₂ + α₁) / 4) * tOpt) <
      (3 / 4 : ℝ) * (1 - (2 / 3 : ℝ) * tOpt) := by sorry

end VizingBound
