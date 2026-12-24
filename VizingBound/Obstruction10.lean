module

public import VizingBound.Optimization

/-!
# Theorem B: 10-Vertex `k = 3` Packing-Hierarchy Obstruction (`G₁₀`)

This module constructs the explicit 10-vertex graph `G10` on `Fin 10`:
- `C = {0, 1, 2, 3, 4}` is a 5-clique,
- `S10 = {5, 6, 7, 8, 9}` is an independent set with cross-edges:
  `5 ~ {2,3,4}`, `6 ~ {0,4}`, `7 ~ {0,2}`, `8 ~ {1,2,4}`, `9 ~ {1,3}`.

Using exact kernel-checked `decide` (ZERO `native_decide`) and the primal-dual
certificates `g = (3, 2, 1, 2, 1, 0, 0, 0, 0, 0)` (4-dominating, sum 9) and
`p₄ = (0, 0, 0, 0, 0, 1, 2, 2, 1, 3)` (4-packing, sum 9), we prove:
1. `|N_{G10}[v] ∩ S10| ≤ 3` for every `v : Fin 10`.
2. `|S10| = 5`, `γ_{G10}(S10) = 3` (and `γ(G10) = 3`).
3. `ρ(G10) = 2`, `ρ^{{2}}(G10) = 4`, `ρ^{{3}}(G10) = 6`.
4. Exact fractional domination number `γ_f(G10) = 9/4` (both upper witness and matching
   lower bound for every fractional dominating function).
5. Refutation of the `k = 3` packing inequality
   `4γ_G(S) ≤ |S| + ρ^{{3}}(G) + ρ^{{2}}(G) - 2ρ(G)` (`12 > 11`) AND the fractional
   inequality `4γ_G(S) ≤ |S| + 3γ_f(G)` (`12 > 11.75`).
6. Slope obstruction: ANY valid linear inequality
   `4γ_G(S) ≤ |S| + α₃ ρ^{{3}}(G) + α₂ ρ^{{2}}(G) + α₁ ρ(G)`
   must satisfy `3α₃ + 2α₂ + α₁ ≥ 7/2`, making its `k = 3` leftover slope strictly
   weaker than Steiner's `k = 2` slope at the tight point `t = (9 - √21) / 10`.
-/

@[expose] public section

namespace VizingBound

/-- Adjacency predicate for the 10-vertex obstruction graph `G10`. -/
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

/-- The 5-vertex independent target subset `S10 = {5, 6, 7, 8, 9}`. -/
def S10 : Finset (Fin 10) := {5, 6, 7, 8, 9}

/-- Exact `4`-dominating certificate `g = (3, 2, 1, 2, 1, 0, 0, 0, 0, 0)` of total weight `9`. -/
def g10Dom4 : Fin 10 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 1
  | _ => 0

/-- Exact `4`-packing certificate `p₄ = (0, 0, 0, 0, 0, 1, 2, 2, 1, 3)` of total weight `9`. -/
def g10Pack4 : Fin 10 → ℕ
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 3
  | _ => 0

/-- Fractional dominating function on a finite simple graph `G`. -/
def IsFracDomFn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ w v) ∧ ∀ v : V, 1 ≤ ∑ u ∈ closedNbr G v, w u

lemma G10_S_card : S10.card = 5 := by decide

/-- Every vertex of `G10` dominates at most `3` vertices of `S10`. -/
theorem G10_max_nbr_in_S : ∀ v : Fin 10, (closedNbr G10 v ∩ S10).card ≤ 3 := by
  decide

/-- No two vertices of `G10` dominate `S10`. -/
lemma G10_no_two_dom_S :
    ∀ u v : Fin 10, ∃ s ∈ S10, s ∉ closedNbr G10 u ∧ s ∉ closedNbr G10 v := by
  decide

/-- Exact subset domination number `γ_{G10}(S10) = 3`. -/
theorem G10_subsetDomNum : subsetDomNum G10 S10 = 3 := by
  apply le_antisymm
  · have hdom : Dominates G10 ({0, 1, 2} : Finset (Fin 10)) S10 := by
      rw [dominates_iff_closedNbr]
      decide
    have hle := subsetDomNum_le G10 hdom
    have hc : ({0, 1, 2} : Finset (Fin 10)).card = 3 := by decide
    omega
  · rcases exists_subsetDomSet G10 S10 with ⟨D, hDcard, hDdom⟩
    rw [dominates_iff_closedNbr] at hDdom
    by_contra hlt
    push Not at hlt
    have hle2 : D.card ≤ 2 := by omega
    by_cases hD0 : D = ∅
    · subst hD0
      rcases hDdom 5 (by decide) with ⟨d, hd, _⟩
      exact Finset.notMem_empty d hd
    · have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD0
      rcases hDne with ⟨u, hu⟩
      by_cases hD1 : (D.erase u) = ∅
      · rcases G10_no_two_dom_S u u with ⟨s, hsS, hsu, _⟩
        rcases hDdom s hsS with ⟨d, hdD, hsd⟩
        have hdu : d = u := by
          by_contra hne
          have : d ∈ D.erase u := Finset.mem_erase.mpr ⟨hne, hdD⟩
          rw [hD1] at this
          exact Finset.notMem_empty d this
        exact hsu (hdu ▸ hsd)
      · rcases Finset.nonempty_iff_ne_empty.mpr hD1 with ⟨v, hv⟩
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        have hvD : v ∈ D := (Finset.mem_erase.mp hv).2
        have hDeq : D = {u, v} := by
          have hsub : ({u, v} : Finset (Fin 10)) ⊆ D := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu
            · rw [Finset.mem_singleton.mp hx']; exact hvD
          have hc : ({u, v} : Finset (Fin 10)).card = 2 := Finset.card_pair hvu.symm
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        rcases G10_no_two_dom_S u v with ⟨s, hsS, hsu, hsv⟩
        rcases hDdom s hsS with ⟨d, hdD, hsd⟩
        rw [hDeq] at hdD
        rcases Finset.mem_insert.mp hdD with rfl | hd'
        · exact hsu hsd
        · rw [Finset.mem_singleton.mp hd'] at hsd
          exact hsv hsd

/-- Exact domination number `γ(G10) = 3`. -/
theorem G10_domNum : domNum G10 = 3 := by
  apply le_antisymm
  · have hdom : IsDomSet G10 ({0, 1, 2} : Finset (Fin 10)) := by
      rw [IsDomSet, dominates_iff_closedNbr]
      decide
    have hle := domNum_le G10 hdom
    have hc : ({0, 1, 2} : Finset (Fin 10)).card = 3 := by decide
    omega
  · rw [← G10_subsetDomNum]
    exact subsetDomNum_mono G10 (Finset.subset_univ S10)

lemma G10_dom4_valid : IsKDomFn G10 4 g10Dom4 := by
  unfold IsKDomFn
  decide

lemma G10_dom4_sum : ∑ v : Fin 10, g10Dom4 v = 9 := by decide

lemma G10_pack4_valid : IsKPackingFn G10 4 g10Pack4 := by
  unfold IsKPackingFn
  decide

lemma G10_pack4_sum : ∑ v : Fin 10, g10Pack4 v = 9 := by decide

/-- Universal upper bound from the 4-dominating certificate: `4 * ρ^{{k}}(G10) ≤ 9 * k`. -/
lemma G10_kPackingNum_upper (k : ℕ) : 4 * kPackingNum G10 k ≤ 9 * k := by
  rcases exists_kPackingFn G10 k with ⟨f, hf, hsum⟩
  have hd := kPackingFn_kDomFn_duality G10 hf G10_dom4_valid
  rw [hsum, G10_dom4_sum] at hd
  omega

/-- `{6, 9}` is a 2-packing of size `2` in `G10`. -/
lemma G10_packing_two_ge : 2 ≤ packingNum G10 := by
  have hP : IsTwoPacking G10 ({6, 9} : Finset (Fin 10)) := by
    rw [isTwoPacking_iff_closedNbr_inter_card_le_one]
    decide
  have hle := card_le_packingNum_of_isTwoPacking G10 hP
  have hc : ({6, 9} : Finset (Fin 10)).card = 2 := by decide
  omega

/-- Exact `2`-packing number `ρ(G10) = 2`. -/
theorem G10_packingNum : packingNum G10 = 2 := by
  have h1 := G10_packing_two_ge
  have h2 := G10_kPackingNum_upper 1
  dsimp only [packingNum] at *
  omega

/-- Exact `2`-packing-function number `ρ^{{2}}(G10) = 4`. -/
theorem G10_twoPackingNum : twoPackingNum G10 = 4 := by
  have h1 : 4 ≤ twoPackingNum G10 := by
    have := mul_packingNum_le_kPackingNum G10 2
    rw [G10_packingNum] at this
    exact this
  have h2 := G10_kPackingNum_upper 2
  dsimp only [twoPackingNum] at *
  omega

/-- Exact `3`-packing-function number `ρ^{{3}}(G10) = 6`. -/
theorem G10_threePackingNum : threePackingNum G10 = 6 := by
  have h1 : 6 ≤ threePackingNum G10 := by
    have := mul_packingNum_le_kPackingNum G10 3
    rw [G10_packingNum] at this
    exact this
  have h2 := G10_kPackingNum_upper 3
  dsimp only [threePackingNum] at *
  omega

/-- **Exact Fractional Domination Number `γ_f(G10) = 9/4` (Primal Witness + Dual Lower Bound):**
There exists a fractional dominating function `w` on `G10` with total weight `9/4`, AND every
fractional dominating function `w'` on `G10` has total weight `≥ 9/4`. -/
theorem G10_fracDom_exact :
    (∃ w : Fin 10 → ℝ, IsFracDomFn G10 w ∧ ∑ v : Fin 10, w v = 9 / 4) ∧
    (∀ w : Fin 10 → ℝ, IsFracDomFn G10 w → (9 / 4 : ℝ) ≤ ∑ v : Fin 10, w v) := by
  constructor
  · refine ⟨fun v => (g10Dom4 v : ℝ) / 4, ⟨fun v => div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩, ?_⟩
    · intro v
      have h4 : (4 : ℝ) ≤ ((∑ u ∈ closedNbr G10 v, g10Dom4 u : ℕ) : ℝ) :=
        Nat.cast_le.mpr (G10_dom4_valid v)
      rw [← Finset.sum_div]
      push_cast at h4
      linarith
    · rw [← Finset.sum_div]
      have h9 : (∑ v : Fin 10, (g10Dom4 v : ℝ)) = 9 := by
        rw [← Nat.cast_sum, G10_dom4_sum]
        norm_num
      rw [h9]
  · intro w ⟨hw0, hwdom⟩
    -- Double-counting with q(v) = g10Pack4(v) / 4:
    have h1 : (9 : ℝ) ≤ ∑ v : Fin 10, (g10Pack4 v : ℝ) * ∑ u ∈ closedNbr G10 v, w u := by
      have hsum9 : (9 : ℝ) = ∑ v : Fin 10, (g10Pack4 v : ℝ) := by
        exact_mod_cast G10_pack4_sum.symm
      rw [hsum9]
      refine Finset.sum_le_sum (fun v _ => ?_)
      have hle := mul_le_mul_of_nonneg_left (hwdom v) (Nat.cast_nonneg (g10Pack4 v))
      simpa using hle
    have hswap : ∑ v : Fin 10, (g10Pack4 v : ℝ) * ∑ u ∈ closedNbr G10 v, w u =
        ∑ u : Fin 10, w u * ∑ v ∈ closedNbr G10 u, (g10Pack4 v : ℝ) := by
      have hL : ∀ v : Fin 10, (g10Pack4 v : ℝ) * ∑ u ∈ closedNbr G10 v, w u =
          ∑ u : Fin 10, if u ∈ closedNbr G10 v then (g10Pack4 v : ℝ) * w u else 0 := by
        intro v
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1; ext u; simp
      have hR : ∀ u : Fin 10, w u * ∑ v ∈ closedNbr G10 u, (g10Pack4 v : ℝ) =
          ∑ v : Fin 10, if v ∈ closedNbr G10 u then (g10Pack4 v : ℝ) * w u else 0 := by
        intro u
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun v => v ∈ closedNbr G10 u) = closedNbr G10 u := by
          ext v; simp
        rw [hf]
        refine Finset.sum_congr rfl (fun v _ => mul_comm _ _)
      simp_rw [hL, hR]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      simp only [mem_closedNbr_comm]
    have h2 : ∑ u : Fin 10, w u * ∑ v ∈ closedNbr G10 u, (g10Pack4 v : ℝ) ≤
        4 * ∑ u : Fin 10, w u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun u _ => ?_)
      have hp4 : ∑ v ∈ closedNbr G10 u, (g10Pack4 v : ℝ) ≤ 4 := by
        exact_mod_cast G10_pack4_valid u
      rw [mul_comm 4]
      exact mul_le_mul_of_nonneg_left hp4 (hw0 u)
    linarith

/-- **Theorem B (Part 1 — Refutation of Linear `k = 3` Packing Inequality):**
`G10` satisfies `|N[v] ∩ S10| ≤ 3` everywhere, yet
`|S10| + ρ^{{3}}(G10) + ρ^{{2}}(G10) - 2ρ(G10) = 11 < 12 = 4γ_{G10}(S10)`. -/
theorem G10_refutes_k3_packing_ineq :
    S10.card + threePackingNum G10 + twoPackingNum G10 - 2 * packingNum G10 <
      4 * subsetDomNum G10 S10 := by
  rw [G10_S_card, G10_threePackingNum, G10_twoPackingNum, G10_packingNum, G10_subsetDomNum]
  omega

/-- **Theorem B (Part 2 — Refutation of Fractional `k = 3` Inequality):**
`|S10| + 3 * γ_f(G10) = 47/4 = 11.75 < 12 = 4γ_{G10}(S10)`. -/
theorem G10_refutes_fractional_k3_ineq :
    (S10.card : ℝ) + 3 * (9 / 4 : ℝ) < 4 * (subsetDomNum G10 S10 : ℝ) := by
  rw [G10_S_card, G10_subsetDomNum]
  norm_num

/-- **Theorem B (Part 3 — Linear `k = 3` Packing-Hierarchy Slope Obstruction):**
Any valid linear inequality `4γ_G(S) ≤ |S| + α₃ ρ^{{3}}(G) + α₂ ρ^{{2}}(G) + α₁ ρ(G)`
tested on `(G10, S10)` forces `3α₃ + 2α₂ + α₁ ≥ 7/2`, which makes the resulting `k = 3`
leftover slope `(4/5)(1 - ((3α₃ + 2α₂ + α₁)/4) * t)` strictly worse than Steiner's `k = 2`
leftover slope `(3/4)(1 - (2/3) * t)` at the tight point `t = (9 - √21)/10`. -/
theorem G10_k3_hierarchy_slope_obstruction (α₁ α₂ α₃ : ℝ)
    (hvalid : 4 * (subsetDomNum G10 S10 : ℝ) ≤
      (S10.card : ℝ) + α₃ * (threePackingNum G10 : ℝ) +
      α₂ * (twoPackingNum G10 : ℝ) + α₁ * (packingNum G10 : ℝ)) :
    (7 / 2 : ℝ) ≤ 3 * α₃ + 2 * α₂ + α₁ ∧
    (4 / 5 : ℝ) * (1 - ((3 * α₃ + 2 * α₂ + α₁) / 4) * tOpt) <
      (3 / 4 : ℝ) * (1 - (2 / 3 : ℝ) * tOpt) := by
  rw [G10_subsetDomNum, G10_S_card, G10_threePackingNum, G10_twoPackingNum, G10_packingNum] at hvalid
  push_cast at hvalid
  have hsum : (7 / 2 : ℝ) ≤ 3 * α₃ + 2 * α₂ + α₁ := by linarith
  refine ⟨hsum, ?_⟩
  rcases sqrt21_bounds with ⟨_, hhi⟩
  have ht_gt : (1 / 4 : ℝ) < tOpt := by
    simp only [tOpt]
    linarith
  nlinarith

end VizingBound
