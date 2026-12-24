module

public import VizingBound.HouLu
public import VizingBound.RandomizedPacking
public import Mathlib.Analysis.Real.Sqrt

/-!
# 4D Algebraic Optimization and the Main World-Record Bound on Vizing's Conjecture

This module proves:
1. `four_dim_optimization`: On `{0 ≤ x₁ ≤ x₂ ≤ 1, 0 ≤ y₁ ≤ y₂ ≤ 1}`,
   `max(H₁, H₂, F₁, F₂) ≥ (39 - √21) / 50 ≈ 0.6883484861`
   via the elementary 8-case algebraic analysis around `t = (9 - √21) / 10`.
2. `vizing_world_record`: For ALL finite simple graphs `G` and `H` (including empty graphs),
   `((39 - Real.sqrt 21) / 50) * γ(G) * γ(H) ≤ γ(G □ H)`.
3. `vizing_world_record_beats_two_thirds`: `2 / 3 < (39 - √21) / 50` and numeric bracket
   `0.688348 < (39 - √21) / 50 < 0.688349`.
-/

@[expose] public section

namespace VizingBound

/-- Critical parameter `t = (9 - √21) / 10 ≈ 0.4417424305`. -/
noncomputable def tOpt : ℝ := (9 - Real.sqrt 21) / 10

/-- World-record universal constant `c = (39 - √21) / 50 ≈ 0.6883484861`. -/
noncomputable def cOpt : ℝ := (39 - Real.sqrt 21) / 50

/-- Normalized Hou–Lu / Steiner Corollary 3.3 bound `H(x₁, y₂) = x₁ + y₂(1 - x₁)`. -/
def HBound (x₁ y₂ : ℝ) : ℝ := x₁ + y₂ * (1 - x₁)

/-- Normalized Theorem A bound `F(x₁, x₂, y₁, y₂)`. -/
noncomputable def FBound (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  3 / 4 - x₂ / 2 + y₂ * (1 / 2 - x₁ / 4) - y₁ * max 0 (1 / 4 - x₂ / 2)

lemma sqrt21_sq : Real.sqrt 21 ^ 2 = 21 :=
  Real.sq_sqrt (by norm_num)

lemma sqrt21_bounds : (4.58 : ℝ) < Real.sqrt 21 ∧ Real.sqrt 21 < (4.59 : ℝ) := by
  constructor
  · have h1 : (4.58 : ℝ) ^ 2 < 21 := by norm_num
    have h2 : (4.58 : ℝ) ^ 2 < Real.sqrt 21 ^ 2 := by rw [sqrt21_sq]; exact h1
    nlinarith [Real.sqrt_nonneg 21]
  · have h1 : (21 : ℝ) < (4.59 : ℝ) ^ 2 := by norm_num
    have h2 : Real.sqrt 21 ^ 2 < (4.59 : ℝ) ^ 2 := by rw [sqrt21_sq]; exact h1
    nlinarith [Real.sqrt_nonneg 21]

lemma tOpt_bounds : (0 : ℝ) < tOpt ∧ tOpt < 1 / 2 := by
  rcases sqrt21_bounds with ⟨hlo, hhi⟩
  simp only [tOpt]
  constructor <;> linarith

lemma tOpt_poly : 5 * tOpt ^ 2 - 9 * tOpt + 3 = 0 := by
  have hsq := sqrt21_sq
  simp only [tOpt]
  nlinarith

lemma cOpt_eq_H : cOpt = 2 * tOpt - tOpt ^ 2 := by
  have hsq := sqrt21_sq
  simp only [cOpt, tOpt]
  nlinarith

lemma cOpt_eq_F : cOpt = 3 / 4 - tOpt / 4 + tOpt ^ 2 / 4 := by
  have hsq := sqrt21_sq
  simp only [cOpt, tOpt]
  nlinarith

/-- Strict improvement over Aliabadi–Krop's `2/3` barrier! -/
theorem vizing_world_record_beats_two_thirds : (2 : ℝ) / 3 < cOpt := by
  have hsq := sqrt21_sq
  have hpos := Real.sqrt_nonneg 21
  have hlt : Real.sqrt 21 < 17 / 3 := by nlinarith
  simp only [cOpt]
  linarith

/-- Exact decimal bracket: `0.688348 < (39 - √21) / 50 < 0.688349`. -/
theorem cOpt_decimal_bracket : (0.688348 : ℝ) < cOpt ∧ cOpt < (0.688349 : ℝ) := by
  have hsq := sqrt21_sq
  have hpos := Real.sqrt_nonneg 21
  have hlo : (4.58255 : ℝ) < Real.sqrt 21 := by nlinarith
  have hhi : Real.sqrt 21 < (4.58260 : ℝ) := by nlinarith
  simp only [cOpt]
  constructor <;> linarith

/-- Helper for Cases 5–8: `x₁ < tOpt`, `y₁ < tOpt`, and `x₂ ≤ y₂`. -/
private lemma four_dim_opt_low_symm {x₁ x₂ y₁ y₂ : ℝ}
    (hx0 : 0 ≤ x₁) (hx12 : x₁ ≤ x₂) (hx21 : x₂ ≤ 1)
    (hy0 : 0 ≤ y₁) (hy12 : y₁ ≤ y₂) (hy21 : y₂ ≤ 1)
    (hx1t : x₁ < tOpt) (hy1t : y₁ < tOpt) (hxy2 : x₂ ≤ y₂) :
    cOpt ≤ max (max (HBound x₁ y₂) (HBound y₁ x₂))
               (max (FBound x₁ x₂ y₁ y₂) (FBound y₁ y₂ x₁ x₂)) := by
  rcases tOpt_bounds with ⟨ht0, hthalf⟩
  have hcH := cOpt_eq_H
  have hcF := cOpt_eq_F
  by_cases hx2t : x₂ ≤ tOpt
  · -- Cases 5 & 6: x₂ ≤ tOpt (both y₂ ≤ tOpt and y₂ > tOpt handled simultaneously!)
    apply le_trans _ (le_max_right _ _)
    apply le_trans _ (le_max_left _ _)
    have hpos : 0 ≤ 1 / 4 - x₂ / 2 := by linarith
    have hF1 : FBound x₁ x₂ y₁ y₂ =
        3 / 4 - x₂ / 2 + y₂ * (1 / 2 - x₁ / 4) - y₁ * (1 / 4 - x₂ / 2) := by
      rw [FBound, max_eq_right hpos]
    rw [hF1, hcF]
    -- First drop y₁ ≤ y₂, then x₁ ≤ x₂, then y₂ ≥ x₂, then factor (t - x₂)(1 - t - x₂) ≥ 0
    have hstep1 : 3 / 4 - x₂ / 2 + y₂ * (1 / 4 + x₂ / 2 - x₁ / 4) ≤
        3 / 4 - x₂ / 2 + y₂ * (1 / 2 - x₁ / 4) - y₁ * (1 / 4 - x₂ / 2) := by
      nlinarith
    have hstep2 : 3 / 4 - x₂ / 2 + x₂ * (1 / 4 + x₂ / 4) ≤
        3 / 4 - x₂ / 2 + y₂ * (1 / 4 + x₂ / 2 - x₁ / 4) := by
      nlinarith
    have hstep3 : 3 / 4 - tOpt / 4 + tOpt ^ 2 / 4 ≤ 3 / 4 - x₂ / 2 + x₂ * (1 / 4 + x₂ / 4) := by
      have hfac : (3 / 4 - x₂ / 2 + x₂ * (1 / 4 + x₂ / 4)) - (3 / 4 - tOpt / 4 + tOpt ^ 2 / 4) =
          (tOpt - x₂) * (1 - tOpt - x₂) / 4 := by ring
      have hnonneg : 0 ≤ (tOpt - x₂) * (1 - tOpt - x₂) / 4 := by nlinarith
      linarith
    linarith
  · push Not at hx2t
    by_cases hx2half : x₂ ≤ 1 / 2
    · -- Case 7: tOpt < x₂ ≤ 1/2
      apply le_trans _ (le_max_right _ _)
      apply le_trans _ (le_max_left _ _)
      have hpos : 0 ≤ 1 / 4 - x₂ / 2 := by linarith
      have hF1 : FBound x₁ x₂ y₁ y₂ =
          3 / 4 - x₂ / 2 + y₂ * (1 / 2 - x₁ / 4) - y₁ * (1 / 4 - x₂ / 2) := by
        rw [FBound, max_eq_right hpos]
      rw [hF1, hcF]
      -- y₂ ≥ x₂, x₁ < t, y₁ < t give F₁ ≥ 3/4 - t/4 + t*x₂/4 ≥ 3/4 - t/4 + t²/4 = c!
      have h1 : x₂ * (1 / 2 - tOpt / 4) ≤ y₂ * (1 / 2 - x₁ / 4) := by nlinarith
      have h2 : y₁ * (1 / 4 - x₂ / 2) ≤ tOpt * (1 / 4 - x₂ / 2) := by nlinarith
      have h3 : 3 / 4 - tOpt / 4 + tOpt ^ 2 / 4 ≤
          3 / 4 - x₂ / 2 + x₂ * (1 / 2 - tOpt / 4) - tOpt * (1 / 4 - x₂ / 2) := by
        nlinarith
      linarith
    · -- Case 8: 1/2 < x₂ ≤ y₂
      push Not at hx2half
      by_cases hH : cOpt ≤ HBound x₁ y₂ ∨ cOpt ≤ HBound y₁ x₂
      · apply le_trans _ (le_max_left _ _)
        rcases hH with h1 | h2
        · exact le_trans h1 (le_max_left _ _)
        · exact le_trans h2 (le_max_right _ _)
      · push Not at hH
        rcases hH with ⟨hH1, hH2⟩
        -- From H₁ < c = 2t - t²: (1 - y₂)(t² - x₁ y₂) ≥ (y₂ - t)² ≥ 0, so x₁ y₂ ≤ t²!
        have h1_lt : y₂ < 1 := by
          by_contra hge
          push Not at hge
          have hy2_eq : y₂ = 1 := le_antisymm hy21 hge
          have hH1_eq : HBound x₁ y₂ = 1 := by simp [HBound, hy2_eq]
          have hc1 : cOpt < 1 := by
            have : 0 < (1 - tOpt) ^ 2 := sq_pos_of_pos (by linarith)
            linarith
          linarith
        have hxy_prod1 : x₁ * y₂ ≤ tOpt ^ 2 := by
          have hkey : (1 - y₂) * (tOpt ^ 2 - x₁ * y₂) =
              (y₂ - tOpt) ^ 2 + y₂ * (cOpt - HBound x₁ y₂) := by
            simp only [HBound, hcH]; ring
          have hnonneg : 0 ≤ (1 - y₂) * (tOpt ^ 2 - x₁ * y₂) := by
            rw [hkey]
            have h1 := sq_nonneg (y₂ - tOpt)
            have h2 : 0 ≤ y₂ * (cOpt - HBound x₁ y₂) := mul_nonneg (by linarith) (by linarith)
            linarith
          by_contra hgt
          push Not at hgt
          have hneg : (1 - y₂) * (tOpt ^ 2 - x₁ * y₂) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) (by linarith)
          linarith
        have h2_lt : x₂ < 1 := by
          by_contra hge
          push Not at hge
          have hx2_eq : x₂ = 1 := le_antisymm hx21 hge
          have hH2_eq : HBound y₁ x₂ = 1 := by simp [HBound, hx2_eq]
          have hc1 : cOpt < 1 := by
            have : 0 < (1 - tOpt) ^ 2 := sq_pos_of_pos (by linarith)
            linarith
          linarith
        have hxy_prod2 : y₁ * x₂ ≤ tOpt ^ 2 := by
          have hkey : (1 - x₂) * (tOpt ^ 2 - y₁ * x₂) =
              (x₂ - tOpt) ^ 2 + x₂ * (cOpt - HBound y₁ x₂) := by
            simp only [HBound, hcH]; ring
          have hnonneg : 0 ≤ (1 - x₂) * (tOpt ^ 2 - y₁ * x₂) := by
            rw [hkey]
            have h1 := sq_nonneg (x₂ - tOpt)
            have h2 : 0 ≤ x₂ * (cOpt - HBound y₁ x₂) := mul_nonneg (by linarith) (by linarith)
            linarith
          by_contra hgt
          push Not at hgt
          have hneg : (1 - x₂) * (tOpt ^ 2 - y₁ * x₂) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) (by linarith)
          linarith
        -- Now (F₁ + F₂)/2 = 3/4 - (x₁ y₂ + y₁ x₂)/8 ≥ 3/4 - t²/4 > c!
        have hF1 : FBound x₁ x₂ y₁ y₂ = 3 / 4 - x₂ / 2 + y₂ * (1 / 2 - x₁ / 4) := by
          have hneg : 1 / 4 - x₂ / 2 ≤ 0 := by linarith
          rw [FBound, max_eq_left hneg]; ring
        have hF2 : FBound y₁ y₂ x₁ x₂ = 3 / 4 - y₂ / 2 + x₂ * (1 / 2 - y₁ / 4) := by
          have hneg : 1 / 4 - y₂ / 2 ≤ 0 := by linarith
          rw [FBound, max_eq_left hneg]; ring
        have havg : cOpt ≤ (FBound x₁ x₂ y₁ y₂ + FBound y₁ y₂ x₁ x₂) / 2 := by
          rw [hF1, hF2, hcF]
          have hpos : 0 < tOpt * (1 - 2 * tOpt) := mul_pos ht0 (by linarith)
          linarith [hxy_prod1, hxy_prod2]
        apply le_trans _ (le_max_right _ _)
        by_cases hcmp : FBound x₁ x₂ y₁ y₂ ≤ FBound y₁ y₂ x₁ x₂
        · exact le_trans (by linarith) (le_max_right _ _)
        · exact le_trans (by linarith) (le_max_left _ _)

/-- **8-Case Elementary 4D Optimization Theorem:**
For all `0 ≤ x₁ ≤ x₂ ≤ 1` and `0 ≤ y₁ ≤ y₂ ≤ 1`,
`max(H₁, H₂, F₁, F₂) ≥ (39 - √21) / 50`. -/
theorem four_dim_optimization {x₁ x₂ y₁ y₂ : ℝ}
    (hx0 : 0 ≤ x₁) (hx12 : x₁ ≤ x₂) (hx21 : x₂ ≤ 1)
    (hy0 : 0 ≤ y₁) (hy12 : y₁ ≤ y₂) (hy21 : y₂ ≤ 1) :
    cOpt ≤ max (max (HBound x₁ y₂) (HBound y₁ x₂))
               (max (FBound x₁ x₂ y₁ y₂) (FBound y₁ y₂ x₁ x₂)) := by
  rcases tOpt_bounds with ⟨ht0, hthalf⟩
  have hcH := cOpt_eq_H
  have hcF := cOpt_eq_F
  -- Case 1: x₁ ≥ t and y₂ ≥ t  =>  H₁ ≥ c
  by_cases h1 : tOpt ≤ x₁ ∧ tOpt ≤ y₂
  · apply le_trans _ (le_max_left _ _)
    apply le_trans _ (le_max_left _ _)
    simp only [HBound, hcH]
    nlinarith [h1.1, h1.2]
  -- Case 2: y₁ ≥ t and x₂ ≥ t  =>  H₂ ≥ c
  by_cases h2 : tOpt ≤ y₁ ∧ tOpt ≤ x₂
  · apply le_trans _ (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    simp only [HBound, hcH]
    nlinarith [h2.1, h2.2]
  -- Case 3: x₁ ≥ t and y₂ < t  =>  F₂ ≥ c
  by_cases h3 : tOpt ≤ x₁ ∧ y₂ < tOpt
  · apply le_trans _ (le_max_right _ _)
    apply le_trans _ (le_max_right _ _)
    have hpos : 0 ≤ 1 / 4 - y₂ / 2 := by linarith [h3.2]
    have hF2 : FBound y₁ y₂ x₁ x₂ =
        3 / 4 - y₂ / 2 + x₂ * (1 / 2 - y₁ / 4) - x₁ * (1 / 4 - y₂ / 2) := by
      rw [FBound, max_eq_right hpos]
    rw [hF2, hcF]
    have hs1 : 3 / 4 - y₂ / 2 + x₁ * (1 / 4 + y₂ / 2 - y₁ / 4) ≤
        3 / 4 - y₂ / 2 + x₂ * (1 / 2 - y₁ / 4) - x₁ * (1 / 4 - y₂ / 2) := by
      nlinarith [h3.1, h3.2]
    have hs2 : 3 / 4 - y₂ / 2 + tOpt * (1 / 4 + y₂ / 4) ≤
        3 / 4 - y₂ / 2 + x₁ * (1 / 4 + y₂ / 2 - y₁ / 4) := by
      nlinarith [h3.1, h3.2]
    have hs3 : 3 / 4 - tOpt / 4 + tOpt ^ 2 / 4 ≤ 3 / 4 - y₂ / 2 + tOpt * (1 / 4 + y₂ / 4) := by
      nlinarith [h3.2]
    linarith
  -- Case 4: y₁ ≥ t and x₂ < t  =>  F₁ ≥ c
  by_cases h4 : tOpt ≤ y₁ ∧ x₂ < tOpt
  · apply le_trans _ (le_max_right _ _)
    apply le_trans _ (le_max_left _ _)
    have hpos : 0 ≤ 1 / 4 - x₂ / 2 := by linarith [h4.2]
    have hF1 : FBound x₁ x₂ y₁ y₂ =
        3 / 4 - x₂ / 2 + y₂ * (1 / 2 - x₁ / 4) - y₁ * (1 / 4 - x₂ / 2) := by
      rw [FBound, max_eq_right hpos]
    rw [hF1, hcF]
    have hs1 : 3 / 4 - x₂ / 2 + y₁ * (1 / 4 + x₂ / 2 - x₁ / 4) ≤
        3 / 4 - x₂ / 2 + y₂ * (1 / 2 - x₁ / 4) - y₁ * (1 / 4 - x₂ / 2) := by
      nlinarith [h4.1, h4.2]
    have hs2 : 3 / 4 - x₂ / 2 + tOpt * (1 / 4 + x₂ / 4) ≤
        3 / 4 - x₂ / 2 + y₁ * (1 / 4 + x₂ / 2 - x₁ / 4) := by
      nlinarith [h4.1, h4.2]
    have hs3 : 3 / 4 - tOpt / 4 + tOpt ^ 2 / 4 ≤ 3 / 4 - x₂ / 2 + tOpt * (1 / 4 + x₂ / 4) := by
      nlinarith [h4.2]
    linarith
  -- Remaining cases: x₁ < tOpt and y₁ < tOpt!
  have hx1t : x₁ < tOpt := by
    by_contra hge
    push Not at hge
    by_cases hy2t : tOpt ≤ y₂
    · exact h1 ⟨hge, hy2t⟩
    · push Not at hy2t; exact h3 ⟨hge, hy2t⟩
  have hy1t : y₁ < tOpt := by
    by_contra hge
    push Not at hge
    by_cases hx2t : tOpt ≤ x₂
    · exact h2 ⟨hge, hx2t⟩
    · push Not at hx2t; exact h4 ⟨hge, hx2t⟩
  by_cases hxy2 : x₂ ≤ y₂
  · exact four_dim_opt_low_symm hx0 hx12 hx21 hy0 hy12 hy21 hx1t hy1t hxy2
  · push Not at hxy2
    have hsym := four_dim_opt_low_symm hy0 hy12 hy21 hx0 hx12 hx21 hy1t hx1t (le_of_lt hxy2)
    have hcomm : max (max (HBound y₁ x₂) (HBound x₁ y₂))
                     (max (FBound y₁ y₂ x₁ x₂) (FBound x₁ x₂ y₁ y₂)) =
                 max (max (HBound x₁ y₂) (HBound y₁ x₂))
                     (max (FBound x₁ x₂ y₁ y₂) (FBound y₁ y₂ x₁ x₂)) := by
      rw [max_comm (HBound y₁ x₂), max_comm (FBound y₁ y₂ x₁ x₂)]
    exact hcomm ▸ hsym

/-- **MAIN THEOREM (NEW WORLD RECORD ON VIZING'S 1968 CONJECTURE):**
For ALL finite simple graphs `G` and `H` (including empty and disconnected graphs),
```
γ(G □ H) ≥ ((39 - √21) / 50) * γ(G) * γ(H) ≈ 0.6883484861 * γ(G) * γ(H),
```
strictly breaking the `2/3` barrier of Aliabadi and Krop (2026). -/
theorem vizing_world_record {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((39 - Real.sqrt 21) / 50) * (domNum G : ℝ) * (domNum H : ℝ) ≤ (domNum (boxProd G H) : ℝ) := by
  by_cases hg0 : domNum G = 0
  · simp [hg0]
  by_cases hh0 : domNum H = 0
  · simp [hh0]
  have hg_pos : (0 : ℝ) < (domNum G : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg0)
  have hh_pos : (0 : ℝ) < (domNum H : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh0)
  have hprod_pos : (0 : ℝ) < (domNum G : ℝ) * (domNum H : ℝ) := mul_pos hg_pos hh_pos
  -- Normalized coordinates x₁, x₂, y₁, y₂
  let x₁ : ℝ := (packingNum G : ℝ) / (domNum G : ℝ)
  let x₂ : ℝ := (twoPackingNum G : ℝ) / (2 * (domNum G : ℝ))
  let y₁ : ℝ := (packingNum H : ℝ) / (domNum H : ℝ)
  let y₂ : ℝ := (twoPackingNum H : ℝ) / (2 * (domNum H : ℝ))
  have hx0 : 0 ≤ x₁ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hg_pos)
  have hy0 : 0 ≤ y₁ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hh_pos)
  have hx12 : x₁ ≤ x₂ := by
    have h2 : 2 * (packingNum G : ℝ) ≤ (twoPackingNum G : ℝ) := by
      exact_mod_cast two_mul_packingNum_le_twoPackingNum G
    simp only [x₁, x₂]
    rw [div_le_div_iff₀ hg_pos (by linarith)]
    nlinarith
  have hy12 : y₁ ≤ y₂ := by
    have h2 : 2 * (packingNum H : ℝ) ≤ (twoPackingNum H : ℝ) := by
      exact_mod_cast two_mul_packingNum_le_twoPackingNum H
    simp only [y₁, y₂]
    rw [div_le_div_iff₀ hh_pos (by linarith)]
    nlinarith
  have hx21 : x₂ ≤ 1 := by
    have h2 : (twoPackingNum G : ℝ) ≤ 2 * (domNum G : ℝ) := by
      exact_mod_cast twoPackingNum_le_two_mul_domNum G
    simp only [x₂]
    exact (div_le_one (by linarith)).mpr h2
  have hy21 : y₂ ≤ 1 := by
    have h2 : (twoPackingNum H : ℝ) ≤ 2 * (domNum H : ℝ) := by
      exact_mod_cast twoPackingNum_le_two_mul_domNum H
    simp only [y₂]
    exact (div_le_one (by linarith)).mpr h2
  -- Normalized lower bounds H₁, H₂, F₁, F₂ ≤ γ(G □ H) / (γ(G) γ(H))
  have hH1 : HBound x₁ y₂ * ((domNum G : ℝ) * (domNum H : ℝ)) ≤ (domNum (boxProd G H) : ℝ) := by
    have h := steiner_cor_3_3_real G H
    have heq : HBound x₁ y₂ * ((domNum G : ℝ) * (domNum H : ℝ)) =
        (packingNum G : ℝ) * (domNum H : ℝ) +
        ((twoPackingNum H : ℝ) / 2) * ((domNum G : ℝ) - (packingNum G : ℝ)) := by
      simp only [HBound, x₁, y₂]
      field_simp
    linarith
  have hH2 : HBound y₁ x₂ * ((domNum G : ℝ) * (domNum H : ℝ)) ≤ (domNum (boxProd G H) : ℝ) := by
    have h := steiner_cor_3_3_real H G
    rw [domNum_boxProd_comm H G] at h
    have heq : HBound y₁ x₂ * ((domNum G : ℝ) * (domNum H : ℝ)) =
        (packingNum H : ℝ) * (domNum G : ℝ) +
        ((twoPackingNum G : ℝ) / 2) * ((domNum H : ℝ) - (packingNum H : ℝ)) := by
      simp only [HBound, y₁, x₂]
      field_simp
    linarith
  have hF1 : FBound x₁ x₂ y₁ y₂ * ((domNum G : ℝ) * (domNum H : ℝ)) ≤ (domNum (boxProd G H) : ℝ) := by
    have h := theorem_A_asymmetric_bound G H
    have hmax : max 0 (1 / 4 - x₂ / 2) * (domNum G : ℝ) =
        max 0 ((domNum G : ℝ) - (twoPackingNum G : ℝ)) / 4 := by
      have harg : (1 / 4 - x₂ / 2) * (domNum G : ℝ) = ((domNum G : ℝ) - (twoPackingNum G : ℝ)) / 4 := by
        simp only [x₂]; field_simp; ring
      by_cases hsign : 0 ≤ (domNum G : ℝ) - (twoPackingNum G : ℝ)
      · have hsign' : 0 ≤ 1 / 4 - x₂ / 2 := by nlinarith
        rw [max_eq_right hsign, max_eq_right hsign', harg]
      · push Not at hsign
        have hsign' : 1 / 4 - x₂ / 2 ≤ 0 := by nlinarith
        rw [max_eq_left (le_of_lt hsign), max_eq_left hsign']; ring
    have heq : FBound x₁ x₂ y₁ y₂ * ((domNum G : ℝ) * (domNum H : ℝ)) =
        ((3 * (domNum G : ℝ) - (twoPackingNum G : ℝ)) / 4) * (domNum H : ℝ)
        + ((2 * (domNum G : ℝ) - (packingNum G : ℝ)) / 8) * (twoPackingNum H : ℝ)
        - (max 0 ((domNum G : ℝ) - (twoPackingNum G : ℝ)) / 4) * (packingNum H : ℝ) := by
      simp only [FBound, x₁, x₂, y₁, y₂]
      have hterm1 : (3 / 4 - (twoPackingNum G : ℝ) / (2 * (domNum G : ℝ)) / 2) *
          ((domNum G : ℝ) * (domNum H : ℝ)) =
          ((3 * (domNum G : ℝ) - (twoPackingNum G : ℝ)) / 4) * (domNum H : ℝ) := by
        field_simp; ring
      have hterm2 : ((twoPackingNum H : ℝ) / (2 * (domNum H : ℝ)) *
          (1 / 2 - (packingNum G : ℝ) / (domNum G : ℝ) / 4)) *
          ((domNum G : ℝ) * (domNum H : ℝ)) =
          ((2 * (domNum G : ℝ) - (packingNum G : ℝ)) / 8) * (twoPackingNum H : ℝ) := by
        field_simp; ring
      have hterm3 : ((packingNum H : ℝ) / (domNum H : ℝ) *
          max 0 (1 / 4 - (twoPackingNum G : ℝ) / (2 * (domNum G : ℝ)) / 2)) *
          ((domNum G : ℝ) * (domNum H : ℝ)) =
          (max 0 ((domNum G : ℝ) - (twoPackingNum G : ℝ)) / 4) * (packingNum H : ℝ) := by
        have h1 : ((packingNum H : ℝ) / (domNum H : ℝ) *
            max 0 (1 / 4 - x₂ / 2)) * ((domNum G : ℝ) * (domNum H : ℝ)) =
            (max 0 (1 / 4 - x₂ / 2) * (domNum G : ℝ)) * (packingNum H : ℝ) := by
          field_simp
        rw [hmax] at h1
        exact h1
      linarith
    linarith
  have hF2 : FBound y₁ y₂ x₁ x₂ * ((domNum G : ℝ) * (domNum H : ℝ)) ≤ (domNum (boxProd G H) : ℝ) := by
    have h := theorem_A_asymmetric_bound H G
    rw [domNum_boxProd_comm H G] at h
    have hmax : max 0 (1 / 4 - y₂ / 2) * (domNum H : ℝ) =
        max 0 ((domNum H : ℝ) - (twoPackingNum H : ℝ)) / 4 := by
      have harg : (1 / 4 - y₂ / 2) * (domNum H : ℝ) = ((domNum H : ℝ) - (twoPackingNum H : ℝ)) / 4 := by
        simp only [y₂]; field_simp; ring
      by_cases hsign : 0 ≤ (domNum H : ℝ) - (twoPackingNum H : ℝ)
      · have hsign' : 0 ≤ 1 / 4 - y₂ / 2 := by nlinarith
        rw [max_eq_right hsign, max_eq_right hsign', harg]
      · push Not at hsign
        have hsign' : 1 / 4 - y₂ / 2 ≤ 0 := by nlinarith
        rw [max_eq_left (le_of_lt hsign), max_eq_left hsign']; ring
    have heq : FBound y₁ y₂ x₁ x₂ * ((domNum G : ℝ) * (domNum H : ℝ)) =
        ((3 * (domNum H : ℝ) - (twoPackingNum H : ℝ)) / 4) * (domNum G : ℝ)
        + ((2 * (domNum H : ℝ) - (packingNum H : ℝ)) / 8) * (twoPackingNum G : ℝ)
        - (max 0 ((domNum H : ℝ) - (twoPackingNum H : ℝ)) / 4) * (packingNum G : ℝ) := by
      simp only [FBound, x₁, x₂, y₁, y₂]
      have hterm1 : (3 / 4 - (twoPackingNum H : ℝ) / (2 * (domNum H : ℝ)) / 2) *
          ((domNum G : ℝ) * (domNum H : ℝ)) =
          ((3 * (domNum H : ℝ) - (twoPackingNum H : ℝ)) / 4) * (domNum G : ℝ) := by
        field_simp; ring
      have hterm2 : ((twoPackingNum G : ℝ) / (2 * (domNum G : ℝ)) *
          (1 / 2 - (packingNum H : ℝ) / (domNum H : ℝ) / 4)) *
          ((domNum G : ℝ) * (domNum H : ℝ)) =
          ((2 * (domNum H : ℝ) - (packingNum H : ℝ)) / 8) * (twoPackingNum G : ℝ) := by
        field_simp; ring
      have hterm3 : ((packingNum G : ℝ) / (domNum G : ℝ) *
          max 0 (1 / 4 - (twoPackingNum H : ℝ) / (2 * (domNum H : ℝ)) / 2)) *
          ((domNum G : ℝ) * (domNum H : ℝ)) =
          (max 0 ((domNum H : ℝ) - (twoPackingNum H : ℝ)) / 4) * (packingNum G : ℝ) := by
        have h1 : ((packingNum G : ℝ) / (domNum G : ℝ) *
            max 0 (1 / 4 - y₂ / 2)) * ((domNum G : ℝ) * (domNum H : ℝ)) =
            (max 0 (1 / 4 - y₂ / 2) * (domNum H : ℝ)) * (packingNum G : ℝ) := by
          field_simp
        rw [hmax] at h1
        exact h1
      linarith
    linarith
  -- Apply 4D optimization!
  have hopt := four_dim_optimization hx0 hx12 hx21 hy0 hy12 hy21
  have hmul : cOpt * ((domNum G : ℝ) * (domNum H : ℝ)) ≤ (domNum (boxProd G H) : ℝ) := by
    simp only [le_max_iff] at hopt
    rcases hopt with (h | h) | (h | h)
    · exact le_trans (mul_le_mul_of_nonneg_right h (le_of_lt hprod_pos)) hH1
    · exact le_trans (mul_le_mul_of_nonneg_right h (le_of_lt hprod_pos)) hH2
    · exact le_trans (mul_le_mul_of_nonneg_right h (le_of_lt hprod_pos)) hF1
    · exact le_trans (mul_le_mul_of_nonneg_right h (le_of_lt hprod_pos)) hF2
  simpa [cOpt, mul_assoc] using hmul

end VizingBound
