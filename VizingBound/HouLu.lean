module

public import VizingBound.Basic

/-!
# Self-Contained Maximal-Independent-Set Proof of Hou–Lu (2009) & Steiner Corollary 3.3

This module proves entirely from first principles:
1. `hou_lu_bound`: `ρ(G) * γ(H) + γ^{{γ(G) - ρ(G)}}(H) ≤ γ(G □ H)`.
2. `steiner_cor_3_3`: `2 * ρ(G) * γ(H) + ρ^{{2}}(H) * (γ(G) - ρ(G)) ≤ 2 * γ(G □ H)`.
3. `steiner_cor_3_3_real`: Real-valued form ready for the 4D optimization.
-/

@[expose] public section

namespace VizingBound

section MaximalIndep

variable {W : Type*} [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- `I` is an independent set in `H`. -/
def IsIndepSet (I : Finset W) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v

/-- Every subset `B ⊆ V(H)` contains a maximal independent set `I ⊆ B`, which dominates `B`. -/
lemma exists_maximal_indep_subset (B : Finset W) :
    ∃ I : Finset W, I ⊆ B ∧ IsIndepSet H I ∧ Dominates H I B := by
  classical
  let cand : Finset (Finset W) := B.powerset.filter (fun I => IsIndepSet H I)
  have hne : cand.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset B), fun u hu => (Finset.notMem_empty u hu).elim⟩⟩
  rcases Finset.exists_max_image cand Finset.card hne with ⟨I, hI_mem, hI_max⟩
  have hI_sub : I ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hI_mem).1
  have hI_ind : IsIndepSet H I := (Finset.mem_filter.mp hI_mem).2
  refine ⟨I, hI_sub, hI_ind, ?_⟩
  intro h hh
  by_cases hhI : h ∈ I
  · exact ⟨h, hhI, Or.inl rfl⟩
  · by_contra hno
    push Not at hno
    let I' : Finset W := insert h I
    have hI'_sub : I' ⊆ B := Finset.insert_subset hh hI_sub
    have hI'_ind : IsIndepSet H I' := by
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with rfl | huI <;>
      rcases Finset.mem_insert.mp hv with rfl | hvI
      · exact H.loopless.irrefl _ hadj
      · exact (hno v hvI).2 ((H.adj_comm _ _).mp hadj)
      · exact (hno u huI).2 hadj
      · exact hI_ind u huI v hvI hadj
    have hI'_mem : I' ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI'_sub, hI'_ind⟩
    have hle := hI_max I' hI'_mem
    have hcard : I'.card = I.card + 1 := Finset.card_insert_of_notMem hhI
    omega

end MaximalIndep

section HouLuTheorem

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- **Hou–Lu Theorem (2009, self-contained maximal-independent-set proof):**
For all finite simple graphs `G` and `H`,
`ρ(G) * γ(H) + γ^{{γ(G) - ρ(G)}}(H) ≤ γ(G □ H)`. -/
theorem hou_lu_bound :
    packingNum G * domNum H + kDomNum H (domNum G - packingNum G) ≤ domNum (boxProd G H) := by
  classical
  rcases exists_domSet (boxProd G H) with ⟨D, hDcard, hDdom⟩
  rcases exists_maxTwoPacking G with ⟨P, hPpack, hPcard⟩
  -- For each p ∈ P: A(p) = {h | (p, h) ∈ D}, B(p) = V(H) \ N_H[A(p)], I(p) max indep in B(p).
  let Ap : V → Finset W := fun p => Finset.univ.filter (fun h => (p, h) ∈ D)
  let Bp : V → Finset W := fun p =>
    Finset.univ.filter (fun h => ∀ a ∈ Ap p, h ∉ closedNbr H a)
  let Ip : V → Finset W := fun p => Classical.choose (exists_maximal_indep_subset H (Bp p))
  have hIp_spec : ∀ p, Ip p ⊆ Bp p ∧ IsIndepSet H (Ip p) ∧ Dominates H (Ip p) (Bp p) :=
    fun p => Classical.choose_spec (exists_maximal_indep_subset H (Bp p))
  -- Step 1: A(p) ∪ I(p) dominates H, and A(p) ∩ I(p) = ∅
  have hAI_disj : ∀ p, Disjoint (Ap p) (Ip p) := by
    intro p
    rw [Finset.disjoint_left]
    intro h hA hI
    have hB := (hIp_spec p).1 hI
    exact (Finset.mem_filter.mp hB).2 h hA (mem_closedNbr_self H h)
  have hAI_dom : ∀ p, IsDomSet H (Ap p ∪ Ip p) := by
    intro p h _
    by_cases hNA : ∃ a ∈ Ap p, h ∈ closedNbr H a
    · rcases hNA with ⟨a, ha, hha⟩
      exact ⟨a, Finset.mem_union_left _ ha, (mem_closedNbr H).mp hha⟩
    · push Not at hNA
      have hB : h ∈ Bp p := Finset.mem_filter.mpr ⟨Finset.mem_univ h, hNA⟩
      rcases (hIp_spec p).2.2 h hB with ⟨u, hu, hhu⟩
      exact ⟨u, Finset.mem_union_right _ hu, hhu⟩
  -- Step 2: For every h ∈ Bp p, (p, h) must be dominated by some (g', h) ∈ D with g' ∈ openNbr G p
  have hex_witness : ∀ p (h : W), h ∈ Bp p → ∃ g' ∈ openNbr G p, (g', h) ∈ D := by
    intro p h hB
    rcases hDdom (p, h) (Finset.mem_univ _) with ⟨⟨g', h'⟩, hmem, heq | hadj⟩
    · exfalso
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hA : h ∈ Ap p := Finset.mem_filter.mpr ⟨Finset.mem_univ h, hmem⟩
      exact (Finset.mem_filter.mp hB).2 h hA (mem_closedNbr_self H h)
    · rcases hadj with ⟨hg, hh⟩ | ⟨hh, hg⟩
      · dsimp only at hg hh
        rw [hh] at hmem
        exact ⟨g', (mem_openNbr G).mpr ((G.adj_comm _ _).mp hg), hmem⟩
      · exfalso
        dsimp only at hh hg
        rw [hg] at hmem
        have hA : h' ∈ Ap p := Finset.mem_filter.mpr ⟨Finset.mem_univ h', hmem⟩
        have hmem_nbr : h ∈ closedNbr H h' := (mem_closedNbr H).mpr (Or.inr hh)
        exact (Finset.mem_filter.mp hB).2 h' hA hmem_nbr
  let wit : V → W → V := fun p h =>
    if hh : h ∈ Bp p then Classical.choose (hex_witness p h hh) else p
  have hwit_spec : ∀ p h (hh : h ∈ Bp p), wit p h ∈ openNbr G p ∧ (wit p h, h) ∈ D := by
    intro p h hh
    simpa [wit, dif_pos hh] using Classical.choose_spec (hex_witness p h hh)
  -- Step 3: Build pairwise disjoint subsets R(p) ⊆ D ∩ (N_G[p] × V(H)) of size ≥ γ(H)
  let Rp : V → Finset (V × W) := fun p =>
    (Ap p).image (fun h => (p, h)) ∪ (Ip p).image (fun h => (wit p h, h))
  have hRp_sub_D : ∀ p, Rp p ⊆ D := by
    intro p x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨h, hA, rfl⟩
      exact (Finset.mem_filter.mp hA).2
    · rcases Finset.mem_image.mp h2 with ⟨h, hI, rfl⟩
      exact (hwit_spec p h ((hIp_spec p).1 hI)).2
  have hRp_in_nbr : ∀ p x, x ∈ Rp p → x.1 ∈ closedNbr G p := by
    intro p x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨h, _, rfl⟩
      exact mem_closedNbr_self G p
    · rcases Finset.mem_image.mp h2 with ⟨h, hI, rfl⟩
      exact openNbr_subset_closedNbr G p (hwit_spec p h ((hIp_spec p).1 hI)).1
  have hRp_card : ∀ p, domNum H ≤ (Rp p).card := by
    intro p
    have hdisj : Disjoint ((Ap p).image (fun h => (p, h)))
        ((Ip p).image (fun h => (wit p h, h))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨h₁, hA, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨h₂, hI, heq⟩
      have hh : h₂ = h₁ := congrArg Prod.snd heq
      subst hh
      exact Finset.disjoint_left.mp (hAI_disj p) hA hI
    have hc1 : ((Ap p).image (fun h => (p, h))).card = (Ap p).card :=
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hc2 : ((Ip p).image (fun h => (wit p h, h))).card = (Ip p).card :=
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hcu : (Ap p ∪ Ip p).card = (Ap p).card + (Ip p).card :=
      Finset.card_union_of_disjoint (hAI_disj p)
    calc domNum H
        ≤ (Ap p ∪ Ip p).card := domNum_le H (hAI_dom p)
      _ = (Ap p).card + (Ip p).card := hcu
      _ = (Rp p).card := by rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
  have hRp_pw_disj : Set.PairwiseDisjoint (P : Set V) Rp := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := hRp_in_nbr p₁ x hx1
    have h2 := hRp_in_nbr p₂ x hx2
    have hdisj_G := (isTwoPacking_iff_disjoint_closedNbr G P).mp hPpack p₁ hp₁ p₂ hp₂ hne
    exact Finset.disjoint_left.mp hdisj_G h1 h2
  let Rall : Finset (V × W) := P.biUnion Rp
  have hRall_sub : Rall ⊆ D := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨p, _, hxp⟩
    exact hRp_sub_D p hxp
  have hRall_card : packingNum G * domNum H ≤ Rall.card := by
    rw [Finset.card_biUnion hRp_pw_disj, ← hPcard]
    calc P.card * domNum H = ∑ _p ∈ P, domNum H := by simp
      _ ≤ ∑ p ∈ P, (Rp p).card := Finset.sum_le_sum (fun p _ => hRp_card p)
  -- Step 4: D' = D \ Rall, define g(h) = |{g' | (g', h) ∈ D'}|
  let D' : Finset (V × W) := D \ Rall
  let gfn : W → ℕ := fun h => (D'.filter (fun x => x.2 = h)).card
  have hgfn_sum : ∑ h : W, gfn h = D'.card := by
    simpa [gfn] using (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := D')
      (t := (Finset.univ : Finset W)) (fun _ _ => Finset.mem_univ _)).symm
  -- Step 5: Show gfn is a (γ(G) - ρ(G))-dominating function on H!
  have hgfn_dom : IsKDomFn H (domNum G - packingNum G) gfn := by
    intro h
    -- For each p ∈ P, choose single representative q(p) ∈ V(G)
    let qp : V → V := fun p => if h ∈ Ip p then wit p h else p
    let D'h : Finset (V × W) := D'.filter (fun x => x.2 ∈ closedNbr H h)
    let Kh : Finset V := P.image qp ∪ D'h.image Prod.fst
    have hKh_dom : IsDomSet G Kh := by
      intro g _
      rcases hDdom (g, h) (Finset.mem_univ _) with ⟨⟨g', h'⟩, hmem, heq | hadj⟩
      · -- (g, h) ∈ D
        rcases Prod.mk.inj heq with ⟨hg_eq, hh_eq⟩
        rw [← hg_eq, ← hh_eq] at hmem
        by_cases hR : (g, h) ∈ Rall
        · rcases Finset.mem_biUnion.mp hR with ⟨p, hpP, hxp⟩
          refine ⟨qp p, Finset.mem_union_left _ (Finset.mem_image_of_mem qp hpP), ?_⟩
          rcases Finset.mem_union.mp hxp with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨h₀, hA, heq₀⟩
            rcases Prod.mk.inj heq₀ with ⟨hpg, hh0⟩
            rw [hh0] at hA
            have hnotI : h ∉ Ip p := Finset.disjoint_left.mp (hAI_disj p) hA
            left
            simp only [qp, if_neg hnotI]
            exact hpg.symm
          · rcases Finset.mem_image.mp h2 with ⟨h₀, hI, heq₀⟩
            rcases Prod.mk.inj heq₀ with ⟨hwg, hh0⟩
            rw [hh0] at hI
            rw [hh0] at hwg
            left
            simp only [qp, if_pos hI]
            exact hwg.symm
        · have hmem' : (g, h) ∈ D'h :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem, hR⟩, mem_closedNbr_self H h⟩
          exact ⟨g, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(g, h), hmem', rfl⟩), Or.inl rfl⟩
      · rcases hadj with ⟨hg', hh'⟩ | ⟨hh', hg'⟩
        · -- Horizontal neighbor: h' = h, G.Adj g' g
          dsimp only at hg' hh'
          rw [hh'] at hmem
          by_cases hR : (g', h) ∈ Rall
          · rcases Finset.mem_biUnion.mp hR with ⟨p, hpP, hxp⟩
            refine ⟨qp p, Finset.mem_union_left _ (Finset.mem_image_of_mem qp hpP), ?_⟩
            rcases Finset.mem_union.mp hxp with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨h₀, hA, heq₀⟩
              rcases Prod.mk.inj heq₀ with ⟨hpg, hh0⟩
              rw [hh0] at hA
              have hnotI : h ∉ Ip p := Finset.disjoint_left.mp (hAI_disj p) hA
              right
              simp only [qp, if_neg hnotI]
              rw [hpg]
              exact hg'
            · rcases Finset.mem_image.mp h2 with ⟨h₀, hI, heq₀⟩
              rcases Prod.mk.inj heq₀ with ⟨hwg, hh0⟩
              rw [hh0] at hI
              rw [hh0] at hwg
              right
              simp only [qp, if_pos hI]
              rw [hwg]
              exact hg'
          · have hmem' : (g', h) ∈ D'h :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem, hR⟩, mem_closedNbr_self H h⟩
            exact ⟨g', Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(g', h), hmem', rfl⟩), Or.inr hg'⟩
        · -- Vertical neighbor: g' = g, H.Adj h' h
          dsimp only at hh' hg'
          rw [hg'] at hmem
          by_cases hR : (g, h') ∈ Rall
          · rcases Finset.mem_biUnion.mp hR with ⟨p, hpP, hxp⟩
            -- Crucial step: show h ∉ Ip p, so qp p = p, and g ∈ closedNbr G p!
            have hnotI : h ∉ Ip p := by
              intro hhI
              rcases Finset.mem_union.mp hxp with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨h₀, hA, heq₀⟩
                rcases Prod.mk.inj heq₀ with ⟨_, hh0⟩
                rw [hh0] at hA
                have hB := (hIp_spec p).1 hhI
                have hnbr : h ∈ closedNbr H h' := (mem_closedNbr H).mpr (Or.inr hh')
                exact (Finset.mem_filter.mp hB).2 h' hA hnbr
              · rcases Finset.mem_image.mp h2 with ⟨h₀, hI', heq₀⟩
                rcases Prod.mk.inj heq₀ with ⟨_, hh0⟩
                rw [hh0] at hI'
                exact (hIp_spec p).2.1 h' hI' h hhI hh'
            refine ⟨qp p, Finset.mem_union_left _ (Finset.mem_image_of_mem qp hpP), ?_⟩
            have hgp : g ∈ closedNbr G p := hRp_in_nbr p (g, h') hxp
            simpa [qp, hnotI] using (mem_closedNbr G).mp hgp
          · have hh'_nbr : h' ∈ closedNbr H h :=
              (mem_closedNbr H).mpr (Or.inr ((H.adj_comm _ _).mp hh'))
            have hmem' : (g, h') ∈ D'h :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem, hR⟩, hh'_nbr⟩
            exact ⟨g, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(g, h'), hmem', rfl⟩), Or.inl rfl⟩
    have hD'h_card : ∑ h' ∈ closedNbr H h, gfn h' = D'h.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := D'h)
        (t := closedNbr H h) (fun x hx => (Finset.mem_filter.mp hx).2)
      rw [hfib]
      refine Finset.sum_congr rfl (fun h' hh' => ?_)
      dsimp only [gfn]
      congr 1
      ext x
      simp only [D'h, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hh'⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    have hdom_le : domNum G ≤ P.card + D'h.card := by
      calc domNum G
          ≤ Kh.card := domNum_le G hKh_dom
        _ ≤ (P.image qp).card + (D'h.image Prod.fst).card := Finset.card_union_le _ _
        _ ≤ P.card + D'h.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    rw [hD'h_card]
    omega
  -- Step 6: Conclude!
  have hkdom_le : kDomNum H (domNum G - packingNum G) ≤ D'.card := by
    rw [← hgfn_sum]
    exact kDomNum_le H hgfn_dom
  have hsplit : D'.card + Rall.card = D.card := Finset.card_sdiff_add_card_eq_card hRall_sub
  omega

/-- **Steiner Corollary 3.3 (from Hou–Lu + 2-packing LP duality):**
`2 * ρ(G) * γ(H) + ρ^{{2}}(H) * (γ(G) - ρ(G)) ≤ 2 * γ(G □ H)`. -/
theorem steiner_cor_3_3 :
    2 * (packingNum G * domNum H) + twoPackingNum H * (domNum G - packingNum G) ≤
      2 * domNum (boxProd G H) := by
  have h1 := hou_lu_bound G H
  have h2 := kPackingNum_kDomNum_duality H 2 (domNum G - packingNum G)
  have h2' : twoPackingNum H * (domNum G - packingNum G) ≤ 2 * kDomNum H (domNum G - packingNum G) := by
    simpa [Nat.mul_comm] using h2
  omega

/-- Real-valued form of Steiner Corollary 3.3:
`ρ(G) * γ(H) + (ρ^{{2}}(H) / 2) * (γ(G) - ρ(G)) ≤ γ(G □ H)`. -/
theorem steiner_cor_3_3_real :
    (packingNum G : ℝ) * (domNum H : ℝ) +
      ((twoPackingNum H : ℝ) / 2) * ((domNum G : ℝ) - (packingNum G : ℝ)) ≤
      (domNum (boxProd G H) : ℝ) := by
  have hnat := steiner_cor_3_3 G H
  have hle : packingNum G ≤ domNum G := packingNum_le_domNum G
  have hcast : (2 * (packingNum G * domNum H) + twoPackingNum H * (domNum G - packingNum G) : ℕ)
      ≤ (2 * domNum (boxProd G H) : ℕ) := hnat
  have hreal : ((2 * (packingNum G * domNum H) + twoPackingNum H * (domNum G - packingNum G) : ℕ) : ℝ)
      ≤ ((2 * domNum (boxProd G H) : ℕ) : ℝ) := Nat.cast_le.mpr hcast
  push_cast [Nat.cast_sub hle] at hreal
  linarith

end HouLuTheorem

end VizingBound
