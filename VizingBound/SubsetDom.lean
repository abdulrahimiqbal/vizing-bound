import VizingBound.Basic
import Mathlib.Combinatorics.Hall.Finite

/-!
# Self-Contained Subset-Domination Lemmas & König's Theorem

All auxiliary subset-domination inequalities are proved from scratch in Lean 4:
1. `bresar_subsetDom_lemma`: `2 * γ_G(S) ≤ |S| + ρ_G(S)` (5-line greedy peeling).
2. `konig_bipartite_matching`: König's theorem derived in ~35 lines from Mathlib's
   Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`).
3. `steiner_lemma_2_1`: If `|N_G[v] ∩ S| ≤ 2` for all `v`, then `γ_G(S) + ρ_G(S) ≤ ρ^{{2}}(G)`.
4. `steiner_lemma_2_3`: `3 * γ_G(S) ≤ |S| + ρ^{{2}}(G)`.
5. `subsetDom_miracle_lemma`: `6 * γ_G(S) ≤ 2 * |S| + ρ^{{2}}(G) + 3 * ρ_G(S)`.
-/

namespace VizingBound

section Bresar

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Brešar's Subset-Domination Lemma (Greedy Peeling):**
For every finite simple graph `G` and every subset `S ⊆ V(G)`,
`2 * γ_G(S) ≤ |S| + ρ_G(S)`. -/
theorem bresar_subsetDom_lemma (S : Finset V) :
    2 * subsetDomNum G S ≤ S.card + subsetPackingNum G S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hpair : ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ (closedNbr G u ∩ closedNbr G w).Nonempty
    · rcases hpair with ⟨u, hu, w, hw, hne, ⟨d, hd⟩⟩
      rw [Finset.mem_inter, mem_closedNbr_comm, mem_closedNbr, mem_closedNbr_comm,
        mem_closedNbr] at hd
      let S' : Finset V := (S.erase u).erase w
      have hS'_sub : S' ⊆ S := (Finset.erase_subset w _).trans (Finset.erase_subset u S)
      have hw' : w ∈ S.erase u := Finset.mem_erase.mpr ⟨hne.symm, hw⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase u).card := Finset.card_erase_add_one hw'
        have h2 : (S.erase u).card + 1 = S.card := Finset.card_erase_add_one hu
        omega
      have hlt : S'.card < n := by omega
      have hih := ih S'.card hlt S' rfl
      -- Dominating S' plus d dominates S
      rcases exists_subsetDomSet G S' with ⟨D', hD'card, hD'dom⟩
      have hdomS : Dominates G (insert d D') S := by
        intro v hv
        by_cases hvu : v = u
        · subst hvu
          exact ⟨d, Finset.mem_insert_self d D', hd.1⟩
        · by_cases hvw : v = w
          · subst hvw
            exact ⟨d, Finset.mem_insert_self d D', hd.2⟩
          · have hv' : v ∈ S' := Finset.mem_erase.mpr ⟨hvw, Finset.mem_erase.mpr ⟨hvu, hv⟩⟩
            rcases hD'dom v hv' with ⟨x, hx, hxv⟩
            exact ⟨x, Finset.mem_insert_of_mem hx, hxv⟩
      have hdom_le : subsetDomNum G S ≤ subsetDomNum G S' + 1 := by
        calc subsetDomNum G S
            ≤ (insert d D').card := subsetDomNum_le G hdomS
          _ ≤ D'.card + 1 := Finset.card_insert_le d D'
          _ = subsetDomNum G S' + 1 := by rw [hD'card]
      have hpack_le : subsetPackingNum G S' ≤ subsetPackingNum G S :=
        subsetPackingNum_mono G hS'_sub
      omega
    · -- No two distinct vertices of S have overlapping closed neighborhoods: S is a 2-packing!
      push_neg at hpair
      have hP : IsTwoPacking G S := by
        rw [isTwoPacking_iff_disjoint_closedNbr]
        intro u hu w hw hne
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact hpair u hu w hw hne
      have hpack : S.card ≤ subsetPackingNum G S := le_subsetPackingNum G Finset.Subset.rfl hP
      have hdom : subsetDomNum G S ≤ S.card := subsetDomNum_le_card G S
      omega

/-- Corollary of Brešar's lemma: `2 * γ_G(S) ≤ |S| + ρ(G)`. -/
theorem bresar_subsetDom_global (S : Finset V) :
    2 * subsetDomNum G S ≤ S.card + packingNum G :=
  le_trans (bresar_subsetDom_lemma G S)
    (Nat.add_le_add_left (subsetPackingNum_le_packingNum G S) S.card)

end Bresar

section Konig

/-- **König's Theorem (via Mathlib's Hall's Marriage Theorem):**
Given finite sets `A, B` and a bipartite relation `R : α → β → Prop`, there exist a vertex cover
`(CA, CB)` (`CA ⊆ A`, `CB ⊆ B`) and a matching `MA ⊆ A`, `m : α → β` injective on `MA` into `B`
with `R a (m a)` for all `a ∈ MA`, such that `|CA| + |CB| = |MA|`. -/
theorem konig_bipartite_matching {α : Type*} [DecidableEq α]
    (A : Finset α) (B : Finset α) (R : α → α → Prop) [DecidableRel R] :
    ∃ (CA : Finset α) (CB : Finset α) (MA : Finset α) (m : α → α),
      CA ⊆ A ∧ CB ⊆ B ∧
      (∀ a ∈ A, ∀ b ∈ B, R a b → a ∈ CA ∨ b ∈ CB) ∧
      MA ⊆ A ∧ (∀ a ∈ MA, m a ∈ B ∧ R a (m a)) ∧
      Set.InjOn m (MA : Set α) ∧
      CA.card + CB.card = MA.card := by
  classical
  -- Choose a vertex cover (CA, CB) minimizing CA.card + CB.card
  let IsCover (CA : Finset α) (CB : Finset α) : Prop :=
    CA ⊆ A ∧ CB ⊆ B ∧ ∀ a ∈ A, ∀ b ∈ B, R a b → a ∈ CA ∨ b ∈ CB
  let S_cov : Set ℕ := {k : ℕ | ∃ CA CB, IsCover CA CB ∧ CA.card + CB.card = k}
  have hne : S_cov.Nonempty := ⟨A.card + 0, A, ∅, ⟨Finset.Subset.rfl, Finset.empty_subset B,
    fun a ha _ _ _ => Or.inl ha⟩, rfl⟩
  rcases Nat.sInf_mem hne with ⟨CA, CB, ⟨hCA, hCB, hcov⟩, hmin⟩
  have hcover_min : ∀ CA' CB', IsCover CA' CB' → CA.card + CB.card ≤ CA'.card + CB'.card := by
    intro CA' CB' h'
    rw [hmin]
    exact Nat.sInf_le ⟨CA', CB', h', rfl⟩
  -- Step 1: Hall's condition from CA to B \ CB
  let t₁ : {a // a ∈ CA} → Finset α := fun a => (B \ CB).filter (fun b => R a.1 b)
  have hall₁ : ∀ s : Finset {a // a ∈ CA}, s.card ≤ (s.biUnion t₁).card := by
    intro s
    let X : Finset α := s.image Subtype.val
    have hX_sub : X ⊆ CA := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hX_card : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    let N : Finset α := s.biUnion t₁
    have hN_sub : N ⊆ B \ CB := by
      intro b hb
      rcases Finset.mem_biUnion.mp hb with ⟨a, _, hab⟩
      exact (Finset.mem_filter.mp hab).1
    have hdisj_N : Disjoint CB N := by
      rw [Finset.disjoint_left]
      intro b hbCB hbN
      exact (Finset.mem_sdiff.mp (hN_sub hbN)).2 hbCB
    have hcov' : IsCover (CA \ X) (CB ∪ N) := by
      refine ⟨Finset.sdiff_subset.trans hCA, Finset.union_subset hCB (hN_sub.trans Finset.sdiff_subset), ?_⟩
      intro a ha b hb hRab
      by_cases hbCB : b ∈ CB
      · exact Or.inr (Finset.mem_union_left N hbCB)
      · have haCA : a ∈ CA := (hcov a ha b hb hRab).resolve_right hbCB
        by_cases haX : a ∈ X
        · rcases Finset.mem_image.mp haX with ⟨a', ha's, rfl⟩
          refine Or.inr (Finset.mem_union_right CB ?_)
          exact Finset.mem_biUnion.mpr ⟨a', ha's, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hbCB⟩, hRab⟩⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨haCA, haX⟩)
    have hle := hcover_min (CA \ X) (CB ∪ N) hcov'
    have h1 : (CA \ X).card + X.card = CA.card := Finset.card_sdiff_add_card_eq_card hX_sub
    have h2 : (CB ∪ N).card = CB.card + N.card := Finset.card_union_of_disjoint hdisj_N
    omega
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t₁).mp hall₁ with ⟨f₁, hf₁_inj, hf₁_mem⟩
  -- Step 2: Hall's condition from CB to A \ CA
  let t₂ : {b // b ∈ CB} → Finset α := fun b => (A \ CA).filter (fun a => R a b.1)
  have hall₂ : ∀ s : Finset {b // b ∈ CB}, s.card ≤ (s.biUnion t₂).card := by
    intro s
    let Y : Finset α := s.image Subtype.val
    have hY_sub : Y ⊆ CB := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      exact b.2
    have hY_card : Y.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    let N : Finset α := s.biUnion t₂
    have hN_sub : N ⊆ A \ CA := by
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨b, _, hba⟩
      exact (Finset.mem_filter.mp hba).1
    have hdisj_N : Disjoint CA N := by
      rw [Finset.disjoint_left]
      intro a haCA haN
      exact (Finset.mem_sdiff.mp (hN_sub haN)).2 haCA
    have hcov' : IsCover (CA ∪ N) (CB \ Y) := by
      refine ⟨Finset.union_subset hCA (hN_sub.trans Finset.sdiff_subset), Finset.sdiff_subset.trans hCB, ?_⟩
      intro a ha b hb hRab
      by_cases haCA : a ∈ CA
      · exact Or.inl (Finset.mem_union_left N haCA)
      · have hbCB : b ∈ CB := (hcov a ha b hb hRab).resolve_left haCA
        by_cases hbY : b ∈ Y
        · rcases Finset.mem_image.mp hbY with ⟨b', hb's, rfl⟩
          refine Or.inl (Finset.mem_union_right CA ?_)
          exact Finset.mem_biUnion.mpr ⟨b', hb's, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, haCA⟩, hRab⟩⟩
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hbCB, hbY⟩)
    have hle := hcover_min (CA ∪ N) (CB \ Y) hcov'
    have h1 : (CB \ Y).card + Y.card = CB.card := Finset.card_sdiff_add_card_eq_card hY_sub
    have h2 : (CA ∪ N).card = CA.card + N.card := Finset.card_union_of_disjoint hdisj_N
    omega
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t₂).mp hall₂ with ⟨f₂, hf₂_inj, hf₂_mem⟩
  -- Step 3: Glue f₁ : CA → B \ CB and f₂⁻¹ : f₂(CB) → CB into a single matching on CA ∪ f₂(CB)
  let MA₂ : Finset α := Finset.univ.image f₂
  have hMA₂_sub : MA₂ ⊆ A \ CA := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
    exact (Finset.mem_filter.mp (hf₂_mem b)).1
  have hdisj_MA : Disjoint CA MA₂ := by
    rw [Finset.disjoint_left]
    intro a haCA haMA₂
    exact (Finset.mem_sdiff.mp (hMA₂_sub haMA₂)).2 haCA
  have hMA₂_card : MA₂.card = CB.card := by
    rw [Finset.card_image_of_injective _ hf₂_inj]
    simp
  let MA : Finset α := CA ∪ MA₂
  have hMA_sub : MA ⊆ A := Finset.union_subset hCA (hMA₂_sub.trans Finset.sdiff_subset)
  have hMA_card : CA.card + CB.card = MA.card := by
    rw [Finset.card_union_of_disjoint hdisj_MA, hMA₂_card]
  -- Define m : α → α
  let m : α → α := fun a =>
    if ha : a ∈ CA then f₁ ⟨a, ha⟩
    else if h2 : ∃ b : {b // b ∈ CB}, f₂ b = a then (Classical.choose h2).1
    else a
  have hm_prop : ∀ a ∈ MA, m a ∈ B ∧ R a (m a) := by
    intro a ha
    rcases Finset.mem_union.mp ha with haCA | haMA₂
    · have hmem := hf₁_mem ⟨a, haCA⟩
      simp only [m, dif_pos haCA]
      have hfilt := Finset.mem_filter.mp hmem
      exact ⟨(Finset.mem_sdiff.mp hfilt.1).1, hfilt.2⟩
    · have haNotCA : a ∉ CA := Finset.disjoint_right.mp hdisj_MA haMA₂
      have hex : ∃ b : {b // b ∈ CB}, f₂ b = a := by
        rcases Finset.mem_image.mp haMA₂ with ⟨b, _, rfl⟩
        exact ⟨b, rfl⟩
      simp only [m, dif_neg haNotCA, dif_pos hex]
      have hchoose := Classical.choose_spec hex
      have hmem := hf₂_mem (Classical.choose hex)
      have hfilt := Finset.mem_filter.mp hmem
      rw [hchoose] at hfilt
      exact ⟨hCB (Classical.choose hex).2, hfilt.2⟩
  have hm_inj : Set.InjOn m (MA : Set α) := by
    intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_coe] at ha₁ ha₂
    rcases Finset.mem_union.mp ha₁ with h1CA | h1M2 <;>
    rcases Finset.mem_union.mp ha₂ with h2CA | h2M2
    · simp only [m, dif_pos h1CA, dif_pos h2CA] at heq
      exact congrArg Subtype.val (hf₁_inj heq)
    · exfalso
      have h2NotCA : a₂ ∉ CA := Finset.disjoint_right.mp hdisj_MA h2M2
      have hex₂ : ∃ b : {b // b ∈ CB}, f₂ b = a₂ := by
        rcases Finset.mem_image.mp h2M2 with ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
      simp only [m, dif_pos h1CA, dif_neg h2NotCA, dif_pos hex₂] at heq
      have hnotCB : f₁ ⟨a₁, h1CA⟩ ∉ CB :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hf₁_mem ⟨a₁, h1CA⟩)).1).2
      rw [heq] at hnotCB
      exact hnotCB (Classical.choose hex₂).2
    · exfalso
      have h1NotCA : a₁ ∉ CA := Finset.disjoint_right.mp hdisj_MA h1M2
      have hex₁ : ∃ b : {b // b ∈ CB}, f₂ b = a₁ := by
        rcases Finset.mem_image.mp h1M2 with ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
      simp only [m, dif_neg h1NotCA, dif_pos hex₁, dif_pos h2CA] at heq
      have hnotCB : f₁ ⟨a₂, h2CA⟩ ∉ CB :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hf₁_mem ⟨a₂, h2CA⟩)).1).2
      rw [← heq] at hnotCB
      exact hnotCB (Classical.choose hex₁).2
    · have h1NotCA : a₁ ∉ CA := Finset.disjoint_right.mp hdisj_MA h1M2
      have h2NotCA : a₂ ∉ CA := Finset.disjoint_right.mp hdisj_MA h2M2
      have hex₁ : ∃ b : {b // b ∈ CB}, f₂ b = a₁ := by
        rcases Finset.mem_image.mp h1M2 with ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
      have hex₂ : ∃ b : {b // b ∈ CB}, f₂ b = a₂ := by
        rcases Finset.mem_image.mp h2M2 with ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
      simp only [m, dif_neg h1NotCA, dif_pos hex₁, dif_neg h2NotCA, dif_pos hex₂] at heq
      have hb_eq : Classical.choose hex₁ = Classical.choose hex₂ := Subtype.ext heq
      rw [← Classical.choose_spec hex₁, ← Classical.choose_spec hex₂, hb_eq]
  exact ⟨CA, CB, MA, m, hCA, hCB, hcov, hMA_sub, hm_prop, hm_inj, hMA_card⟩

end Konig

section Steiner

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Steiner's Lemma 2.1:**
If `|N_G[v] ∩ S| ≤ 2` for every `v ∈ V(G)`, then `γ_G(S) + ρ_G(S) ≤ ρ^{{2}}(G)`. -/
theorem steiner_lemma_2_1 (S : Finset V)
    (hdeg : ∀ v : V, (closedNbr G v ∩ S).card ≤ 2) :
    subsetDomNum G S + subsetPackingNum G S ≤ twoPackingNum G := by
  classical
  rcases exists_subsetPacking G S with ⟨P, hPS, hPpack, hPcard⟩
  let A : Finset V := S \ P
  let R : V → V → Prop := fun a b => (closedNbr G a ∩ closedNbr G b).Nonempty
  rcases konig_bipartite_matching A P R with
    ⟨CA, CB, MA, m, hCA, hCB, hcov, hMA_sub, hm_prop, hm_inj, hMA_card⟩
  -- 1. Show γ_G(S) ≤ |S| - |MA|
  let MB : Finset V := MA.image m
  have hMB_sub : MB ⊆ P := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact (hm_prop a ha).1
  have hdisj_AB : Disjoint MA MB :=
    Finset.disjoint_of_subset hMA_sub hMB_sub Finset.sdiff_disjoint
  have hMB_card : MB.card = MA.card := Finset.card_image_of_injOn hm_inj
  have hMAB_sub : MA ∪ MB ⊆ S :=
    Finset.union_subset (hMA_sub.trans Finset.sdiff_subset) (hMB_sub.trans hPS)
  have hMAB_card : (MA ∪ MB).card = 2 * MA.card := by
    rw [Finset.card_union_of_disjoint hdisj_AB, hMB_card]; omega
  -- Pick a common neighbor d(a) ∈ N_G[a] ∩ N_G[m(a)] for each a ∈ MA
  let d : V → V := fun a =>
    if h : a ∈ MA then Classical.choose (hm_prop a h).2 else a
  have hd_spec : ∀ a ∈ MA, d a ∈ closedNbr G a ∧ d a ∈ closedNbr G (m a) := by
    intro a ha
    have hmem := Classical.choose_spec (hm_prop a ha).2
    simpa [d, dif_pos ha] using Finset.mem_inter.mp hmem
  let D : Finset V := (S \ (MA ∪ MB)) ∪ MA.image d
  have hD_dom : Dominates G D S := by
    intro s hs
    by_cases hsM : s ∈ MA ∪ MB
    · rcases Finset.mem_union.mp hsM with hsA | hsB
      · refine ⟨d s, Finset.mem_union_right _ (Finset.mem_image_of_mem d hsA), ?_⟩
        exact (mem_closedNbr G).mp ((mem_closedNbr_comm G).mp (hd_spec s hsA).1)
      · rcases Finset.mem_image.mp hsB with ⟨a, ha, rfl⟩
        refine ⟨d a, Finset.mem_union_right _ (Finset.mem_image_of_mem d ha), ?_⟩
        exact (mem_closedNbr G).mp ((mem_closedNbr_comm G).mp (hd_spec a ha).2)
    · exact ⟨s, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs, hsM⟩), Or.inl rfl⟩
  have hdom_le : subsetDomNum G S + MA.card ≤ S.card := by
    have h1 : subsetDomNum G S ≤ D.card := subsetDomNum_le G hD_dom
    have h2 : D.card ≤ (S \ (MA ∪ MB)).card + (MA.image d).card := Finset.card_union_le _ _
    have h3 : (MA.image d).card ≤ MA.card := Finset.card_image_le
    have h4 : (S \ (MA ∪ MB)).card + (MA ∪ MB).card = S.card :=
      Finset.card_sdiff_add_card_eq_card hMAB_sub
    omega
  -- 2. Define I = S \ (CA ∪ CB) and weight function f = 1_P + 1_I
  have hdisj_C : Disjoint CA CB := Finset.disjoint_of_subset hCA hCB Finset.sdiff_disjoint
  have hCAB_sub : CA ∪ CB ⊆ S :=
    Finset.union_subset (hCA.trans Finset.sdiff_subset) (hCB.trans hPS)
  let I : Finset V := S \ (CA ∪ CB)
  have hI_card : I.card + MA.card = S.card := by
    have h1 : I.card + (CA ∪ CB).card = S.card := Finset.card_sdiff_add_card_eq_card hCAB_sub
    have h2 : (CA ∪ CB).card = CA.card + CB.card := Finset.card_union_of_disjoint hdisj_C
    omega
  let f : V → ℕ := fun x => (if x ∈ P then 1 else 0) + (if x ∈ I then 1 else 0)
  have hf_sum : ∑ x : V, f x = P.card + I.card := by
    simp [f, Finset.sum_add_distrib]
  have hf_pack : IsKPackingFn G 2 f := by
    intro v
    have hsumv : ∑ u ∈ closedNbr G v, f u =
        (closedNbr G v ∩ P).card + (closedNbr G v ∩ I).card := by
      simp [f, Finset.sum_add_distrib, Finset.sum_ite, Finset.filter_mem_eq_inter]
    rw [hsumv]
    have hP1 : (closedNbr G v ∩ P).card ≤ 1 :=
      (isTwoPacking_iff_closedNbr_inter_card_le_one G P).mp hPpack v
    have hI_sub_S : closedNbr G v ∩ I ⊆ closedNbr G v ∩ S :=
      Finset.inter_subset_inter_left Finset.sdiff_subset
    have hI2 : (closedNbr G v ∩ I).card ≤ 2 :=
      le_trans (Finset.card_le_card hI_sub_S) (hdeg v)
    by_cases hP0 : (closedNbr G v ∩ P).card = 0
    · omega
    · -- There is a unique p ∈ closedNbr G v ∩ P
      have hPne : (closedNbr G v ∩ P).Nonempty := Finset.card_pos.mp (by omega)
      rcases hPne with ⟨p, hp⟩
      rw [Finset.mem_inter] at hp
      have hpS : p ∈ closedNbr G v ∩ S := Finset.mem_inter.mpr ⟨hp.1, hPS hp.2⟩
      by_cases hpI : p ∈ I
      · -- Show closedNbr G v ∩ I ⊆ {p}
        have hsub : closedNbr G v ∩ I ⊆ {p} := by
          intro q hq
          rw [Finset.mem_singleton]
          by_contra hqp
          rw [Finset.mem_inter] at hq
          by_cases hqP : q ∈ P
          · have hq_inter : q ∈ closedNbr G v ∩ P := Finset.mem_inter.mpr ⟨hq.1, hqP⟩
            have hp_inter : p ∈ closedNbr G v ∩ P := Finset.mem_inter.mpr hp
            exact hqp (Finset.card_le_one.mp hP1 q hq_inter p hp_inter)
          · -- q ∈ I \ P ⊆ A and p ∈ I ∩ P, and v ∈ N[q] ∩ N[p], contradicting vertex cover!
            have hqS : q ∈ S := (Finset.mem_sdiff.mp hq.2).1
            have hqA : q ∈ A := Finset.mem_sdiff.mpr ⟨hqS, hqP⟩
            have hRqp : R q p := ⟨v, Finset.mem_inter.mpr
              ⟨(mem_closedNbr_comm G).mp hq.1, (mem_closedNbr_comm G).mp hp.1⟩⟩
            rcases hcov q hqA p hp.2 hRqp with hqCA | hpCB
            · exact (Finset.mem_sdiff.mp hq.2).2 (Finset.mem_union_left CB hqCA)
            · exact (Finset.mem_sdiff.mp hpI).2 (Finset.mem_union_right CA hpCB)
        have hI1 : (closedNbr G v ∩ I).card ≤ 1 := by
          simpa using Finset.card_le_card hsub
        omega
      · -- p ∈ (closedNbr G v ∩ S) \ (closedNbr G v ∩ I), so |N[v] ∩ I| ≤ |N[v] ∩ S| - 1 ≤ 1
        have hsub : closedNbr G v ∩ I ⊆ (closedNbr G v ∩ S).erase p := by
          intro q hq
          refine Finset.mem_erase.mpr ⟨?_, hI_sub_S hq⟩
          rintro rfl
          exact hpI (Finset.mem_inter.mp hq).2
        have hI1 : (closedNbr G v ∩ I).card ≤ 1 := by
          have h1 := Finset.card_le_card hsub
          have h2 : ((closedNbr G v ∩ S).erase p).card + 1 = (closedNbr G v ∩ S).card :=
            Finset.card_erase_add_one hpS
          have h3 := hdeg v
          omega
        omega
  have hle2 : P.card + I.card ≤ twoPackingNum G := by
    rw [← hf_sum]
    exact le_kPackingNum G hf_pack
  omega

/-- **Steiner's Lemma 2.3:**
For every finite simple graph `G` and every subset `S ⊆ V(G)`,
`3 * γ_G(S) ≤ |S| + ρ^{{2}}(G)`. -/
theorem steiner_lemma_2_3 (S : Finset V) :
    3 * subsetDomNum G S ≤ S.card + twoPackingNum G := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h3 : ∃ v : V, 3 ≤ (closedNbr G v ∩ S).card
    · rcases h3 with ⟨v, hv⟩
      let S' : Finset V := S \ closedNbr G v
      have hinter : (S ∩ closedNbr G v).card = (closedNbr G v ∩ S).card := by
        rw [Finset.inter_comm]
      have hcard' : S'.card + (closedNbr G v ∩ S).card = S.card := by
        rw [← hinter]
        exact Finset.card_sdiff_add_card_inter S (closedNbr G v)
      have hlt : S'.card < n := by omega
      have hih := ih S'.card hlt S' rfl
      rcases exists_subsetDomSet G S' with ⟨D', hD'card, hD'dom⟩
      have hdomS : Dominates G (insert v D') S := by
        intro u hu
        by_cases huv : u ∈ closedNbr G v
        · exact ⟨v, Finset.mem_insert_self v D', (mem_closedNbr G).mp huv⟩
        · have hu' : u ∈ S' := Finset.mem_sdiff.mpr ⟨hu, huv⟩
          rcases hD'dom u hu' with ⟨x, hx, hxu⟩
          exact ⟨x, Finset.mem_insert_of_mem hx, hxu⟩
      have hdom_le : subsetDomNum G S ≤ subsetDomNum G S' + 1 := by
        calc subsetDomNum G S
            ≤ (insert v D').card := subsetDomNum_le G hdomS
          _ ≤ D'.card + 1 := Finset.card_insert_le v D'
          _ = subsetDomNum G S' + 1 := by rw [hD'card]
      omega
    · push_neg at h3
      have hdeg : ∀ v : V, (closedNbr G v ∩ S).card ≤ 2 := fun v => by have := h3 v; omega
      have h1 := steiner_lemma_2_1 G S hdeg
      have h2 := bresar_subsetDom_lemma G S
      omega

/-- **3-Line Miracle Subset-Domination Lemma:**
For every finite simple graph `G` and every subset `S ⊆ V(G)`,
`6 * γ_G(S) ≤ 2 * |S| + ρ^{{2}}(G) + 3 * ρ_G(S)` (and hence `≤ 2 * |S| + ρ^{{2}}(G) + 3 * ρ(G)`). -/
theorem subsetDom_miracle_lemma (S : Finset V) :
    6 * subsetDomNum G S ≤ 2 * S.card + twoPackingNum G + 3 * subsetPackingNum G S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h3 : ∃ v : V, 3 ≤ (closedNbr G v ∩ S).card
    · rcases h3 with ⟨v, hv⟩
      let S' : Finset V := S \ closedNbr G v
      have hinter : (S ∩ closedNbr G v).card = (closedNbr G v ∩ S).card := by
        rw [Finset.inter_comm]
      have hcard' : S'.card + (closedNbr G v ∩ S).card = S.card := by
        rw [← hinter]
        exact Finset.card_sdiff_add_card_inter S (closedNbr G v)
      have hlt : S'.card < n := by omega
      have hih := ih S'.card hlt S' rfl
      rcases exists_subsetDomSet G S' with ⟨D', hD'card, hD'dom⟩
      have hdomS : Dominates G (insert v D') S := by
        intro u hu
        by_cases huv : u ∈ closedNbr G v
        · exact ⟨v, Finset.mem_insert_self v D', (mem_closedNbr G).mp huv⟩
        · have hu' : u ∈ S' := Finset.mem_sdiff.mpr ⟨hu, huv⟩
          rcases hD'dom u hu' with ⟨x, hx, hxu⟩
          exact ⟨x, Finset.mem_insert_of_mem hx, hxu⟩
      have hdom_le : subsetDomNum G S ≤ subsetDomNum G S' + 1 := by
        calc subsetDomNum G S
            ≤ (insert v D').card := subsetDomNum_le G hdomS
          _ ≤ D'.card + 1 := Finset.card_insert_le v D'
          _ = subsetDomNum G S' + 1 := by rw [hD'card]
      have hpack_le : subsetPackingNum G S' ≤ subsetPackingNum G S :=
        subsetPackingNum_mono G Finset.sdiff_subset
      omega
    · push_neg at h3
      have hdeg : ∀ v : V, (closedNbr G v ∩ S).card ≤ 2 := fun v => by have := h3 v; omega
      -- Since |N[v] ∩ S| ≤ 2 everywhere, 1_S is a 2-packing function, so |S| ≤ ρ^{{2}}(G)!
      let f : V → ℕ := fun u => if u ∈ S then 1 else 0
      have hf : IsKPackingFn G 2 f := by
        intro v
        have hsum : ∑ u ∈ closedNbr G v, f u = (closedNbr G v ∩ S).card := by
          simp [f, Finset.sum_ite, Finset.filter_mem_eq_inter]
        rw [hsum]
        exact hdeg v
      have hS_le : S.card ≤ twoPackingNum G := by
        have htot : ∑ u : V, f u = S.card := by simp [f]
        rw [← htot]
        exact le_kPackingNum G hf
      have hbr := bresar_subsetDom_lemma G S
      omega

end Steiner

end VizingBound
