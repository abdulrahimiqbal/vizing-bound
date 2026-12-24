module

public import VizingBound.SubsetDom

/-!
# Theorem A: Asymmetric Randomized Two-Packing Decomposition Bound

This module proves **Theorem A** with ZERO measure theory or probability theory — using
pure finite averaging over `ω : {e // e ∈ E_set} → Bool`:
```
γ(G □ H) ≥ ((3γ(G) - ρ^{{2}}(G)) / 4) * γ(H)
          + ((2γ(G) - ρ(G)) / 8) * ρ^{{2}}(H)
          - (max(0, γ(G) - ρ^{{2}}(G)) / 4) * ρ(H).
```

Structure:
1. Per-vertex inequalities `(1)`, `(2)`, `(3)` for every `h ∈ V(H)`.
2. Leftover inequality `(4)` for an arbitrary subset `I ⊆ V(H)`.
3. Structural decomposition of a maximum `2`-packing function `f : V(H) → {0, 1, 2}` into
   `P₂`, `P₁_iso`, and vertex-disjoint edges `E_set` paired by an involution `τ`.
4. Pure `ℕ` finite averaging of the scaled functional `8 * Φ(I(ω))` across all 11 vertex types
   using pointwise, 1-bit flip, and 2-bit flip involution arguments.
5. Exact algebraic cancellation yielding **Theorem A**.
-/

@[expose] public section

namespace VizingBound

section LayerCounts

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Number of vertices of `D` in the `G`-layer `V(G) × {h}`. -/
def layerCount (D : Finset (V × W)) (h : W) : ℕ :=
  (Finset.univ.filter (fun g : V => (g, h) ∈ D)).card

/-- Number of vertices of `D` in `V(G) × N_H(h)`. -/
def nbrCount (H : SimpleGraph W) [DecidableRel H.Adj] (D : Finset (V × W)) (h : W) : ℕ :=
  ∑ u ∈ openNbr H h, layerCount D u

/-- Sum of layer counts over `V(H)` equals `|D|`. -/
lemma sum_layerCount_eq_card (D : Finset (V × W)) :
    ∑ h : W, layerCount D h = D.card := by
  have hfib := (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := D)
    (t := (Finset.univ : Finset W)) (fun _ _ => Finset.mem_univ _)).symm
  rw [← hfib]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  refine Finset.card_bij (fun g _ => (g, h)) ?_ ?_ ?_
  · intro g hg
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).2, rfl⟩
  · intro g₁ _ g₂ _ heq
    exact congrArg Prod.fst heq
  · intro ⟨g, h'⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨hD, rfl⟩
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hD⟩, rfl⟩

/-- Double-counting swap for summing `nbrCount` over a subset `S ⊆ V(H)`. -/
lemma sum_nbrCount_eq_sum_inter (D : Finset (V × W)) (S : Finset W) :
    ∑ h ∈ S, nbrCount H D h = ∑ x : W, (openNbr H x ∩ S).card * layerCount D x := by
  have hL : ∀ h ∈ S, nbrCount H D h = ∑ x : W, if x ∈ openNbr H h then layerCount D x else 0 := by
    intro h _
    rw [nbrCount, ← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hterm : ∀ h ∈ S, (if x ∈ openNbr H h then layerCount D x else 0) =
      if h ∈ openNbr H x then layerCount D x else 0 := by
    intro h _
    simp [mem_openNbr, H.adj_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul]
  congr 1
  congr 1
  rw [Finset.inter_comm]
  ext h
  simp [Finset.mem_inter]

/-- Vertices of `G` vertically dominated at layer `h` from `N_H(h)`. -/
private def vertDomAt (D : Finset (V × W)) (h : W) : Finset V :=
  Finset.univ.filter (fun g : V => ∃ u ∈ openNbr H h, (g, u) ∈ D)

private lemma card_vertDomAt_le (D : Finset (V × W)) (h : W) :
    (vertDomAt H D h).card ≤ nbrCount H D h := by
  have hsub : vertDomAt H D h ⊆ (openNbr H h).biUnion (fun u => Finset.univ.filter (fun g => (g, u) ∈ D)) := by
    intro g hg
    rcases (Finset.mem_filter.mp hg).2 with ⟨u, hu, hgu⟩
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgu⟩⟩
  calc (vertDomAt H D h).card
      ≤ ((openNbr H h).biUnion (fun u => Finset.univ.filter (fun g => (g, u) ∈ D))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ openNbr H h, (Finset.univ.filter (fun g => (g, u) ∈ D)).card :=
        Finset.card_biUnion_le
    _ = nbrCount H D h := rfl

private lemma dom_compl_vertDomAt_le {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (h : W) :
    subsetDomNum G (Finset.univ \ vertDomAt H D h) ≤ layerCount D h := by
  let Dh : Finset V := Finset.univ.filter (fun g => (g, h) ∈ D)
  have hdom : Dominates G Dh (Finset.univ \ vertDomAt H D h) := by
    intro g hg
    have hgnot : g ∉ vertDomAt H D h := (Finset.mem_sdiff.mp hg).2
    rcases hD (g, h) (Finset.mem_univ _) with ⟨⟨g', h'⟩, hmem, heq | hadj⟩
    · rcases Prod.mk.inj heq with ⟨hg_eq, hh_eq⟩
      rw [← hg_eq, ← hh_eq] at hmem
      exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hmem⟩, Or.inl rfl⟩
    · rcases hadj with ⟨hg', hh'⟩ | ⟨hh', hg'⟩
      · dsimp only at hg' hh'
        rw [hh'] at hmem
        exact ⟨g', Finset.mem_filter.mpr ⟨Finset.mem_univ g', hmem⟩, Or.inr hg'⟩
      · exfalso
        dsimp only at hh' hg'
        rw [hg'] at hmem
        exact hgnot (Finset.mem_filter.mpr ⟨Finset.mem_univ g,
          ⟨h', (mem_openNbr H).mpr ((H.adj_comm _ _).mp hh'), hmem⟩⟩)
  exact subsetDomNum_le G hdom

/-- **Per-Vertex Inequality (1):** `γ(G) ≤ a_h + b_h`. -/
theorem per_vertex_ineq_1 {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (h : W) :
    domNum G ≤ layerCount D h + nbrCount H D h := by
  have h1 := domNum_le_subsetDomNum_add_compl G (vertDomAt H D h)
  have h2 := dom_compl_vertDomAt_le G H hD h
  have h3 : subsetDomNum G (vertDomAt H D h) ≤ (vertDomAt H D h).card :=
    subsetDomNum_le_card G _
  have h4 := card_vertDomAt_le H D h
  omega

/-- **Per-Vertex Inequality (2):** `2γ(G) ≤ 2a_h + b_h + ρ(G)`. -/
theorem per_vertex_ineq_2 {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (h : W) :
    2 * domNum G ≤ 2 * layerCount D h + nbrCount H D h + packingNum G := by
  have h1 := domNum_le_subsetDomNum_add_compl G (vertDomAt H D h)
  have h2 := dom_compl_vertDomAt_le G H hD h
  have h3 := bresar_subsetDom_global G (vertDomAt H D h)
  have h4 := card_vertDomAt_le H D h
  omega

/-- **Per-Vertex Inequality (3):** `3γ(G) ≤ 3a_h + b_h + ρ^{{2}}(G)`. -/
theorem per_vertex_ineq_3 {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (h : W) :
    3 * domNum G ≤ 3 * layerCount D h + nbrCount H D h + twoPackingNum G := by
  have h1 := domNum_le_subsetDomNum_add_compl G (vertDomAt H D h)
  have h2 := dom_compl_vertDomAt_le G H hD h
  have h3 := steiner_lemma_2_3 G (vertDomAt H D h)
  have h4 := card_vertDomAt_le H D h
  omega

end LayerCounts

section Leftover

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Boundary set `B(I) = N_H[I] \ I`. -/
def BSet (I : Finset W) : Finset W :=
  Finset.univ.filter (fun v => v ∉ I ∧ ∃ h ∈ I, H.Adj v h)

/-- Leftover set `W(I) = V(H) \ N_H[I]`. -/
def WSet (I : Finset W) : Finset W :=
  Finset.univ.filter (fun v => v ∉ I ∧ ∀ h ∈ I, ¬ H.Adj v h)

/-- Total vertices of `D` above `B(I)`. -/
def bCount (D : Finset (V × W)) (I : Finset W) : ℕ :=
  ∑ v ∈ BSet H I, layerCount D v

/-- Total vertices of `D` above `W(I)`. -/
def wCount (D : Finset (V × W)) (I : Finset W) : ℕ :=
  ∑ v ∈ WSet H I, layerCount D v

lemma BSet_disjoint_WSet (I : Finset W) : Disjoint (BSet H I) (WSet H I) := by
  rw [Finset.disjoint_left]
  intro v hvB hvW
  rcases (Finset.mem_filter.mp hvB).2.2 with ⟨h, hhI, hadj⟩
  exact (Finset.mem_filter.mp hvW).2.2 h hhI hadj

lemma BSet_union_WSet (I : Finset W) : BSet H I ∪ WSet H I = Finset.univ \ I := by
  ext v
  simp only [BSet, WSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  by_cases hv : v ∈ I <;> by_cases hex : ∃ h ∈ I, H.Adj v h <;> simp_all

lemma bCount_add_wCount (D : Finset (V × W)) (I : Finset W) :
    bCount H D I + wCount H D I = ∑ v ∈ Finset.univ \ I, layerCount D v := by
  rw [bCount, wCount, ← Finset.sum_union (BSet_disjoint_WSet H I), BSet_union_WSet]

lemma domNum_le_card_add_subsetDomNum_WSet (I : Finset W) :
    domNum H ≤ I.card + subsetDomNum H (WSet H I) := by
  rcases exists_subsetDomSet H (WSet H I) with ⟨Q, hQcard, hQdom⟩
  have hdom : IsDomSet H (I ∪ Q) := by
    intro v _
    by_cases hvI : v ∈ I
    · exact ⟨v, Finset.mem_union_left Q hvI, Or.inl rfl⟩
    · by_cases hex : ∃ h ∈ I, H.Adj v h
      · rcases hex with ⟨h, hhI, hadj⟩
        exact ⟨h, Finset.mem_union_left Q hhI, Or.inr ((H.adj_comm _ _).mp hadj)⟩
      · push Not at hex
        have hvW : v ∈ WSet H I := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvI, hex⟩
        rcases hQdom v hvW with ⟨q, hqQ, hqv⟩
        exact ⟨q, Finset.mem_union_right I hqQ, hqv⟩
  calc domNum H
      ≤ (I ∪ Q).card := domNum_le H hdom
    _ ≤ I.card + Q.card := Finset.card_union_le I Q
    _ = I.card + subsetDomNum H (WSet H I) := by rw [hQcard]

/-- **Leftover Inequality (4) for an arbitrary subset `I ⊆ V(H)`:**
`3 * s(I) * γ(G) ≤ 4 * w(I) + b(I) + s(I) * ρ^{{2}}(G)`, i.e.,
`(4/3) w(I) + (1/3) b(I) ≥ s(I) * (γ(G) - ρ^{{2}}(G)/3)`. -/
theorem leftover_ineq_4 {D : Finset (V × W)} (hD : IsDomSet (boxProd G H) D) (I : Finset W) :
    3 * (subsetDomNum H (WSet H I) * domNum G) ≤
      4 * wCount H D I + bCount H D I + subsetDomNum H (WSet H I) * twoPackingNum G := by
  classical
  rcases exists_subsetDomSet H (WSet H I) with ⟨Q, hQcard, hQdom⟩
  -- Assign each u ∈ W(I) to a dominating vertex assign(u) ∈ Q
  let assign : W → W := fun u =>
    if hu : u ∈ WSet H I then Classical.choose (hQdom u hu) else u
  have hassign_spec : ∀ u (hu : u ∈ WSet H I),
      assign u ∈ Q ∧ (u = assign u ∨ H.Adj (assign u) u) := by
    intro u hu
    simpa [assign, dif_pos hu] using Classical.choose_spec (hQdom u hu)
  -- Partition W(I) into parts π(q) ⊆ N_H[q] ∩ W(I) for q ∈ Q
  let π : W → Finset W := fun q => (WSet H I).filter (fun u => assign u = q)
  have hπ_disj : Set.PairwiseDisjoint (Q : Set W) π := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hπ_union : Q.biUnion π = WSet H I := by
    ext u
    simp only [π, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, huW, _⟩; exact huW
    · intro huW
      exact ⟨assign u, (hassign_spec u huW).1, huW, rfl⟩
  -- Layer slices D_q and vertically dominated cells L_q
  let Dq : W → Finset (V × W) := fun q => D.filter (fun x => x.2 ∈ π q)
  let Lq : W → Finset V := fun q =>
    Finset.univ.filter (fun g : V => ∀ u ∈ π q, ∃ h' : W, h' ∉ π q ∧ H.Adj u h' ∧ (g, h') ∈ D)
  -- 1. ∑_{q ∈ Q} |D_q| = w(I)
  have hsum_Dq : ∑ q ∈ Q, (Dq q).card = wCount H D I := by
    have hDq_sum : ∀ q ∈ Q, (Dq q).card = ∑ u ∈ π q, layerCount D u := by
      intro q _
      have hfib := (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Dq q)
        (t := π q) (fun x hx => (Finset.mem_filter.mp hx).2)).symm
      rw [← hfib]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro ⟨g, u'⟩ hx
        rcases Finset.mem_filter.mp hx with ⟨hxDq, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, (Finset.mem_filter.mp hxDq).1⟩
      · intro ⟨g₁, u₁⟩ hx₁ ⟨g₂, u₂⟩ hx₂ heq
        have h1 : u₁ = u := (Finset.mem_filter.mp hx₁).2
        have h2 : u₂ = u := (Finset.mem_filter.mp hx₂).2
        exact Prod.ext heq (h1.trans h2.symm)
      · intro g hg
        exact ⟨(g, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).2, hu⟩, rfl⟩, rfl⟩
    rw [Finset.sum_congr rfl hDq_sum, ← Finset.sum_biUnion hπ_disj, hπ_union]
    rfl
  -- 2. For each q ∈ Q, γ_G(V(G) \ L_q) ≤ |D_q|
  have hhor : ∀ q ∈ Q, subsetDomNum G (Finset.univ \ Lq q) ≤ (Dq q).card := by
    intro q _
    have hdom : Dominates G ((Dq q).image Prod.fst) (Finset.univ \ Lq q) := by
      intro g hg
      have hgnot : g ∉ Lq q := (Finset.mem_sdiff.mp hg).2
      simp only [Lq, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_exists,
        not_and] at hgnot
      rcases hgnot with ⟨u, huπ, hno⟩
      rcases hD (g, u) (Finset.mem_univ _) with ⟨⟨g', h'⟩, hmem, heq | hadj⟩
      · rcases Prod.mk.inj heq with ⟨hg_eq, hu_eq⟩
        rw [← hg_eq, ← hu_eq] at hmem
        have hxDq : (g, u) ∈ Dq q := Finset.mem_filter.mpr ⟨hmem, huπ⟩
        exact ⟨g, Finset.mem_image.mpr ⟨(g, u), hxDq, rfl⟩, Or.inl rfl⟩
      · rcases hadj with ⟨hg', hh'⟩ | ⟨hh', hg'⟩
        · dsimp only at hg' hh'
          rw [hh'] at hmem
          have hxDq : (g', u) ∈ Dq q := Finset.mem_filter.mpr ⟨hmem, huπ⟩
          exact ⟨g', Finset.mem_image.mpr ⟨(g', u), hxDq, rfl⟩, Or.inr hg'⟩
        · dsimp only at hh' hg'
          rw [hg'] at hmem
          have hh'π : h' ∈ π q := by
            by_contra hnot
            exact hno h' hnot ((H.adj_comm _ _).mp hh') hmem
          have hxDq : (g, h') ∈ Dq q := Finset.mem_filter.mpr ⟨hmem, hh'π⟩
          exact ⟨g, Finset.mem_image.mpr ⟨(g, h'), hxDq, rfl⟩, Or.inl rfl⟩
    calc subsetDomNum G (Finset.univ \ Lq q)
        ≤ ((Dq q).image Prod.fst).card := subsetDomNum_le G hdom
      _ ≤ (Dq q).card := Finset.card_image_le
  -- 3. ∑_{q ∈ Q} |L_q| ≤ b(I) + w(I)
  have hsum_Lq : ∑ q ∈ Q, (Lq q).card ≤ bCount H D I + wCount H D I := by
    have hswap : ∑ q ∈ Q, (Lq q).card =
        ∑ g : V, (Q.filter (fun q => g ∈ Lq q)).card := by
      have h1 : ∀ q ∈ Q, (Lq q).card = ∑ g : V, if g ∈ Lq q then 1 else 0 := by
        intro q _; simp
      have h2 : ∀ g : V, (Q.filter (fun q => g ∈ Lq q)).card =
          ∑ q ∈ Q, if g ∈ Lq q then 1 else 0 := by
        intro g; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun g _ => (h2 g).symm)
    rw [hswap, bCount_add_wCount]
    have hRHS_swap : ∑ v ∈ Finset.univ \ I, layerCount D v =
        ∑ g : V, ((Finset.univ \ I).filter (fun h' => (g, h') ∈ D)).card := by
      have h1 : ∀ v ∈ Finset.univ \ I, layerCount D v = ∑ g : V, if (g, v) ∈ D then 1 else 0 := by
        intro v _; simp [layerCount]
      have h2 : ∀ g : V, ((Finset.univ \ I).filter (fun h' => (g, h') ∈ D)).card =
          ∑ v ∈ Finset.univ \ I, if (g, v) ∈ D then 1 else 0 := by
        intro g; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun g _ => (h2 g).symm)
    rw [hRHS_swap]
    refine Finset.sum_le_sum (fun g _ => ?_)
    -- Fix g: Y_g = X_g ∪ {q ∈ Q | g ∉ L_q} dominates W(I)
    let Xg : Finset W := (Finset.univ \ I).filter (fun h' => (g, h') ∈ D)
    let Yg : Finset W := Xg ∪ Q.filter (fun q => g ∉ Lq q)
    have hYg_dom : Dominates H Yg (WSet H I) := by
      intro u huW
      let q := assign u
      have hqQ : q ∈ Q := (hassign_spec u huW).1
      have hqu : u = q ∨ H.Adj q u := (hassign_spec u huW).2
      have huπ : u ∈ π q := Finset.mem_filter.mpr ⟨huW, rfl⟩
      by_cases hgL : g ∈ Lq q
      · rcases (Finset.mem_filter.mp hgL).2 u huπ with ⟨h', _, hadj, hmem⟩
        have hh'notI : h' ∉ I := fun hh'I => (Finset.mem_filter.mp huW).2.2 h' hh'I hadj
        have hh'X : h' ∈ Xg :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ h', hh'notI⟩, hmem⟩
        exact ⟨h', Finset.mem_union_left _ hh'X, Or.inr ((H.adj_comm _ _).mp hadj)⟩
      · exact ⟨q, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqQ, hgL⟩), hqu⟩
    have hle1 : Q.card ≤ Yg.card := by
      rw [hQcard]
      exact subsetDomNum_le H hYg_dom
    have hle2 : Yg.card ≤ Xg.card + (Q.filter (fun q => g ∉ Lq q)).card :=
      Finset.card_union_le _ _
    have hsplit : (Q.filter (fun q => g ∈ Lq q)).card + (Q.filter (fun q => g ∉ Lq q)).card = Q.card :=
      Finset.card_filter_add_card_filter_not (fun q => g ∈ Lq q)
    change (Q.filter (fun q => g ∈ Lq q)).card ≤ Xg.card
    omega
  -- 4. Combine with Steiner's Lemma 2.3 on each q ∈ Q and sum over Q!
  have hper_q : ∀ q ∈ Q, 3 * domNum G ≤ 3 * (Dq q).card + (Lq q).card + twoPackingNum G := by
    intro q hq
    have h1 := domNum_le_subsetDomNum_add_compl G (Lq q)
    have h2 := hhor q hq
    have h3 := steiner_lemma_2_3 G (Lq q)
    omega
  have hsum_all := Finset.sum_le_sum hper_q
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  rw [hQcard, hsum_Dq] at hsum_all
  have hmul : subsetDomNum H (WSet H I) * (3 * domNum G) =
      3 * (subsetDomNum H (WSet H I) * domNum G) := by ring
  rw [hmul] at hsum_all
  omega

end Leftover

section FiniteAveragingHelpers

/-- Pointwise bound on a finite sum over `Ω`. -/
private lemma sum_le_of_pointwise {Ω : Type*} [Fintype Ω] (g : Ω → ℕ) (B : ℕ)
    (h : ∀ ω, g ω ≤ B) : ∑ ω : Ω, g ω ≤ B * Fintype.card Ω := by
  calc ∑ ω : Ω, g ω ≤ ∑ _ω : Ω, B := Finset.sum_le_sum (fun ω _ => h ω)
    _ = Fintype.card Ω * B := by simp
    _ = B * Fintype.card Ω := Nat.mul_comm _ _

/-- Bit-flip equivalence on `α → Bool` at a single coordinate `e`. -/
private def flipEquiv {α : Type*} [DecidableEq α] (e : α) : (α → Bool) ≃ (α → Bool) where
  toFun ω := Function.update ω e (!ω e)
  invFun ω := Function.update ω e (!ω e)
  left_inv ω := by
    funext x
    by_cases hx : x = e
    · subst hx; simp
    · simp [Function.update, hx]
  right_inv ω := by
    funext x
    by_cases hx : x = e
    · subst hx; simp
    · simp [Function.update, hx]

/-- 1-bit flip averaging bound: if `g ω + g (flip e ω) ≤ 2 * B` everywhere, then
`∑ ω, g ω ≤ B * |Ω|`. -/
private lemma sum_le_of_flip1 {α : Type*} [Fintype α] [DecidableEq α]
    (g : (α → Bool) → ℕ) (e : α) (B : ℕ)
    (h : ∀ ω, g ω + g (Function.update ω e (!ω e)) ≤ 2 * B) :
    ∑ ω : (α → Bool), g ω ≤ B * Fintype.card (α → Bool) := by
  have hcomp : ∑ ω : (α → Bool), g (Function.update ω e (!ω e)) = ∑ ω : (α → Bool), g ω :=
    Equiv.sum_comp (flipEquiv e) g
  have hsum : 2 * ∑ ω : (α → Bool), g ω ≤ (2 * B) * Fintype.card (α → Bool) := by
    calc 2 * ∑ ω : (α → Bool), g ω
        = (∑ ω, g ω) + (∑ ω, g (Function.update ω e (!ω e))) := by rw [hcomp]; omega
      _ = ∑ ω, (g ω + g (Function.update ω e (!ω e))) := (Finset.sum_add_distrib).symm
      _ ≤ (2 * B) * Fintype.card (α → Bool) := sum_le_of_pointwise _ (2 * B) h
  rw [mul_assoc] at hsum
  omega

/-- 2-bit flip averaging bound: if the 4-flip sum at distinct `e₁ ≠ e₂` is `≤ 4 * B` everywhere,
then `∑ ω, g ω ≤ B * |Ω|`. -/
private lemma sum_le_of_flip2 {α : Type*} [Fintype α] [DecidableEq α]
    (g : (α → Bool) → ℕ) (e₁ e₂ : α) (hne : e₁ ≠ e₂) (B : ℕ)
    (h : ∀ ω, g ω + g (Function.update ω e₁ (!ω e₁))
            + g (Function.update ω e₂ (!ω e₂))
            + g (Function.update (Function.update ω e₁ (!ω e₁)) e₂ (!ω e₂)) ≤ 4 * B) :
    ∑ ω : (α → Bool), g ω ≤ B * Fintype.card (α → Bool) := by
  have hc1 : ∑ ω, g (Function.update ω e₁ (!ω e₁)) = ∑ ω, g ω :=
    Equiv.sum_comp (flipEquiv e₁) g
  have hc2 : ∑ ω, g (Function.update ω e₂ (!ω e₂)) = ∑ ω, g ω :=
    Equiv.sum_comp (flipEquiv e₂) g
  have hc12 : ∑ ω, g (Function.update (Function.update ω e₁ (!ω e₁)) e₂ (!ω e₂)) = ∑ ω, g ω := by
    have hcomp := Equiv.sum_comp ((flipEquiv e₁).trans (flipEquiv e₂)) g
    simpa [flipEquiv, Function.update_of_ne hne.symm] using hcomp
  have hsum : 4 * ∑ ω : (α → Bool), g ω ≤ (4 * B) * Fintype.card (α → Bool) := by
    calc 4 * ∑ ω, g ω
        = (∑ ω, g ω) + (∑ ω, g (Function.update ω e₁ (!ω e₁)))
          + (∑ ω, g (Function.update ω e₂ (!ω e₂)))
          + (∑ ω, g (Function.update (Function.update ω e₁ (!ω e₁)) e₂ (!ω e₂))) := by
            rw [hc1, hc2, hc12]; omega
      _ = ∑ ω, (g ω + g (Function.update ω e₁ (!ω e₁))
          + g (Function.update ω e₂ (!ω e₂))
          + g (Function.update (Function.update ω e₁ (!ω e₁)) e₂ (!ω e₂))) := by
            simp only [Finset.sum_add_distrib]
      _ ≤ (4 * B) * Fintype.card (α → Bool) := sum_le_of_pointwise _ (4 * B) h
  rw [mul_assoc] at hsum
  omega

end FiniteAveragingHelpers

section TheoremA

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- **Theorem A (Asymmetric Randomized Two-Packing Decomposition Bound):**
For ALL finite simple graphs `G` and `H`:
```
γ(G □ H) ≥ ((3γ(G) - ρ^{{2}}(G)) / 4) * γ(H)
          + ((2γ(G) - ρ(G)) / 8) * ρ^{{2}}(H)
          - (max(0, γ(G) - ρ^{{2}}(G)) / 4) * ρ(H).
``` -/
theorem theorem_A_asymmetric_bound :
    ((3 * (domNum G : ℝ) - (twoPackingNum G : ℝ)) / 4) * (domNum H : ℝ)
      + ((2 * (domNum G : ℝ) - (packingNum G : ℝ)) / 8) * (twoPackingNum H : ℝ)
      - (max 0 ((domNum G : ℝ) - (twoPackingNum G : ℝ)) / 4) * (packingNum H : ℝ)
      ≤ (domNum (boxProd G H) : ℝ) := by
  classical
  rcases exists_domSet (boxProd G H) with ⟨D, hDcard, hDdom⟩
  rcases exists_kPackingFn H 2 with ⟨f, hf_pack, hf_sum⟩
  -- =========================================================================
  -- Step 1: Structural decomposition of f into P2, P1_iso, and matched pairs
  -- =========================================================================
  have hf_le2 : ∀ v : W, f v ≤ 2 := fun v => isKPackingFn_le_self H hf_pack v
  let P2 : Finset W := Finset.univ.filter (fun v => f v = 2)
  let P1 : Finset W := Finset.univ.filter (fun v => f v = 1)
  have hP2_P1_disj : Disjoint P2 P1 := by
    rw [Finset.disjoint_left]
    intro v h2 h1
    have := (Finset.mem_filter.mp h2).2
    have := (Finset.mem_filter.mp h1).2
    omega
  -- Total weight identity: ρ^{{2}}(H) = 2 * |P2| + |P1|
  have hf_decomp_sum : twoPackingNum H = 2 * P2.card + P1.card := by
    rw [twoPackingNum, ← hf_sum]
    have hval : ∀ v : W, f v = (if v ∈ P2 then 2 else 0) + (if v ∈ P1 then 1 else 0) := by
      intro v
      have hle := hf_le2 v
      simp only [P2, P1, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    calc ∑ v : W, f v
        = ∑ v : W, ((if v ∈ P2 then 2 else 0) + (if v ∈ P1 then 1 else 0)) :=
          Finset.sum_congr rfl (fun v _ => hval v)
      _ = 2 * P2.card + P1.card := by
          simp [Finset.sum_add_distrib, Nat.mul_comm]
  -- Closed-neighborhood weight sum formula:
  -- f(N_H[x]) = f(x) + 2*|N_H(x) ∩ P2| + |N_H(x) ∩ P1| ≤ 2
  have hf_nbr_bound : ∀ x : W,
      f x + 2 * (openNbr H x ∩ P2).card + (openNbr H x ∩ P1).card ≤ 2 := by
    intro x
    have hfx := hf_pack x
    rw [closedNbr_eq_insert_openNbr, Finset.sum_insert (not_mem_openNbr_self H x)] at hfx
    have hopen : ∑ u ∈ openNbr H x, f u =
        2 * (openNbr H x ∩ P2).card + (openNbr H x ∩ P1).card := by
      have hval : ∀ u ∈ openNbr H x,
          f u = (if u ∈ P2 then 2 else 0) + (if u ∈ P1 then 1 else 0) := by
        intro u _
        have hle := hf_le2 u
        simp only [P2, P1, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
      simp [Finset.filter_mem_eq_inter, Nat.mul_comm]
    omega
  -- P2 is a 2-packing of H, so |P2| ≤ ρ(H)
  have hP2_card_le : P2.card ≤ packingNum H := by
    apply card_le_packingNum_of_isTwoPacking H
    rw [isTwoPacking_iff_closedNbr_inter_card_le_one]
    intro v
    have hfv := hf_pack v
    have hge : 2 * (closedNbr H v ∩ P2).card ≤ ∑ u ∈ closedNbr H v, f u := by
      calc 2 * (closedNbr H v ∩ P2).card
          = ∑ u ∈ closedNbr H v ∩ P2, f u := by
            have h2 : ∀ u ∈ closedNbr H v ∩ P2, f u = 2 :=
              fun u hu => (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
            rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ u ∈ closedNbr H v, f u :=
            Finset.sum_le_sum_of_subset Finset.inter_subset_left
    omega
  -- Split P1 into P1_iso and P1_pair
  let P1_iso : Finset W := P1.filter (fun v => (openNbr H v ∩ P1).card = 0)
  let P1_pair : Finset W := P1 \ P1_iso
  have hP1_iso_sub : P1_iso ⊆ P1 := Finset.filter_subset _ _
  have hP1_pair_sub : P1_pair ⊆ P1 := Finset.sdiff_subset
  have hP1_disj : Disjoint P1_iso P1_pair := Finset.disjoint_sdiff
  have hP1_union : P1_iso ∪ P1_pair = P1 := Finset.union_sdiff_of_subset hP1_iso_sub
  -- Every v ∈ P1 has |N_H(v) ∩ P1| ≤ 1
  have hP1_deg_le1 : ∀ v ∈ P1, (openNbr H v ∩ P1).card ≤ 1 := by
    intro v hv
    have h1 := hf_nbr_bound v
    have hfv : f v = 1 := (Finset.mem_filter.mp hv).2
    omega
  -- Every v ∈ P1_pair has a UNIQUE neighbor τ(v) ∈ P1, which also lies in P1_pair!
  have hpair_uniq : ∀ v ∈ P1_pair, (openNbr H v ∩ P1).card = 1 := by
    intro v hv
    have hv1 : v ∈ P1 := hP1_pair_sub hv
    have hle := hP1_deg_le1 v hv1
    have hne0 : (openNbr H v ∩ P1).card ≠ 0 := by
      intro h0
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hv1, h0⟩)
    omega
  have hex_partner : ∀ v (hv : v ∈ P1_pair), ∃ u, u ∈ openNbr H v ∩ P1 := by
    intro v hv
    exact Finset.card_pos.mp (by rw [hpair_uniq v hv]; omega)
  let τ : W → W := fun v =>
    if hv : v ∈ P1_pair then Classical.choose (hex_partner v hv) else v
  have hτ_mem : ∀ v ∈ P1_pair, τ v ∈ openNbr H v ∩ P1 := by
    intro v hv
    simpa [τ, dif_pos hv] using Classical.choose_spec (hex_partner v hv)
  have hτ_adj : ∀ v ∈ P1_pair, H.Adj v (τ v) :=
    fun v hv => (mem_openNbr H).mp (Finset.mem_inter.mp (hτ_mem v hv)).1
  have hτ_ne : ∀ v ∈ P1_pair, τ v ≠ v := by
    intro v hv heq
    have hadj := hτ_adj v hv
    rw [heq] at hadj
    exact H.loopless.irrefl v hadj
  have hτ_in_pair : ∀ v ∈ P1_pair, τ v ∈ P1_pair := by
    intro v hv
    have hu1 : τ v ∈ P1 := (Finset.mem_inter.mp (hτ_mem v hv)).2
    have hvin : v ∈ openNbr H (τ v) ∩ P1 :=
      Finset.mem_inter.mpr ⟨(mem_openNbr H).mpr ((H.adj_comm _ _).mp (hτ_adj v hv)), hP1_pair_sub hv⟩
    have hpos : 0 < (openNbr H (τ v) ∩ P1).card := Finset.card_pos.mpr ⟨v, hvin⟩
    exact Finset.mem_sdiff.mpr ⟨hu1, fun hiso => by
      have := (Finset.mem_filter.mp hiso).2; omega⟩
  have hτ_uniq : ∀ v ∈ P1_pair, ∀ u ∈ P1, H.Adj v u → u = τ v := by
    intro v hv u hu hadj
    have h1 : u ∈ openNbr H v ∩ P1 := Finset.mem_inter.mpr ⟨(mem_openNbr H).mpr hadj, hu⟩
    have h2 : τ v ∈ openNbr H v ∩ P1 := hτ_mem v hv
    have hcard : (openNbr H v ∩ P1).card ≤ 1 := by rw [hpair_uniq v hv]
    exact Finset.card_le_one.mp hcard u h1 (τ v) h2
  have hτ_invol : ∀ v ∈ P1_pair, τ (τ v) = v := by
    intro v hv
    exact (hτ_uniq (τ v) (hτ_in_pair v hv) v (hP1_pair_sub hv) ((H.adj_comm _ _).mp (hτ_adj v hv))).symm
  -- Orient each matched edge using ord : W ≃ Fin (card W)
  let ord : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let E_set : Finset W := P1_pair.filter (fun v => ord v < ord (τ v))
  have hE_sub : E_set ⊆ P1_pair := Finset.filter_subset _ _
  have hE_disj_img : Disjoint E_set (E_set.image τ) := by
    rw [Finset.disjoint_left]
    intro v hvE hvImg
    rcases Finset.mem_image.mp hvImg with ⟨u, huE, rfl⟩
    have hu_pair := hE_sub huE
    have h1 : ord u < ord (τ u) := (Finset.mem_filter.mp huE).2
    have h2 : ord (τ u) < ord (τ (τ u)) := (Finset.mem_filter.mp hvE).2
    rw [hτ_invol u hu_pair] at h2
    exact lt_asymm h1 h2
  have hE_union : E_set ∪ E_set.image τ = P1_pair := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hvE | hvImg
      · exact hE_sub hvE
      · rcases Finset.mem_image.mp hvImg with ⟨u, huE, rfl⟩
        exact hτ_in_pair u (hE_sub huE)
    · intro hv
      rcases lt_trichotomy (ord v) (ord (τ v)) with hlt | heq | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hlt⟩)
      · exact (hτ_ne v hv (ord.injective heq.symm)).elim
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨τ v, ?_, hτ_invol v hv⟩)
        refine Finset.mem_filter.mpr ⟨hτ_in_pair v hv, ?_⟩
        rw [hτ_invol v hv]
        exact hgt
  have hE_img_card : (E_set.image τ).card = E_set.card := by
    apply Finset.card_image_of_injOn
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : τ (τ u₁) = τ (τ u₂) := congrArg τ heq
    rw [hτ_invol u₁ (hE_sub hu₁), hτ_invol u₂ (hE_sub hu₂)] at h1
    exact h1
  have hP1_pair_card : P1_pair.card = 2 * E_set.card := by
    rw [← hE_union, Finset.card_union_of_disjoint hE_disj_img, hE_img_card]; omega
  have hP1_card_decomp : P1.card = P1_iso.card + 2 * E_set.card := by
    rw [← hP1_union, Finset.card_union_of_disjoint hP1_disj, hP1_pair_card]
  have hf_full_decomp : twoPackingNum H = 2 * P2.card + P1_iso.card + 2 * E_set.card := by
    omega
  -- Canonical edge representative & orientation bit for every v ∈ P1_pair
  let edgeOf : W → W := fun v => if ord v < ord (τ v) then v else τ v
  let wantBit : W → Bool := fun v => decide (ord v < ord (τ v))
  have hedgeOf_mem : ∀ v ∈ P1_pair, edgeOf v ∈ E_set := by
    intro v hv
    simp only [edgeOf]
    split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨hv, hlt⟩
    · refine Finset.mem_filter.mpr ⟨hτ_in_pair v hv, ?_⟩
      rw [hτ_invol v hv]
      rcases lt_trichotomy (ord v) (ord (τ v)) with h1 | h2 | h3
      · exact (hlt h1).elim
      · exact (hτ_ne v hv (ord.injective h2.symm)).elim
      · exact h3
  have hedgeOf_τ : ∀ v ∈ P1_pair, edgeOf (τ v) = edgeOf v := by
    intro v hv
    simp only [edgeOf, hτ_invol v hv]
    by_cases h1 : ord (τ v) < ord v <;> by_cases h2 : ord v < ord (τ v) <;>
      simp only [h1, h2, ↓reduceIte]
    · exact (lt_asymm h1 h2).elim
    · rcases lt_trichotomy (ord v) (ord (τ v)) with ha | hb | hc
      · exact (h2 ha).elim
      · exact (hτ_ne v hv (ord.injective hb.symm)).elim
      · exact (h1 hc).elim
  have hwantBit_τ : ∀ v ∈ P1_pair, wantBit (τ v) = !(wantBit v) := by
    intro v hv
    simp only [wantBit, hτ_invol v hv]
    rcases lt_trichotomy (ord v) (ord (τ v)) with hlt | heq | hgt
    · have hnot : ¬ (ord (τ v) < ord v) := lt_asymm hlt
      simp [hlt, hnot]
    · exact (hτ_ne v hv (ord.injective heq.symm)).elim
    · have hnot : ¬ (ord v < ord (τ v)) := lt_asymm hgt
      simp [hgt, hnot]
  have hedgeOf_eq_iff : ∀ u ∈ P1_pair, ∀ v ∈ P1_pair,
      edgeOf u = edgeOf v ↔ u = v ∨ u = τ v := by
    intro u hu v hv
    constructor
    · intro heq
      simp only [edgeOf] at heq
      by_cases h1 : ord u < ord (τ u) <;> by_cases h2 : ord v < ord (τ v) <;>
        simp only [h1, h2, ↓reduceIte] at heq
      · exact Or.inl heq
      · exact Or.inr heq
      · exact Or.inr (by rw [← heq, hτ_invol u hu])
      · have := congrArg τ heq
        rw [hτ_invol u hu, hτ_invol v hv] at this
        exact Or.inl this
    · rintro (rfl | rfl)
      · rfl
      · exact hedgeOf_τ v hv
  -- =========================================================================
  -- Step 2: Random choice Ω := {e // e ∈ E_set} → Bool, R(ω), I(ω), Phi8(ω)
  -- =========================================================================
  let Ω := {e : W // e ∈ E_set} → Bool
  let pick : Ω → {e : W // e ∈ E_set} → W := fun ω e => if ω e then e.1 else τ e.1
  have hpick_mem_pair : ∀ (ω : Ω) (e : {e : W // e ∈ E_set}), pick ω e ∈ P1_pair := by
    intro ω e
    simp only [pick]
    split_ifs
    · exact hE_sub e.2
    · exact hτ_in_pair e.1 (hE_sub e.2)
  have hpick_edgeOf : ∀ (ω : Ω) (e : {e : W // e ∈ E_set}), edgeOf (pick ω e) = e.1 := by
    intro ω e
    have hlt : ord e.1 < ord (τ e.1) := (Finset.mem_filter.mp e.2).2
    simp only [pick]
    split_ifs
    · simp [edgeOf, hlt]
    · rw [hedgeOf_τ e.1 (hE_sub e.2)]
      simp [edgeOf, hlt]
  have hpick_inj : ∀ ω : Ω, Function.Injective (pick ω) := by
    intro ω e₁ e₂ heq
    have := congrArg edgeOf heq
    rw [hpick_edgeOf, hpick_edgeOf] at this
    exact Subtype.ext this
  let Rset : Ω → Finset W := fun ω => Finset.univ.image (pick ω)
  have hRset_sub_pair : ∀ ω : Ω, Rset ω ⊆ P1_pair := by
    intro ω x hx
    rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
    exact hpick_mem_pair ω e
  have hRset_card : ∀ ω : Ω, (Rset ω).card = E_set.card := by
    intro ω
    rw [Finset.card_image_of_injective _ (hpick_inj ω)]
    simp
  -- Key characterization: for v ∈ P1_pair, v ∈ Rset ω ↔ ω ⟨edgeOf v, _⟩ = wantBit v!
  have hmem_Rset_iff : ∀ (ω : Ω) (v : W) (hv : v ∈ P1_pair),
      v ∈ Rset ω ↔ ω ⟨edgeOf v, hedgeOf_mem v hv⟩ = wantBit v := by
    intro ω v hv
    let ev : {e : W // e ∈ E_set} := ⟨edgeOf v, hedgeOf_mem v hv⟩
    constructor
    · intro hvR
      rcases Finset.mem_image.mp hvR with ⟨e, _, heq⟩
      have he_eq : e = ev := by
        apply Subtype.ext
        rw [← hpick_edgeOf ω e, heq]
      subst he_eq
      cases hbit : ω ev
      · simp only [pick, hbit, Bool.false_eq_true, ↓reduceIte, ev, edgeOf, wantBit] at heq ⊢
        by_cases hlt : ord v < ord (τ v)
        · simp only [hlt, ↓reduceIte] at heq
          exact (hτ_ne v hv heq).elim
        · simp [hlt]
      · simp only [pick, hbit, ↓reduceIte, ev, edgeOf, wantBit] at heq ⊢
        by_cases hlt : ord v < ord (τ v)
        · simp [hlt]
        · simp only [hlt, ↓reduceIte] at heq
          exact (hτ_ne v hv heq).elim
    · intro hbit
      refine Finset.mem_image.mpr ⟨ev, Finset.mem_univ ev, ?_⟩
      simp only [pick, ev, edgeOf, wantBit] at hbit ⊢
      by_cases hlt : ord v < ord (τ v)
      · simp only [hlt, decide_true, ↓reduceIte] at hbit ⊢
        simp [hbit]
      · simp only [hlt, decide_false, ↓reduceIte] at hbit ⊢
        simp [hbit, hτ_invol v hv]
  let Iset : Ω → Finset W := fun ω => (P2 ∪ P1_iso) ∪ Rset ω
  have hP2_disj_iso : Disjoint P2 P1_iso :=
    hP2_P1_disj.mono_right hP1_iso_sub
  have hP2iso_disj_R : ∀ ω : Ω, Disjoint (P2 ∪ P1_iso) (Rset ω) := by
    intro ω
    rw [Finset.disjoint_union_left]
    exact ⟨hP2_P1_disj.mono_right ((hRset_sub_pair ω).trans hP1_pair_sub),
           hP1_disj.mono_right (hRset_sub_pair ω)⟩
  have hIset_card : ∀ ω : Ω, (Iset ω).card = P2.card + P1_iso.card + E_set.card := by
    intro ω
    rw [Finset.card_union_of_disjoint (hP2iso_disj_R ω),
        Finset.card_union_of_disjoint hP2_disj_iso, hRset_card ω]
  -- Scaled integer functional Phi8(ω) = 8 * Φ(I(ω))
  let Phi8 : Ω → ℕ := fun ω =>
    (∑ h ∈ P2, (8 * layerCount D h + 6 * nbrCount H D h))
    + (∑ h ∈ P1_iso, (8 * layerCount D h + 3 * nbrCount H D h))
    + (∑ h ∈ Rset ω, (10 * layerCount D h + 4 * nbrCount H D h))
    + 8 * wCount H D (Iset ω) + 2 * bCount H D (Iset ω)
  let coeff8 : Ω → W → ℕ := fun ω x =>
    (if x ∈ P2 then 8 else 0) + 6 * (openNbr H x ∩ P2).card
    + (if x ∈ P1_iso then 8 else 0) + 3 * (openNbr H x ∩ P1_iso).card
    + (if x ∈ Rset ω then 10 else 0) + 4 * (openNbr H x ∩ Rset ω).card
    + (if x ∈ WSet H (Iset ω) then 8 else 0) + (if x ∈ BSet H (Iset ω) then 2 else 0)
  have hPhi8_eq : ∀ ω : Ω, Phi8 ω = ∑ x : W, coeff8 ω x * layerCount D x := by
    intro ω
    have hsum_ind : ∀ (S : Finset W) (c : ℕ),
        ∑ h ∈ S, c * layerCount D h = ∑ x : W, (if x ∈ S then c else 0) * layerCount D x := by
      intro S c
      have hfilt : Finset.univ.filter (fun x => x ∈ S) = S := by ext x; simp
      calc ∑ h ∈ S, c * layerCount D h
          = ∑ h ∈ Finset.univ.filter (fun x => x ∈ S), c * layerCount D h := by rw [hfilt]
        _ = ∑ x : W, if x ∈ S then c * layerCount D x else 0 := Finset.sum_filter _ _
        _ = ∑ x : W, (if x ∈ S then c else 0) * layerCount D x :=
            Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
    have hsum_nbr : ∀ (S : Finset W) (c : ℕ),
        ∑ h ∈ S, c * nbrCount H D h = ∑ x : W, (c * (openNbr H x ∩ S).card) * layerCount D x := by
      intro S c
      rw [← Finset.mul_sum, sum_nbrCount_eq_sum_inter H D S, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    have hsum_w : 8 * wCount H D (Iset ω) =
        ∑ x : W, (if x ∈ WSet H (Iset ω) then 8 else 0) * layerCount D x := by
      rw [wCount, Finset.mul_sum]
      exact hsum_ind (WSet H (Iset ω)) 8
    have hsum_b : 2 * bCount H D (Iset ω) =
        ∑ x : W, (if x ∈ BSet H (Iset ω) then 2 else 0) * layerCount D x := by
      rw [bCount, Finset.mul_sum]
      exact hsum_ind (BSet H (Iset ω)) 2
    simp only [Phi8, Finset.sum_add_distrib, hsum_ind, hsum_nbr, hsum_w, hsum_b]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [coeff8]
    ring
  -- =========================================================================
  -- Step 3: Verify ∑_ω coeff8(ω, x) ≤ 8 * |Ω| for ALL 11 vertex types!
  -- =========================================================================
  have hsum_coeff8 : ∀ x : W, ∑ ω : Ω, coeff8 ω x ≤ 8 * Fintype.card Ω := by
    intro x
    have hx_nbr := hf_nbr_bound x
    have hx_P1_split : (openNbr H x ∩ P1).card =
        (openNbr H x ∩ P1_iso).card + (openNbr H x ∩ P1_pair).card := by
      rw [← hP1_union, Finset.inter_union_distrib_left,
          Finset.card_union_of_disjoint (hP1_disj.mono Finset.inter_subset_right
            Finset.inter_subset_right)]
    -- Helper: neighbors of x in Rset ω are a subset of openNbr H x ∩ P1_pair
    have hR_inter_sub : ∀ ω : Ω, openNbr H x ∩ Rset ω ⊆ openNbr H x ∩ P1_pair :=
      fun ω => Finset.inter_subset_inter_left (hRset_sub_pair ω)
    -- Case split on whether x ∈ P2, x ∈ P1_iso, x ∈ P1_pair, or x ∉ P2 ∪ P1
    by_cases hxP2 : x ∈ P2
    · -- TYPE 1: x ∈ P2 (pointwise coeff8 = 8)
      apply sum_le_of_pointwise
      intro ω
      have hfx : f x = 2 := (Finset.mem_filter.mp hxP2).2
      have h0_P2 : (openNbr H x ∩ P2).card = 0 := by omega
      have h0_iso : (openNbr H x ∩ P1_iso).card = 0 := by omega
      have h0_pair : (openNbr H x ∩ P1_pair).card = 0 := by omega
      have h0_R : (openNbr H x ∩ Rset ω).card = 0 :=
        Nat.eq_zero_of_le_zero (h0_pair ▸ Finset.card_le_card (hR_inter_sub ω))
      have hxI : x ∈ Iset ω := Finset.mem_union_left _ (Finset.mem_union_left _ hxP2)
      have hxnotIso : x ∉ P1_iso := Finset.disjoint_left.mp hP2_disj_iso hxP2
      have hxnotR : x ∉ Rset ω := fun h => Finset.disjoint_left.mp (hP2iso_disj_R ω)
        (Finset.mem_union_left _ hxP2) h
      have hxnotW : x ∉ WSet H (Iset ω) := fun h => (Finset.mem_filter.mp h).2.1 hxI
      have hxnotB : x ∉ BSet H (Iset ω) := fun h => (Finset.mem_filter.mp h).2.1 hxI
      simp [coeff8, hxP2, h0_P2, hxnotIso, h0_iso, hxnotR, h0_R, hxnotW, hxnotB]
    · by_cases hxIso : x ∈ P1_iso
      · -- TYPE 3: x ∈ P1_iso (pointwise coeff8 = 8)
        apply sum_le_of_pointwise
        intro ω
        have hxP1 : x ∈ P1 := hP1_iso_sub hxIso
        have hfx : f x = 1 := (Finset.mem_filter.mp hxP1).2
        have h0_P1 : (openNbr H x ∩ P1).card = 0 := (Finset.mem_filter.mp hxIso).2
        have h0_P2 : (openNbr H x ∩ P2).card = 0 := by omega
        have h0_iso : (openNbr H x ∩ P1_iso).card = 0 := by omega
        have h0_pair : (openNbr H x ∩ P1_pair).card = 0 := by omega
        have h0_R : (openNbr H x ∩ Rset ω).card = 0 :=
          Nat.eq_zero_of_le_zero (h0_pair ▸ Finset.card_le_card (hR_inter_sub ω))
        have hxI : x ∈ Iset ω := Finset.mem_union_left _ (Finset.mem_union_right _ hxIso)
        have hxnotR : x ∉ Rset ω := fun h => Finset.disjoint_left.mp (hP2iso_disj_R ω)
          (Finset.mem_union_right _ hxIso) h
        have hxnotW : x ∉ WSet H (Iset ω) := fun h => (Finset.mem_filter.mp h).2.1 hxI
        have hxnotB : x ∉ BSet H (Iset ω) := fun h => (Finset.mem_filter.mp h).2.1 hxI
        simp [coeff8, hxP2, h0_P2, hxIso, h0_iso, hxnotR, h0_R, hxnotW, hxnotB]
      · by_cases hxPair : x ∈ P1_pair
        · -- TYPE 4: x ∈ P1_pair (1-bit flip at edgeOf x: 10 + 6 = 16!)
          let ex : {e : W // e ∈ E_set} := ⟨edgeOf x, hedgeOf_mem x hxPair⟩
          apply sum_le_of_flip1 (coeff8 · x) ex 8
          intro ω
          have hfx : f x = 1 := (Finset.mem_filter.mp (hP1_pair_sub hxPair)).2
          have h0_P2 : (openNbr H x ∩ P2).card = 0 := by omega
          have hτx_pair : τ x ∈ P1_pair := hτ_in_pair x hxPair
          have hτx_in : τ x ∈ openNbr H x ∩ P1_pair :=
            Finset.mem_inter.mpr ⟨(mem_openNbr H).mpr (hτ_adj x hxPair), hτx_pair⟩
          have h1_pair : (openNbr H x ∩ P1_pair).card = 1 := by
            have hpos : 1 ≤ (openNbr H x ∩ P1_pair).card := Finset.card_pos.mpr ⟨τ x, hτx_in⟩
            omega
          have h0_iso : (openNbr H x ∩ P1_iso).card = 0 := by omega
          have hnbr_eq : openNbr H x ∩ P1_pair = {τ x} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨hτx_in, fun u hu =>
              hτ_uniq x hxPair u (hP1_pair_sub (Finset.mem_inter.mp hu).2)
                ((mem_openNbr H).mp (Finset.mem_inter.mp hu).1)⟩
          -- Evaluate coeff8 ω' x for ANY ω' depending on ω' ex == wantBit x
          have heval : ∀ ω' : Ω, coeff8 ω' x = if ω' ex = wantBit x then 10 else 6 := by
            intro ω'
            have hxR_iff : x ∈ Rset ω' ↔ ω' ex = wantBit x := hmem_Rset_iff ω' x hxPair
            have hτR_iff : τ x ∈ Rset ω' ↔ ω' ex ≠ wantBit x := by
              rw [hmem_Rset_iff ω' (τ x) hτx_pair]
              have hsub_eq : (⟨edgeOf (τ x), hedgeOf_mem (τ x) hτx_pair⟩ : {e // e ∈ E_set}) = ex :=
                Subtype.ext (hedgeOf_τ x hxPair)
              rw [hsub_eq, hwantBit_τ x hxPair]
              cases ω' ex <;> cases wantBit x <;> decide
            by_cases hbit : ω' ex = wantBit x
            · have hxR : x ∈ Rset ω' := hxR_iff.mpr hbit
              have hτnotR : τ x ∉ Rset ω' := fun h => hτR_iff.mp h hbit
              have hR0 : openNbr H x ∩ Rset ω' = ∅ := by
                ext u
                simp only [Finset.notMem_empty, iff_false]
                intro hu
                have hu' : u = τ x := Finset.mem_singleton.mp (hnbr_eq ▸ hR_inter_sub ω' hu)
                exact hτnotR (hu' ▸ (Finset.mem_inter.mp hu).2)
              have hxI : x ∈ Iset ω' := Finset.mem_union_right _ hxR
              have hxnotW : x ∉ WSet H (Iset ω') := fun h => (Finset.mem_filter.mp h).2.1 hxI
              have hxnotB : x ∉ BSet H (Iset ω') := fun h => (Finset.mem_filter.mp h).2.1 hxI
              simp [coeff8, hxP2, h0_P2, hxIso, h0_iso, hxR, hR0, hxnotW, hxnotB, hbit]
            · have hxnotR : x ∉ Rset ω' := fun h => hbit (hxR_iff.mp h)
              have hτR : τ x ∈ Rset ω' := hτR_iff.mpr hbit
              have hR1 : openNbr H x ∩ Rset ω' = {τ x} := by
                ext u
                simp only [Finset.mem_inter, Finset.mem_singleton]
                constructor
                · intro hu
                  exact Finset.mem_singleton.mp (hnbr_eq ▸ hR_inter_sub ω' (Finset.mem_inter.mpr hu))
                · rintro rfl
                  exact ⟨(mem_openNbr H).mpr (hτ_adj x hxPair), hτR⟩
              have hxnotI : x ∉ Iset ω' := by
                simp [Iset, hxP2, hxIso, hxnotR]
              have hxB : x ∈ BSet H (Iset ω') :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI,
                  ⟨τ x, Finset.mem_union_right _ hτR, hτ_adj x hxPair⟩⟩
              have hxnotW : x ∉ WSet H (Iset ω') := Finset.disjoint_left.mp (BSet_disjoint_WSet H _) hxB
              simp [coeff8, hxP2, h0_P2, hxIso, h0_iso, hxnotR, hR1, hxnotW, hxB, hbit]
          rw [heval ω, heval (Function.update ω ex (!ω ex))]
          simp only [Function.update_self]
          cases ω ex <;> cases wantBit x <;> decide
        · -- x ∉ P2 ∪ P1 (so x ∉ Iset ω for ALL ω!)
          have hxnotR : ∀ ω : Ω, x ∉ Rset ω := fun ω h => hxPair (hRset_sub_pair ω h)
          have hxnotI : ∀ ω : Ω, x ∉ Iset ω := fun ω => by simp [Iset, hxP2, hxIso, hxnotR ω]
          have hnot_P1 : x ∉ P1 := fun h =>
            (Finset.mem_union.mp (hP1_union.symm ▸ h)).elim hxIso hxPair
          -- Notice 2 * k2 + k1 + ke ≤ 2!
          by_cases hk2 : (openNbr H x ∩ P2).card = 1
          · -- TYPE 2: x ∈ N_H[P2] \ P2 (pointwise coeff8 = 6 + 2 = 8!)
            apply sum_le_of_pointwise
            intro ω
            have h0_iso : (openNbr H x ∩ P1_iso).card = 0 := by omega
            have h0_pair : (openNbr H x ∩ P1_pair).card = 0 := by omega
            have h0_R : (openNbr H x ∩ Rset ω).card = 0 :=
              Nat.eq_zero_of_le_zero (h0_pair ▸ Finset.card_le_card (hR_inter_sub ω))
            have hxB : x ∈ BSet H (Iset ω) := by
              rcases Finset.card_pos.mp (by omega : 0 < (openNbr H x ∩ P2).card) with ⟨p, hp⟩
              rcases Finset.mem_inter.mp hp with ⟨hadj, hpP2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI ω,
                ⟨p, Finset.mem_union_left _ (Finset.mem_union_left _ hpP2), (mem_openNbr H).mp hadj⟩⟩
            have hxnotW : x ∉ WSet H (Iset ω) := Finset.disjoint_left.mp (BSet_disjoint_WSet H _) hxB
            simp [coeff8, hxP2, hk2, hxIso, h0_iso, hxnotR ω, h0_R, hxnotW, hxB]
          · -- Now k2 = 0, and k1 + ke ≤ 2!
            have h0_P2 : (openNbr H x ∩ P2).card = 0 := by omega
            -- Split on ke = (openNbr H x ∩ P1_pair).card ∈ {0, 1, 2}
            have hsum_k : (openNbr H x ∩ P1_iso).card + (openNbr H x ∩ P1_pair).card ≤ 2 := by omega
            by_cases hke0 : (openNbr H x ∩ P1_pair).card = 0
            · -- TYPES 5a, 5b, 5c: ke = 0, k1 ∈ {0, 1, 2} (ALL pointwise ≤ 8!)
              apply sum_le_of_pointwise
              intro ω
              have h0_R : (openNbr H x ∩ Rset ω).card = 0 :=
                Nat.eq_zero_of_le_zero (hke0 ▸ Finset.card_le_card (hR_inter_sub ω))
              by_cases hk10 : (openNbr H x ∩ P1_iso).card = 0
              · -- Type 5a: (0, 0) -> x ∈ W(I), coeff = 8
                have hxW : x ∈ WSet H (Iset ω) := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI ω, fun h hhI hadj => ?_⟩
                  have hnbr : h ∈ openNbr H x := (mem_openNbr H).mpr hadj
                  rcases Finset.mem_union.mp hhI with hh21 | hhR
                  · rcases Finset.mem_union.mp hh21 with hh2 | hh1
                    · have := Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr ⟨hnbr, hh2⟩⟩; omega
                    · have := Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr ⟨hnbr, hh1⟩⟩; omega
                  · have := Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr ⟨hnbr, hhR⟩⟩; omega
                have hxnotB : x ∉ BSet H (Iset ω) := Finset.disjoint_right.mp (BSet_disjoint_WSet H _) hxW
                simp [coeff8, hxP2, h0_P2, hxIso, hk10, hxnotR ω, h0_R, hxW, hxnotB]
              · -- Types 5b & 5c: (1, 0) -> 5 ≤ 8, (2, 0) -> 8 ≤ 8
                have hxB : x ∈ BSet H (Iset ω) := by
                  rcases Finset.card_pos.mp (by omega : 0 < (openNbr H x ∩ P1_iso).card) with ⟨u, hu⟩
                  rcases Finset.mem_inter.mp hu with ⟨hadj, hu1⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI ω,
                    ⟨u, Finset.mem_union_left _ (Finset.mem_union_right _ hu1), (mem_openNbr H).mp hadj⟩⟩
                have hxnotW : x ∉ WSet H (Iset ω) := Finset.disjoint_left.mp (BSet_disjoint_WSet H _) hxB
                simp only [coeff8, hxP2, h0_P2, hxIso, hxnotR ω, h0_R, hxnotW, hxB, ↓reduceIte]
                omega
            · by_cases hke1 : (openNbr H x ∩ P1_pair).card = 1
              · -- TYPES 5d & 5e: ke = 1, k1 ∈ {0, 1}
                rcases Finset.card_eq_one.mp hke1 with ⟨y, hy_eq⟩
                have hy_mem : y ∈ openNbr H x ∩ P1_pair := hy_eq.symm ▸ Finset.mem_singleton_self y
                have hy_adj : H.Adj x y := (mem_openNbr H).mp (Finset.mem_inter.mp hy_mem).1
                have hy_pair : y ∈ P1_pair := (Finset.mem_inter.mp hy_mem).2
                let ey : {e : W // e ∈ E_set} := ⟨edgeOf y, hedgeOf_mem y hy_pair⟩
                have hR_card_eq : ∀ ω' : Ω,
                    (openNbr H x ∩ Rset ω').card = if ω' ey = wantBit y then 1 else 0 := by
                  intro ω'
                  have hyR_iff : y ∈ Rset ω' ↔ ω' ey = wantBit y := hmem_Rset_iff ω' y hy_pair
                  by_cases hbit : ω' ey = wantBit y
                  · have hset : openNbr H x ∩ Rset ω' = {y} := by
                      ext u
                      simp only [Finset.mem_inter, Finset.mem_singleton]
                      constructor
                      · intro hu
                        exact Finset.mem_singleton.mp (hy_eq ▸ hR_inter_sub ω' (Finset.mem_inter.mpr hu))
                      · rintro rfl; exact ⟨(mem_openNbr H).mpr hy_adj, hyR_iff.mpr hbit⟩
                    simp [hset, hbit]
                  · have hset : openNbr H x ∩ Rset ω' = ∅ := by
                      ext u
                      simp only [Finset.notMem_empty, iff_false]
                      intro hu
                      have hu' : u = y := Finset.mem_singleton.mp (hy_eq ▸ hR_inter_sub ω' hu)
                      exact hbit (hyR_iff.mp (hu' ▸ (Finset.mem_inter.mp hu).2))
                    simp [hset, hbit]
                by_cases hk10 : (openNbr H x ∩ P1_iso).card = 0
                · -- TYPE 5d: (0, 1) -> pointwise 6 or 8, both ≤ 8!
                  apply sum_le_of_pointwise
                  intro ω
                  rw [show coeff8 ω x = 4 * (openNbr H x ∩ Rset ω).card
                      + (if x ∈ WSet H (Iset ω) then 8 else 0)
                      + (if x ∈ BSet H (Iset ω) then 2 else 0) by
                        simp [coeff8, hxP2, h0_P2, hxIso, hk10, hxnotR ω]]
                  rw [hR_card_eq ω]
                  by_cases hbit : ω ey = wantBit y
                  · have hxB : x ∈ BSet H (Iset ω) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI ω,
                        ⟨y, Finset.mem_union_right _ ((hmem_Rset_iff ω y hy_pair).mpr hbit), hy_adj⟩⟩
                    have hxnotW : x ∉ WSet H (Iset ω) := Finset.disjoint_left.mp (BSet_disjoint_WSet H _) hxB
                    simp [hbit, hxB, hxnotW]
                  · have hxW : x ∈ WSet H (Iset ω) := by
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI ω, fun h hhI hadj => ?_⟩
                      have hnbr : h ∈ openNbr H x := (mem_openNbr H).mpr hadj
                      rcases Finset.mem_union.mp hhI with hh21 | hhR
                      · rcases Finset.mem_union.mp hh21 with hh2 | hh1
                        · have := Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr ⟨hnbr, hh2⟩⟩; omega
                        · have := Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr ⟨hnbr, hh1⟩⟩; omega
                      · have := Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr ⟨hnbr, hhR⟩⟩
                        rw [hR_card_eq ω, if_neg hbit] at this; omega
                    have hxnotB : x ∉ BSet H (Iset ω) := Finset.disjoint_right.mp (BSet_disjoint_WSet H _) hxW
                    simp [hbit, hxW, hxnotB]
                · -- TYPE 5e: (1, 1) -> 1-bit flip at ey: 9 + 5 = 14 ≤ 16!
                  have hk11 : (openNbr H x ∩ P1_iso).card = 1 := by omega
                  apply sum_le_of_flip1 (coeff8 · x) ey 8
                  intro ω
                  have heval : ∀ ω' : Ω, coeff8 ω' x = if ω' ey = wantBit y then 9 else 5 := by
                    intro ω'
                    have hxB : x ∈ BSet H (Iset ω') := by
                      rcases Finset.card_pos.mp (by omega : 0 < (openNbr H x ∩ P1_iso).card) with ⟨u, hu⟩
                      rcases Finset.mem_inter.mp hu with ⟨hadj, hu1⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI ω',
                        ⟨u, Finset.mem_union_left _ (Finset.mem_union_right _ hu1), (mem_openNbr H).mp hadj⟩⟩
                    have hxnotW : x ∉ WSet H (Iset ω') := Finset.disjoint_left.mp (BSet_disjoint_WSet H _) hxB
                    simp only [coeff8, hxP2, h0_P2, hxIso, hk11, hxnotR ω', hR_card_eq ω',
                      hxnotW, hxB, ↓reduceIte]
                    split_ifs <;> omega
                  rw [heval ω, heval (Function.update ω ey (!ω ey))]
                  simp only [Function.update_self]
                  cases ω ey <;> cases wantBit y <;> decide
              · -- TYPES 5f & 5g: ke = 2, k1 = 0!
                have hke2 : (openNbr H x ∩ P1_pair).card = 2 := by omega
                have hk10 : (openNbr H x ∩ P1_iso).card = 0 := by omega
                rcases Finset.card_eq_two.mp hke2 with ⟨y₁, y₂, hyne, hy_eq⟩
                have hy1_mem : y₁ ∈ openNbr H x ∩ P1_pair := hy_eq.symm ▸ by simp
                have hy2_mem : y₂ ∈ openNbr H x ∩ P1_pair := hy_eq.symm ▸ by simp
                have hy1_adj : H.Adj x y₁ := (mem_openNbr H).mp (Finset.mem_inter.mp hy1_mem).1
                have hy2_adj : H.Adj x y₂ := (mem_openNbr H).mp (Finset.mem_inter.mp hy2_mem).1
                have hy1_pair : y₁ ∈ P1_pair := (Finset.mem_inter.mp hy1_mem).2
                have hy2_pair : y₂ ∈ P1_pair := (Finset.mem_inter.mp hy2_mem).2
                let e₁ : {e : W // e ∈ E_set} := ⟨edgeOf y₁, hedgeOf_mem y₁ hy1_pair⟩
                let e₂ : {e : W // e ∈ E_set} := ⟨edgeOf y₂, hedgeOf_mem y₂ hy2_pair⟩
                -- Helper: for any ω', |N_H(x) ∩ R(ω')| = [y₁ ∈ R(ω')] + [y₂ ∈ R(ω')]
                have hR_pair_card : ∀ ω' : Ω,
                    (openNbr H x ∩ Rset ω').card =
                      (if ω' e₁ = wantBit y₁ then 1 else 0) + (if ω' e₂ = wantBit y₂ then 1 else 0) := by
                  intro ω'
                  have hsub : openNbr H x ∩ Rset ω' = ({y₁, y₂} : Finset W).filter (fun u => u ∈ Rset ω') := by
                    ext u
                    constructor
                    · intro hu
                      have hu2 : u ∈ ({y₁, y₂} : Finset W) := hy_eq ▸ hR_inter_sub ω' hu
                      exact Finset.mem_filter.mpr ⟨hu2, (Finset.mem_inter.mp hu).2⟩
                    · intro hu
                      rcases Finset.mem_filter.mp hu with ⟨hu2, huR⟩
                      have hu1 : u ∈ openNbr H x ∩ P1_pair := hy_eq.symm ▸ hu2
                      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu1).1, huR⟩
                  rw [hsub, Finset.card_filter, Finset.sum_pair hyne]
                  dsimp only [e₁, e₂]
                  simp only [hmem_Rset_iff ω' y₁ hy1_pair, hmem_Rset_iff ω' y₂ hy2_pair]
                by_cases hsame : e₁ = e₂
                · -- TYPE 5f: (0, 2) same edge -> pointwise coeff8 = 4 + 2 = 6 ≤ 8!
                  apply sum_le_of_pointwise
                  intro ω
                  have heq_edge : edgeOf y₁ = edgeOf y₂ := congrArg Subtype.val hsame
                  have hy2_eq : y₁ = τ y₂ :=
                    ((hedgeOf_eq_iff y₁ hy1_pair y₂ hy2_pair).mp heq_edge).resolve_left hyne
                  have hwb : wantBit y₁ = !(wantBit y₂) := by
                    rw [hy2_eq, hwantBit_τ y₂ hy2_pair]
                  have hR1 : (openNbr H x ∩ Rset ω).card = 1 := by
                    rw [hR_pair_card ω, hsame, hwb]
                    cases ω e₂ <;> cases wantBit y₂ <;> decide
                  have hxB : x ∈ BSet H (Iset ω) := by
                    rcases Finset.card_pos.mp (by omega : 0 < (openNbr H x ∩ Rset ω).card) with ⟨u, hu⟩
                    rcases Finset.mem_inter.mp hu with ⟨hadj, huR⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI ω,
                      ⟨u, Finset.mem_union_right _ huR, (mem_openNbr H).mp hadj⟩⟩
                  have hxnotW : x ∉ WSet H (Iset ω) := Finset.disjoint_left.mp (BSet_disjoint_WSet H _) hxB
                  simp [coeff8, hxP2, h0_P2, hxIso, hk10, hxnotR ω, hR1, hxnotW, hxB]
                · -- TYPE 5g: (0, 2) distinct edges -> 2-bit flip at e₁, e₂: 10 + 6 + 6 + 8 = 30 ≤ 32!
                  apply sum_le_of_flip2 (coeff8 · x) e₁ e₂ hsame 8
                  intro ω
                  have heval : ∀ ω' : Ω, coeff8 ω' x =
                      if ω' e₁ = wantBit y₁ then (if ω' e₂ = wantBit y₂ then 10 else 6)
                      else (if ω' e₂ = wantBit y₂ then 6 else 8) := by
                    intro ω'
                    have hbase : coeff8 ω' x = 4 * (openNbr H x ∩ Rset ω').card
                        + (if x ∈ WSet H (Iset ω') then 8 else 0)
                        + (if x ∈ BSet H (Iset ω') then 2 else 0) := by
                      simp [coeff8, hxP2, h0_P2, hxIso, hk10, hxnotR ω']
                    rw [hbase, hR_pair_card ω']
                    by_cases hb1 : ω' e₁ = wantBit y₁ <;> by_cases hb2 : ω' e₂ = wantBit y₂
                    · have hxB : x ∈ BSet H (Iset ω') :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI ω',
                          ⟨y₁, Finset.mem_union_right _ ((hmem_Rset_iff ω' y₁ hy1_pair).mpr hb1), hy1_adj⟩⟩
                      have hxnotW := Finset.disjoint_left.mp (BSet_disjoint_WSet H _) hxB
                      simp [hb1, hb2, hxB, hxnotW]
                    · have hxB : x ∈ BSet H (Iset ω') :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI ω',
                          ⟨y₁, Finset.mem_union_right _ ((hmem_Rset_iff ω' y₁ hy1_pair).mpr hb1), hy1_adj⟩⟩
                      have hxnotW := Finset.disjoint_left.mp (BSet_disjoint_WSet H _) hxB
                      simp [hb1, hb2, hxB, hxnotW]
                    · have hxB : x ∈ BSet H (Iset ω') :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI ω',
                          ⟨y₂, Finset.mem_union_right _ ((hmem_Rset_iff ω' y₂ hy2_pair).mpr hb2), hy2_adj⟩⟩
                      have hxnotW := Finset.disjoint_left.mp (BSet_disjoint_WSet H _) hxB
                      simp [hb1, hb2, hxB, hxnotW]
                    · have hxW : x ∈ WSet H (Iset ω') := by
                        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotI ω', fun h hhI hadj => ?_⟩
                        have hnbr : h ∈ openNbr H x := (mem_openNbr H).mpr hadj
                        rcases Finset.mem_union.mp hhI with hh21 | hhR
                        · rcases Finset.mem_union.mp hh21 with hh2 | hh1
                          · have := Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr ⟨hnbr, hh2⟩⟩; omega
                          · have := Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr ⟨hnbr, hh1⟩⟩; omega
                        · have := Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr ⟨hnbr, hhR⟩⟩
                          rw [hR_pair_card ω', if_neg hb1, if_neg hb2] at this; omega
                      have hxnotB := Finset.disjoint_right.mp (BSet_disjoint_WSet H _) hxW
                      simp [hb1, hb2, hxW, hxnotB]
                  have hne21 : e₂ ≠ e₁ := fun h => hsame h.symm
                  rw [heval ω, heval (Function.update ω e₁ (!ω e₁)),
                      heval (Function.update ω e₂ (!ω e₂)),
                      heval (Function.update (Function.update ω e₁ (!ω e₁)) e₂ (!ω e₂))]
                  simp only [Function.update_self, Function.update_of_ne hsame,
                    Function.update_of_ne hne21]
                  cases ω e₁ <;> cases ω e₂ <;> cases wantBit y₁ <;> cases wantBit y₂ <;> decide
  -- =========================================================================
  -- Step 4: Upper bound ∑_ω Phi8(ω) ≤ 8 * |Ω| * |D|
  -- =========================================================================
  have hsum_Phi8_le : ∑ ω : Ω, Phi8 ω ≤ 8 * Fintype.card Ω * D.card := by
    calc ∑ ω : Ω, Phi8 ω
        = ∑ ω : Ω, ∑ x : W, coeff8 ω x * layerCount D x :=
          Finset.sum_congr rfl (fun ω _ => hPhi8_eq ω)
      _ = ∑ x : W, (∑ ω : Ω, coeff8 ω x) * layerCount D x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => (Finset.sum_mul _ _ _).symm)
      _ ≤ ∑ x : W, (8 * Fintype.card Ω) * layerCount D x :=
          Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_right _ (hsum_coeff8 x))
      _ = 8 * Fintype.card Ω * ∑ x : W, layerCount D x := (Finset.mul_sum _ _ _).symm
      _ = 8 * Fintype.card Ω * D.card := by rw [sum_layerCount_eq_card]
  -- =========================================================================
  -- Step 5: Deterministic lower bound on Phi8(ω) in ℝ, independent of ω!
  -- =========================================================================
  let rhsR : ℝ :=
    2 * (3 * (domNum G : ℝ) - (twoPackingNum G : ℝ)) * (domNum H : ℝ)
    + (2 * (domNum G : ℝ) - (packingNum G : ℝ)) * (twoPackingNum H : ℝ)
    - 2 * max 0 ((domNum G : ℝ) - (twoPackingNum G : ℝ)) * (packingNum H : ℝ)
  have hPhi8_ge : ∀ ω : Ω, rhsR ≤ (Phi8 ω : ℝ) := by
    intro ω
    have hP2_sum : (P2.card : ℝ) * (8 * (domNum G : ℝ) - 2 * (packingNum G : ℝ)) ≤
        ((∑ h ∈ P2, (8 * layerCount D h + 6 * nbrCount H D h) : ℕ) : ℝ) := by
      have hper : ∀ h ∈ P2,
          (8 * (domNum G : ℝ) - 2 * (packingNum G : ℝ)) ≤
            ((8 * layerCount D h + 6 * nbrCount H D h : ℕ) : ℝ) := by
        intro h _
        have h1 : (domNum G : ℝ) ≤ (layerCount D h : ℝ) + (nbrCount H D h : ℝ) := by
          exact_mod_cast per_vertex_ineq_1 G H hDdom h
        have h2 : 2 * (domNum G : ℝ) ≤ 2 * (layerCount D h : ℝ) + (nbrCount H D h : ℝ) + (packingNum G : ℝ) := by
          exact_mod_cast per_vertex_ineq_2 G H hDdom h
        push_cast; linarith
      have hs := Finset.sum_le_sum hper
      simp only [Finset.sum_const, nsmul_eq_mul] at hs
      simpa using hs
    have hIso_sum : (P1_iso.card : ℝ) * (8 * (domNum G : ℝ) - (packingNum G : ℝ) - 2 * (twoPackingNum G : ℝ)) ≤
        ((∑ h ∈ P1_iso, (8 * layerCount D h + 3 * nbrCount H D h) : ℕ) : ℝ) := by
      have hper : ∀ h ∈ P1_iso,
          (8 * (domNum G : ℝ) - (packingNum G : ℝ) - 2 * (twoPackingNum G : ℝ)) ≤
            ((8 * layerCount D h + 3 * nbrCount H D h : ℕ) : ℝ) := by
        intro h _
        have h2 : 2 * (domNum G : ℝ) ≤ 2 * (layerCount D h : ℝ) + (nbrCount H D h : ℝ) + (packingNum G : ℝ) := by
          exact_mod_cast per_vertex_ineq_2 G H hDdom h
        have h3 : 3 * (domNum G : ℝ) ≤ 3 * (layerCount D h : ℝ) + (nbrCount H D h : ℝ) + (twoPackingNum G : ℝ) := by
          exact_mod_cast per_vertex_ineq_3 G H hDdom h
        push_cast; linarith
      have hs := Finset.sum_le_sum hper
      simp only [Finset.sum_const, nsmul_eq_mul] at hs
      simpa using hs
    have hR_sum : (E_set.card : ℝ) * (10 * (domNum G : ℝ) - 2 * (packingNum G : ℝ) - 2 * (twoPackingNum G : ℝ)) ≤
        ((∑ h ∈ Rset ω, (10 * layerCount D h + 4 * nbrCount H D h) : ℕ) : ℝ) := by
      have hper : ∀ h ∈ Rset ω,
          (10 * (domNum G : ℝ) - 2 * (packingNum G : ℝ) - 2 * (twoPackingNum G : ℝ)) ≤
            ((10 * layerCount D h + 4 * nbrCount H D h : ℕ) : ℝ) := by
        intro h _
        have h2 : 2 * (domNum G : ℝ) ≤ 2 * (layerCount D h : ℝ) + (nbrCount H D h : ℝ) + (packingNum G : ℝ) := by
          exact_mod_cast per_vertex_ineq_2 G H hDdom h
        have h3 : 3 * (domNum G : ℝ) ≤ 3 * (layerCount D h : ℝ) + (nbrCount H D h : ℝ) + (twoPackingNum G : ℝ) := by
          exact_mod_cast per_vertex_ineq_3 G H hDdom h
        push_cast; linarith
      have hs := Finset.sum_le_sum hper
      simp only [Finset.sum_const, nsmul_eq_mul] at hs
      rw [hRset_card ω] at hs
      simpa using hs
    have hW_bound : 2 * ((domNum H : ℝ) - ((P2.card : ℝ) + (P1_iso.card : ℝ) + (E_set.card : ℝ)))
          * (3 * (domNum G : ℝ) - (twoPackingNum G : ℝ)) ≤
        8 * (wCount H D (Iset ω) : ℝ) + 2 * (bCount H D (Iset ω) : ℝ) := by
      have h4 : 3 * ((subsetDomNum H (WSet H (Iset ω)) : ℝ) * (domNum G : ℝ)) ≤
          4 * (wCount H D (Iset ω) : ℝ) + (bCount H D (Iset ω) : ℝ) +
            (subsetDomNum H (WSet H (Iset ω)) : ℝ) * (twoPackingNum G : ℝ) := by
        exact_mod_cast leftover_ineq_4 G H hDdom (Iset ω)
      have hs_ge : (domNum H : ℝ) - ((P2.card : ℝ) + (P1_iso.card : ℝ) + (E_set.card : ℝ)) ≤
          (subsetDomNum H (WSet H (Iset ω)) : ℝ) := by
        have hdomI : (domNum H : ℝ) ≤ ((Iset ω).card : ℝ) + (subsetDomNum H (WSet H (Iset ω)) : ℝ) := by
          exact_mod_cast domNum_le_card_add_subsetDomNum_WSet H (Iset ω)
        have hIcardR : ((Iset ω).card : ℝ) = (P2.card : ℝ) + (P1_iso.card : ℝ) + (E_set.card : ℝ) := by
          exact_mod_cast hIset_card ω
        linarith
      have hnonneg : 0 ≤ 3 * (domNum G : ℝ) - (twoPackingNum G : ℝ) := by
        have h2g : (twoPackingNum G : ℝ) ≤ 2 * (domNum G : ℝ) := by
          exact_mod_cast twoPackingNum_le_two_mul_domNum G
        have hg0 : (0 : ℝ) ≤ (domNum G : ℝ) := Nat.cast_nonneg _
        linarith
      have hmul := mul_le_mul_of_nonneg_right hs_ge hnonneg
      linarith
    have hdecompR : (twoPackingNum H : ℝ) = 2 * (P2.card : ℝ) + (P1_iso.card : ℝ) + 2 * (E_set.card : ℝ) := by
      exact_mod_cast hf_full_decomp
    have hP2_le_rho : (P2.card : ℝ) ≤ (packingNum H : ℝ) := by
      exact_mod_cast hP2_card_le
    have hP2_nonneg : (0 : ℝ) ≤ (P2.card : ℝ) := Nat.cast_nonneg _
    have hrhoH_nonneg : (0 : ℝ) ≤ (packingNum H : ℝ) := Nat.cast_nonneg _
    have hmax_step : -2 * max 0 ((domNum G : ℝ) - (twoPackingNum G : ℝ)) * (packingNum H : ℝ) ≤
        -2 * (P2.card : ℝ) * ((domNum G : ℝ) - (twoPackingNum G : ℝ)) := by
      by_cases hsign : 0 ≤ (domNum G : ℝ) - (twoPackingNum G : ℝ)
      · rw [max_eq_right hsign]
        nlinarith
      · push Not at hsign
        rw [max_eq_left (le_of_lt hsign)]
        nlinarith
    have hPhi_cast : (Phi8 ω : ℝ) =
        ((∑ h ∈ P2, (8 * layerCount D h + 6 * nbrCount H D h) : ℕ) : ℝ)
        + ((∑ h ∈ P1_iso, (8 * layerCount D h + 3 * nbrCount H D h) : ℕ) : ℝ)
        + ((∑ h ∈ Rset ω, (10 * layerCount D h + 4 * nbrCount H D h) : ℕ) : ℝ)
        + 8 * (wCount H D (Iset ω) : ℝ) + 2 * (bCount H D (Iset ω) : ℝ) := by
      simp only [Phi8]
      push_cast
      ring
    -- Exact algebraic cancellation!
    have hcancel :
        (P2.card : ℝ) * (8 * (domNum G : ℝ) - 2 * (packingNum G : ℝ))
        + (P1_iso.card : ℝ) * (8 * (domNum G : ℝ) - (packingNum G : ℝ) - 2 * (twoPackingNum G : ℝ))
        + (E_set.card : ℝ) * (10 * (domNum G : ℝ) - 2 * (packingNum G : ℝ) - 2 * (twoPackingNum G : ℝ))
        + 2 * ((domNum H : ℝ) - ((P2.card : ℝ) + (P1_iso.card : ℝ) + (E_set.card : ℝ)))
            * (3 * (domNum G : ℝ) - (twoPackingNum G : ℝ))
        = 2 * (3 * (domNum G : ℝ) - (twoPackingNum G : ℝ)) * (domNum H : ℝ)
          + (2 * (domNum G : ℝ) - (packingNum G : ℝ)) * (twoPackingNum H : ℝ)
          - 2 * (P2.card : ℝ) * ((domNum G : ℝ) - (twoPackingNum G : ℝ)) := by
      rw [hdecompR]
      ring
    simp only [rhsR]
    linarith
  -- =========================================================================
  -- Step 6: Average over all ω ∈ Ω (|Ω| ≥ 1) and divide by 8!
  -- =========================================================================
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have hne : Nonempty Ω := ⟨fun _ => true⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsum_ge : (Fintype.card Ω : ℝ) * rhsR ≤ ((∑ ω : Ω, Phi8 ω : ℕ) : ℝ) := by
    have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ (Finset.univ : Finset Ω)) => hPhi8_ge ω)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    simpa using hs
  have hsum_le : ((∑ ω : Ω, Phi8 ω : ℕ) : ℝ) ≤ 8 * (Fintype.card Ω : ℝ) * (D.card : ℝ) := by
    exact_mod_cast hsum_Phi8_le
  have hdiv : rhsR ≤ 8 * (D.card : ℝ) := by
    nlinarith
  rw [hDcard] at hdiv
  simp only [rhsR] at hdiv
  linarith

end TheoremA

end VizingBound
