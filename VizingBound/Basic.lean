module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Foundations for Domination and Packing Numbers on Finite Simple Graphs

This module defines the Cartesian product (`boxProd`), open and closed neighborhoods
(`openNbr`, `closedNbr`), subset domination (`Dominates`, `subsetDomNum`, `domNum`),
`2`-packings (`IsTwoPacking`, `subsetPackingNum`), `k`-packing functions (`IsKPackingFn`,
`kPackingNum`, `packingNum`, `twoPackingNum`, `threePackingNum`), and `k`-dominating
functions (`IsKDomFn`, `kDomNum`), and proves all fundamental inequalities including
`2 * packingNum G ≤ twoPackingNum G ≤ 2 * domNum G` and `k`-packing / `m`-domination
LP duality.
-/

@[expose] public section

namespace VizingBound

/-- Cartesian product `G □ H` of two simple graphs (alias of Mathlib's `SimpleGraph.boxProd`). -/
abbrev boxProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) :=
  SimpleGraph.boxProd G H

section Neighborhoods

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Open neighborhood of `v` in `G`. -/
def openNbr (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Adj v u)

@[simp] lemma mem_openNbr {u v : V} : u ∈ openNbr G v ↔ G.Adj v u := by
  simp [openNbr]

lemma not_mem_openNbr_self (v : V) : v ∉ openNbr G v := by
  simp [openNbr]

section ClosedNbr

variable [DecidableEq V]

/-- Closed neighborhood `N_G[v] = {v} ∪ N_G(v)`. -/
def closedNbr (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ G.Adj v u)

@[simp] lemma mem_closedNbr {u v : V} : u ∈ closedNbr G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNbr]

lemma mem_closedNbr_self (v : V) : v ∈ closedNbr G v := by
  simp [closedNbr]

lemma mem_closedNbr_comm {u v : V} : u ∈ closedNbr G v ↔ v ∈ closedNbr G u := by
  simp only [mem_closedNbr, eq_comm, G.adj_comm]

lemma closedNbr_eq_insert_openNbr (v : V) : closedNbr G v = insert v (openNbr G v) := by
  ext u
  simp [closedNbr, openNbr]

lemma openNbr_subset_closedNbr (v : V) : openNbr G v ⊆ closedNbr G v := by
  intro u hu
  rw [mem_closedNbr]
  exact Or.inr ((mem_openNbr G).mp hu)

lemma mem_closedNbr_iff_eq_or_mem_openNbr {u v : V} :
    u ∈ closedNbr G v ↔ u = v ∨ u ∈ openNbr G v := by
  simp [mem_closedNbr, mem_openNbr]

end ClosedNbr

end Neighborhoods

section Domination

variable {V : Type*} (G : SimpleGraph V)

/-- `D` dominates `S` in `G` if every vertex of `S` equals or is adjacent to some vertex of `D`. -/
def Dominates (D S : Finset V) : Prop :=
  ∀ v ∈ S, ∃ d ∈ D, v = d ∨ G.Adj d v

/-- `D` is a dominating set of `G`. -/
def IsDomSet [Fintype V] (D : Finset V) : Prop :=
  Dominates G D Finset.univ

lemma dominates_iff_closedNbr [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (D S : Finset V) :
    Dominates G D S ↔ ∀ v ∈ S, ∃ d ∈ D, v ∈ closedNbr G d := by
  simp [Dominates, mem_closedNbr]

lemma dominates_self (S : Finset V) : Dominates G S S :=
  fun v hv => ⟨v, hv, Or.inl rfl⟩

lemma dominates_mono_left {D₁ D₂ S : Finset V} (hsub : D₁ ⊆ D₂) (h : Dominates G D₁ S) :
    Dominates G D₂ S :=
  fun v hv => let ⟨d, hd, hdv⟩ := h v hv; ⟨d, hsub hd, hdv⟩

lemma dominates_mono_right {D S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) (h : Dominates G D S₂) :
    Dominates G D S₁ :=
  fun v hv => h v (hsub hv)

lemma dominates_union [DecidableEq V] {D₁ D₂ S₁ S₂ : Finset V}
    (h₁ : Dominates G D₁ S₁) (h₂ : Dominates G D₂ S₂) :
    Dominates G (D₁ ∪ D₂) (S₁ ∪ S₂) := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv₁ | hv₂
  · rcases h₁ v hv₁ with ⟨d, hd, hdv⟩
    exact ⟨d, Finset.mem_union_left D₂ hd, hdv⟩
  · rcases h₂ v hv₂ with ⟨d, hd, hdv⟩
    exact ⟨d, Finset.mem_union_right D₁ hd, hdv⟩

/-- Subset domination number `γ_G(S)`: minimum cardinality of a set dominating `S` in `G`. -/
noncomputable def subsetDomNum (S : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ Dominates G D S}

/-- Domination number `γ(G) = γ_G(V(G))`. -/
noncomputable def domNum [Fintype V] : ℕ :=
  subsetDomNum G Finset.univ

lemma subsetDomNum_set_nonempty (S : Finset V) :
    {k : ℕ | ∃ D : Finset V, D.card = k ∧ Dominates G D S}.Nonempty :=
  ⟨S.card, S, rfl, dominates_self G S⟩

lemma subsetDomNum_le {D S : Finset V} (h : Dominates G D S) :
    subsetDomNum G S ≤ D.card :=
  Nat.sInf_le ⟨D, rfl, h⟩

lemma exists_subsetDomSet (S : Finset V) :
    ∃ D : Finset V, D.card = subsetDomNum G S ∧ Dominates G D S :=
  Nat.sInf_mem (subsetDomNum_set_nonempty G S)

lemma domNum_le [Fintype V] {D : Finset V} (h : IsDomSet G D) :
    domNum G ≤ D.card :=
  subsetDomNum_le G h

lemma exists_domSet [Fintype V] :
    ∃ D : Finset V, D.card = domNum G ∧ IsDomSet G D :=
  exists_subsetDomSet G Finset.univ

@[simp] lemma subsetDomNum_empty : subsetDomNum G ∅ = 0 := by
  have hle : subsetDomNum G ∅ ≤ 0 := by
    have : Dominates G ∅ ∅ := fun v hv => (Finset.notMem_empty v hv).elim
    simpa using subsetDomNum_le G this
  omega

lemma subsetDomNum_le_card (S : Finset V) : subsetDomNum G S ≤ S.card :=
  subsetDomNum_le G (dominates_self G S)

lemma subsetDomNum_mono {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) :
    subsetDomNum G S₁ ≤ subsetDomNum G S₂ := by
  rcases exists_subsetDomSet G S₂ with ⟨D, hcard, hdom⟩
  rw [← hcard]
  exact subsetDomNum_le G (dominates_mono_right G hsub hdom)

lemma subsetDomNum_union_le [DecidableEq V] (S₁ S₂ : Finset V) :
    subsetDomNum G (S₁ ∪ S₂) ≤ subsetDomNum G S₁ + subsetDomNum G S₂ := by
  rcases exists_subsetDomSet G S₁ with ⟨D₁, hcard₁, hdom₁⟩
  rcases exists_subsetDomSet G S₂ with ⟨D₂, hcard₂, hdom₂⟩
  calc subsetDomNum G (S₁ ∪ S₂)
      ≤ (D₁ ∪ D₂).card := subsetDomNum_le G (dominates_union G hdom₁ hdom₂)
    _ ≤ D₁.card + D₂.card := Finset.card_union_le D₁ D₂
    _ = subsetDomNum G S₁ + subsetDomNum G S₂ := by rw [hcard₁, hcard₂]

lemma domNum_le_subsetDomNum_add_compl [Fintype V] [DecidableEq V] (S : Finset V) :
    domNum G ≤ subsetDomNum G (Finset.univ \ S) + subsetDomNum G S := by
  have hunion : (Finset.univ \ S) ∪ S = Finset.univ := by
    ext v
    simp
  calc domNum G
      = subsetDomNum G ((Finset.univ \ S) ∪ S) := by rw [domNum, hunion]
    _ ≤ subsetDomNum G (Finset.univ \ S) + subsetDomNum G S :=
        subsetDomNum_union_le G (Finset.univ \ S) S

lemma domNum_eq_zero_iff [Fintype V] : domNum G = 0 ↔ IsEmpty V := by
  constructor
  · intro h0
    rcases exists_domSet G with ⟨D, hcard, hdom⟩
    rw [h0] at hcard
    have hD : D = ∅ := Finset.card_eq_zero.mp hcard
    rw [hD] at hdom
    refine ⟨fun v => ?_⟩
    rcases hdom v (Finset.mem_univ v) with ⟨d, hd, _⟩
    exact Finset.notMem_empty d hd
  · intro hempty
    have hu : (Finset.univ : Finset V) = ∅ := Finset.univ_eq_empty_iff.mpr hempty
    rw [domNum, hu, subsetDomNum_empty]

lemma domNum_pos_of_nonempty [Fintype V] [Nonempty V] : 0 < domNum G := by
  by_contra h
  have h0 : domNum G = 0 := by omega
  have hempty : IsEmpty V := (domNum_eq_zero_iff G).mp h0
  exact hempty.false (Classical.arbitrary V)

end Domination

section BoxProdSymmetry

private lemma domNum_boxProd_le {A B : Type*} [Fintype A] [Fintype B]
    (GA : SimpleGraph A) (GB : SimpleGraph B) :
    domNum (boxProd GA GB) ≤ domNum (boxProd GB GA) := by
  classical
  rcases exists_domSet (boxProd GB GA) with ⟨D, hcard, hdom⟩
  let D' : Finset (A × B) := D.image Prod.swap
  have hdom' : IsDomSet (boxProd GA GB) D' := by
    intro ⟨a, b⟩ _
    rcases hdom (b, a) (Finset.mem_univ _) with ⟨⟨b', a'⟩, hmem, heq | hadj⟩
    · refine ⟨(a', b'), Finset.mem_image.mpr ⟨(b', a'), hmem, rfl⟩, Or.inl ?_⟩
      cases heq
      rfl
    · refine ⟨(a', b'), Finset.mem_image.mpr ⟨(b', a'), hmem, rfl⟩, Or.inr ?_⟩
      rcases hadj with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · exact Or.inr ⟨hb, ha⟩
      · exact Or.inl ⟨ha, hb⟩
  calc domNum (boxProd GA GB)
      ≤ D'.card := domNum_le (boxProd GA GB) hdom'
    _ ≤ D.card := Finset.card_image_le
    _ = domNum (boxProd GB GA) := hcard

lemma domNum_boxProd_comm {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    domNum (boxProd G H) = domNum (boxProd H G) :=
  le_antisymm (domNum_boxProd_le G H) (domNum_boxProd_le H G)

end BoxProdSymmetry

section Packing

variable {V : Type*} (G : SimpleGraph V)

/-- `P` is a `2`-packing (distance-2 packing) in `G` if the closed neighborhoods of distinct
vertices in `P` are pairwise disjoint. -/
def IsTwoPacking (P : Finset V) : Prop :=
  ∀ u ∈ P, ∀ w ∈ P, u ≠ w → ∀ v : V, ¬((v = u ∨ G.Adj u v) ∧ (v = w ∨ G.Adj w v))

lemma isTwoPacking_empty : IsTwoPacking G ∅ := by
  intro u hu
  exact (Finset.notMem_empty u hu).elim

lemma isTwoPacking_mono {P₁ P₂ : Finset V} (hsub : P₁ ⊆ P₂) (h : IsTwoPacking G P₂) :
    IsTwoPacking G P₁ :=
  fun u hu w hw hne v => h u (hsub hu) w (hsub hw) hne v

lemma isTwoPacking_iff_closedNbr_inter_card_le_one
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (P : Finset V) :
    IsTwoPacking G P ↔ ∀ v : V, (closedNbr G v ∩ P).card ≤ 1 := by
  constructor
  · intro hP v
    rw [Finset.card_le_one]
    intro u hu w hw
    by_contra hne
    rw [Finset.mem_inter, mem_closedNbr_comm, mem_closedNbr] at hu hw
    exact hP u hu.2 w hw.2 hne v ⟨hu.1, hw.1⟩
  · intro hcard u hu w hw hne v ⟨hvu, hvw⟩
    have hu' : u ∈ closedNbr G v ∩ P := by
      rw [Finset.mem_inter, mem_closedNbr_comm, mem_closedNbr]
      exact ⟨hvu, hu⟩
    have hw' : w ∈ closedNbr G v ∩ P := by
      rw [Finset.mem_inter, mem_closedNbr_comm, mem_closedNbr]
      exact ⟨hvw, hw⟩
    exact hne (Finset.card_le_one.mp (hcard v) u hu' w hw')

lemma isTwoPacking_iff_disjoint_closedNbr
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (P : Finset V) :
    IsTwoPacking G P ↔ ∀ u ∈ P, ∀ w ∈ P, u ≠ w → Disjoint (closedNbr G u) (closedNbr G w) := by
  constructor
  · intro hP u hu w hw hne
    rw [Finset.disjoint_left]
    intro v hvu hvw
    rw [mem_closedNbr] at hvu hvw
    exact hP u hu w hw hne v ⟨hvu, hvw⟩
  · intro hdisj u hu w hw hne v ⟨hvu, hvw⟩
    have h1 : v ∈ closedNbr G u := (mem_closedNbr G).mpr hvu
    have h2 : v ∈ closedNbr G w := (mem_closedNbr G).mpr hvw
    exact Finset.disjoint_left.mp (hdisj u hu w hw hne) h1 h2

/-- Subset `2`-packing number `ρ_G(S)`: maximum size of a `2`-packing of `G` contained in `S`. -/
noncomputable def subsetPackingNum (S : Finset V) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset V, P ⊆ S ∧ IsTwoPacking G P ∧ P.card = m}

lemma subsetPackingNum_set_nonempty (S : Finset V) :
    {m : ℕ | ∃ P : Finset V, P ⊆ S ∧ IsTwoPacking G P ∧ P.card = m}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset S, isTwoPacking_empty G, rfl⟩

lemma subsetPackingNum_set_bddAbove (S : Finset V) :
    BddAbove {m : ℕ | ∃ P : Finset V, P ⊆ S ∧ IsTwoPacking G P ∧ P.card = m} := by
  refine ⟨S.card, ?_⟩
  rintro m ⟨P, hsub, _, rfl⟩
  exact Finset.card_le_card hsub

lemma le_subsetPackingNum {P S : Finset V} (hsub : P ⊆ S) (hP : IsTwoPacking G P) :
    P.card ≤ subsetPackingNum G S :=
  le_csSup (subsetPackingNum_set_bddAbove G S) ⟨P, hsub, hP, rfl⟩

lemma exists_subsetPacking (S : Finset V) :
    ∃ P : Finset V, P ⊆ S ∧ IsTwoPacking G P ∧ P.card = subsetPackingNum G S :=
  Nat.sSup_mem (subsetPackingNum_set_nonempty G S) (subsetPackingNum_set_bddAbove G S)

lemma subsetPackingNum_mono {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) :
    subsetPackingNum G S₁ ≤ subsetPackingNum G S₂ := by
  rcases exists_subsetPacking G S₁ with ⟨P, hPsub, hP, hcard⟩
  rw [← hcard]
  exact le_subsetPackingNum G (hPsub.trans hsub) hP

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

lemma isKPackingFn_le_self {k : ℕ} {f : V → ℕ} (hf : IsKPackingFn G k f) (v : V) :
    f v ≤ k := by
  calc f v
      ≤ ∑ u ∈ closedNbr G v, f u :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_closedNbr_self G v)
    _ ≤ k := hf v

lemma kPackingNum_set_nonempty (k : ℕ) :
    {m : ℕ | ∃ f : V → ℕ, IsKPackingFn G k f ∧ ∑ u : V, f u = m}.Nonempty :=
  ⟨0, fun _ => 0, fun v => by simp, by simp⟩

lemma kPackingNum_set_bddAbove (k : ℕ) :
    BddAbove {m : ℕ | ∃ f : V → ℕ, IsKPackingFn G k f ∧ ∑ u : V, f u = m} := by
  refine ⟨k * Fintype.card V, ?_⟩
  rintro m ⟨f, hf, rfl⟩
  calc ∑ u : V, f u
      ≤ ∑ _u : V, k := Finset.sum_le_sum (fun u _ => isKPackingFn_le_self G hf u)
    _ = Fintype.card V * k := by simp
    _ = k * Fintype.card V := Nat.mul_comm _ _

lemma le_kPackingNum {k : ℕ} {f : V → ℕ} (hf : IsKPackingFn G k f) :
    ∑ u : V, f u ≤ kPackingNum G k :=
  le_csSup (kPackingNum_set_bddAbove G k) ⟨f, hf, rfl⟩

lemma exists_kPackingFn (k : ℕ) :
    ∃ f : V → ℕ, IsKPackingFn G k f ∧ ∑ u : V, f u = kPackingNum G k :=
  Nat.sSup_mem (kPackingNum_set_nonempty G k) (kPackingNum_set_bddAbove G k)

lemma kDomNum_set_nonempty (k : ℕ) :
    {m : ℕ | ∃ g : V → ℕ, IsKDomFn G k g ∧ ∑ u : V, g u = m}.Nonempty := by
  refine ⟨k * Fintype.card V, fun _ => k, fun v => ?_, ?_⟩
  · exact Finset.single_le_sum (f := fun _ => k) (fun _ _ => Nat.zero_le _) (mem_closedNbr_self G v)
  · simp [Nat.mul_comm]

lemma kDomNum_le {k : ℕ} {g : V → ℕ} (hg : IsKDomFn G k g) :
    kDomNum G k ≤ ∑ u : V, g u :=
  Nat.sInf_le ⟨g, hg, rfl⟩

lemma exists_kDomFn (k : ℕ) :
    ∃ g : V → ℕ, IsKDomFn G k g ∧ ∑ u : V, g u = kDomNum G k :=
  Nat.sInf_mem (kDomNum_set_nonempty G k)

/-- Universal double-counting LP duality between `k`-packing functions and `m`-dominating functions:
`m * ∑ f ≤ k * ∑ g`. -/
lemma kPackingFn_kDomFn_duality {k m : ℕ} {f g : V → ℕ}
    (hf : IsKPackingFn G k f) (hg : IsKDomFn G m g) :
    m * (∑ v : V, f v) ≤ k * (∑ u : V, g u) := by
  have h1 : m * (∑ v : V, f v) ≤ ∑ v : V, f v * (∑ u ∈ closedNbr G v, g u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun v _ => ?_)
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left (f v) (hg v)
  have hswap : ∑ v : V, f v * (∑ u ∈ closedNbr G v, g u) =
      ∑ u : V, g u * (∑ v ∈ closedNbr G u, f v) := by
    have hL : ∀ v : V, f v * (∑ u ∈ closedNbr G v, g u) =
        ∑ u : V, if u ∈ closedNbr G v then f v * g u else 0 := by
      intro v
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext u
      simp
    have hR : ∀ u : V, g u * (∑ v ∈ closedNbr G u, f v) =
        ∑ v : V, if v ∈ closedNbr G u then f v * g u else 0 := by
      intro u
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun v => v ∈ closedNbr G u) = closedNbr G u := by
        ext v; simp
      rw [hfilt]
      refine Finset.sum_congr rfl (fun v _ => Nat.mul_comm _ _)
    simp_rw [hL, hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    simp only [mem_closedNbr_comm]
  have h2 : ∑ u : V, g u * (∑ v ∈ closedNbr G u, f v) ≤ k * (∑ u : V, g u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun u _ => ?_)
    rw [Nat.mul_comm k]
    exact Nat.mul_le_mul_left (g u) (hf u)
  exact le_trans h1 (hswap ▸ h2)

/-- `m * ρ^{{k}}(G) ≤ k * γ^{{m}}(G)`. -/
lemma kPackingNum_kDomNum_duality (k m : ℕ) :
    m * kPackingNum G k ≤ k * kDomNum G m := by
  rcases exists_kPackingFn G k with ⟨f, hf, hsumf⟩
  rcases exists_kDomFn G m with ⟨g, hg, hsumg⟩
  rw [← hsumf, ← hsumg]
  exact kPackingFn_kDomFn_duality G hf hg

/-- Every dominating set `D` yields a `1`-dominating function `1_D`, so `γ^{{1}}(G) ≤ γ(G)`. -/
lemma kDomNum_one_le_domNum : kDomNum G 1 ≤ domNum G := by
  rcases exists_domSet G with ⟨D, hcard, hdom⟩
  let g : V → ℕ := fun u => if u ∈ D then 1 else 0
  have hg : IsKDomFn G 1 g := by
    intro v
    rcases hdom v (Finset.mem_univ v) with ⟨d, hd, hdv⟩
    have hd_nbr : d ∈ closedNbr G v := by
      rw [mem_closedNbr_comm, mem_closedNbr]
      exact hdv
    calc 1 = g d := by simp [g, hd]
      _ ≤ ∑ u ∈ closedNbr G v, g u :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd_nbr
  have hsum : ∑ u : V, g u = D.card := by
    simp [g]
  calc kDomNum G 1 ≤ ∑ u : V, g u := kDomNum_le G hg
    _ = D.card := hsum
    _ = domNum G := hcard

/-- Fundamental upper bound: `ρ^{{k}}(G) ≤ k * γ(G)`. -/
theorem kPackingNum_le_mul_domNum (k : ℕ) : kPackingNum G k ≤ k * domNum G := by
  have h1 := kPackingNum_kDomNum_duality G k 1
  have h2 := kDomNum_one_le_domNum G
  calc kPackingNum G k = 1 * kPackingNum G k := (Nat.one_mul _).symm
    _ ≤ k * kDomNum G 1 := h1
    _ ≤ k * domNum G := Nat.mul_le_mul_left k h2

/-- `ρ(G) ≤ γ(G)`. -/
theorem packingNum_le_domNum : packingNum G ≤ domNum G := by
  simpa using kPackingNum_le_mul_domNum G 1

/-- `ρ^{{2}}(G) ≤ 2 * γ(G)`. -/
theorem twoPackingNum_le_two_mul_domNum : twoPackingNum G ≤ 2 * domNum G :=
  kPackingNum_le_mul_domNum G 2

/-- Every `2`-packing `P` satisfies `|P| ≤ ρ(G)`. -/
lemma card_le_packingNum_of_isTwoPacking {P : Finset V} (hP : IsTwoPacking G P) :
    P.card ≤ packingNum G := by
  let f : V → ℕ := fun u => if u ∈ P then 1 else 0
  have hf : IsKPackingFn G 1 f := by
    intro v
    have hsum : ∑ u ∈ closedNbr G v, f u = (closedNbr G v ∩ P).card := by
      simp [f]
    rw [hsum]
    exact (isTwoPacking_iff_closedNbr_inter_card_le_one G P).mp hP v
  have htot : ∑ u : V, f u = P.card := by simp [f]
  rw [← htot]
  exact le_kPackingNum G hf

/-- `ρ(G)` equals the maximum cardinality of a `2`-packing in `G`. -/
lemma packingNum_eq_subsetPackingNum_univ : packingNum G = subsetPackingNum G Finset.univ := by
  apply le_antisymm
  · rcases exists_kPackingFn G 1 with ⟨f, hf, hsum⟩
    let P : Finset V := Finset.univ.filter (fun u => f u = 1)
    have h01 : ∀ u : V, f u = if u ∈ P then 1 else 0 := by
      intro u
      have hle : f u ≤ 1 := isKPackingFn_le_self G hf u
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    have hP : IsTwoPacking G P := by
      rw [isTwoPacking_iff_closedNbr_inter_card_le_one]
      intro v
      have hfv := hf v
      have hsumv : ∑ u ∈ closedNbr G v, f u = (closedNbr G v ∩ P).card := by
        calc ∑ u ∈ closedNbr G v, f u
            = ∑ u ∈ closedNbr G v, if u ∈ P then 1 else 0 :=
              Finset.sum_congr rfl (fun u _ => h01 u)
          _ = (closedNbr G v ∩ P).card := by simp
      omega
    have hcard : P.card = packingNum G := by
      rw [packingNum, ← hsum]
      calc P.card = ∑ u : V, if u ∈ P then 1 else 0 := by simp
        _ = ∑ u : V, f u := Finset.sum_congr rfl (fun u _ => (h01 u).symm)
    rw [← hcard]
    exact le_subsetPackingNum G (Finset.subset_univ P) hP
  · rcases exists_subsetPacking G Finset.univ with ⟨P, _, hP, hcard⟩
    rw [← hcard]
    exact card_le_packingNum_of_isTwoPacking G hP

lemma exists_maxTwoPacking :
    ∃ P : Finset V, IsTwoPacking G P ∧ P.card = packingNum G := by
  rw [packingNum_eq_subsetPackingNum_univ]
  rcases exists_subsetPacking G Finset.univ with ⟨P, _, hP, hcard⟩
  exact ⟨P, hP, hcard⟩

lemma subsetPackingNum_le_packingNum (S : Finset V) :
    subsetPackingNum G S ≤ packingNum G := by
  rw [packingNum_eq_subsetPackingNum_univ]
  exact subsetPackingNum_mono G (Finset.subset_univ S)

/-- Fundamental hierarchy bound: `k * ρ(G) ≤ ρ^{{k}}(G)`. -/
theorem mul_packingNum_le_kPackingNum (k : ℕ) : k * packingNum G ≤ kPackingNum G k := by
  rcases exists_kPackingFn G 1 with ⟨f, hf, hsum⟩
  let f' : V → ℕ := fun u => k * f u
  have hf' : IsKPackingFn G k f' := by
    intro v
    calc ∑ u ∈ closedNbr G v, f' u
        = k * ∑ u ∈ closedNbr G v, f u := (Finset.mul_sum _ _ _).symm
      _ ≤ k * 1 := Nat.mul_le_mul_left k (hf v)
      _ = k := Nat.mul_one k
  have hsum' : ∑ u : V, f' u = k * packingNum G := by
    rw [packingNum, ← hsum, ← Finset.mul_sum]
  rw [← hsum']
  exact le_kPackingNum G hf'

/-- `2 * ρ(G) ≤ ρ^{{2}}(G)`. -/
theorem two_mul_packingNum_le_twoPackingNum : 2 * packingNum G ≤ twoPackingNum G :=
  mul_packingNum_le_kPackingNum G 2

end KPackingAndKDom

end VizingBound
