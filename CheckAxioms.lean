module

public import VizingBound

/-!
# Comprehensive Axiom Audit for `VizingBound`

Every headline theorem MUST depend ONLY on the three standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` — ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
ZERO `Lean.trustCompiler`, ZERO external axioms!
-/

-- Fundamental bounds (`VizingBound/Basic.lean`)
#print axioms VizingBound.kPackingNum_le_mul_domNum
#print axioms VizingBound.packingNum_le_domNum
#print axioms VizingBound.twoPackingNum_le_two_mul_domNum
#print axioms VizingBound.mul_packingNum_le_kPackingNum
#print axioms VizingBound.two_mul_packingNum_le_twoPackingNum

-- Self-contained subset-domination lemmas & König's theorem (`VizingBound/SubsetDom.lean`)
#print axioms VizingBound.bresar_subsetDom_lemma
#print axioms VizingBound.konig_bipartite_matching
#print axioms VizingBound.steiner_lemma_2_1
#print axioms VizingBound.steiner_lemma_2_3
#print axioms VizingBound.subsetDom_miracle_lemma

-- Self-contained Hou–Lu (2009) & Steiner Corollary 3.3 (`VizingBound/HouLu.lean`)
#print axioms VizingBound.hou_lu_bound
#print axioms VizingBound.steiner_cor_3_3
#print axioms VizingBound.steiner_cor_3_3_real

-- Theorem A: Asymmetric Randomized Two-Packing Decomposition (`VizingBound/RandomizedPacking.lean`)
#print axioms VizingBound.per_vertex_ineq_1
#print axioms VizingBound.per_vertex_ineq_2
#print axioms VizingBound.per_vertex_ineq_3
#print axioms VizingBound.leftover_ineq_4
#print axioms VizingBound.theorem_A_asymmetric_bound

-- Main World-Record Theorem & 4D Optimization (`VizingBound/Optimization.lean`)
#print axioms VizingBound.four_dim_optimization
#print axioms VizingBound.vizing_world_record
#print axioms VizingBound.vizing_world_record_beats_two_thirds
#print axioms VizingBound.cOpt_decimal_bracket

-- Theorem B: 10-Vertex k=3 Obstruction (`VizingBound/Obstruction10.lean`)
#print axioms VizingBound.G10_max_nbr_in_S
#print axioms VizingBound.G10_subsetDomNum
#print axioms VizingBound.G10_domNum
#print axioms VizingBound.G10_packingNum
#print axioms VizingBound.G10_twoPackingNum
#print axioms VizingBound.G10_threePackingNum
#print axioms VizingBound.G10_fracDom_exact
#print axioms VizingBound.G10_refutes_k3_packing_ineq
#print axioms VizingBound.G10_refutes_fractional_k3_ineq
#print axioms VizingBound.G10_k3_hierarchy_slope_obstruction
