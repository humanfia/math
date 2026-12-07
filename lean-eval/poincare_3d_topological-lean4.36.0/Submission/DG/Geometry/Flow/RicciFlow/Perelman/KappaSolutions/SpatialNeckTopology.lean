-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Ends/ComplementComponents.lean, DifferentialGeometry/Topology/SphereSeparation/EuclideanComplementCompactSide.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarCompactSides.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckTopology.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Ends.FiniteEnds
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Submission.DG.Topology.SphereSeparation.BicollarComponents
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeck
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.EqualDimensionImmersion
import Submission.DG.Topology.SphereSeparation.BicollarLineReparametrization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Ends/ComplementComponents.lean ======
section


set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Topology

private theorem connectedComponentIn_eq_of_open_partition
    {X : Type*} [TopologicalSpace X] {S B E : Set X}
    (hB : IsConnected B) (hBopen : IsOpen B) (hEopen : IsOpen E)
    (hdisjoint : Disjoint B E) (hunion : B ∪ E = Sᶜ)
    {b : X} (hb : b ∈ B) : connectedComponentIn Sᶜ b = B := by
  have hBsub : B ⊆ Sᶜ := by
    rw [← hunion]
    exact subset_union_left
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hBopen hEopen hdisjoint
    · rw [hunion]
      exact connectedComponentIn_subset Sᶜ b
    · exact ⟨b, mem_connectedComponentIn (hBsub hb), hb⟩
  · exact hB.isPreconnected.subset_connectedComponentIn hb hBsub

theorem exactly_one_compact_closure_of_not_hasAtLeastEnds_two
    {X : Type*} [TopologicalSpace X] [NoncompactSpace X]
    (hends : ¬ HasAtLeastEnds X 2)
    {S B E : Set X} (hS : IsCompact S)
    (hB : IsConnected B) (hE : IsConnected E)
    (hBopen : IsOpen B) (hEopen : IsOpen E)
    (hdisjoint : Disjoint B E) (hunion : B ∪ E = Sᶜ) :
    (IsCompact (closure B) ∧ ¬ IsCompact (closure E)) ∨
      (IsCompact (closure E) ∧ ¬ IsCompact (closure B)) := by
  classical
  obtain ⟨b, hb⟩ := hB.nonempty
  obtain ⟨e, he⟩ := hE.nonempty
  have hbavoid : b ∉ S := by
    have hmem : b ∈ B ∪ E := Or.inl hb
    rwa [hunion] at hmem
  have heavoid : e ∉ S := by
    have hmem : e ∈ B ∪ E := Or.inr he
    rwa [hunion] at hmem
  have hcompB : connectedComponentIn Sᶜ b = B :=
    connectedComponentIn_eq_of_open_partition hB hBopen hEopen hdisjoint hunion hb
  have hcompE : connectedComponentIn Sᶜ e = E :=
    connectedComponentIn_eq_of_open_partition hE hEopen hBopen hdisjoint.symm
      ((union_comm E B).trans hunion) he
  have hne : B ≠ E := by
    intro heq
    exact Set.disjoint_left.mp hdisjoint hb (heq ▸ hb)
  have hsome : IsCompact (closure B) ∨ IsCompact (closure E) := by
    by_contra hnone
    have hBn : ¬ IsCompact (closure B) := fun h => hnone (Or.inl h)
    have hEn : ¬ IsCompact (closure E) := fun h => hnone (Or.inr h)
    apply hends
    let x : Fin 2 → X := fun i => if i = 0 then b else e
    have hcomponents (i : Fin 2) : connectedComponentIn Sᶜ (x i) =
        if i = 0 then B else E := by
      by_cases hi : i = 0
      · simpa only [x, hi, ite_true] using hcompB
      · simpa only [x, hi, ite_false] using hcompE
    refine ⟨S, hS, x, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · simpa only [x, hi, ite_true] using hbavoid
      · simpa only [x, hi, ite_false] using heavoid
    · intro i j hij
      change connectedComponentIn Sᶜ (x i) = connectedComponentIn Sᶜ (x j) at hij
      rw [hcomponents i, hcomponents j] at hij
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · exact hi.trans hj.symm
        · rw [ite_eq_left hi, ite_eq_right hj] at hij
          exact False.elim (hne hij)
      · by_cases hj : j = 0
        · rw [ite_eq_right hi, ite_eq_left hj] at hij
          exact False.elim (hne hij.symm)
        · exact (Fin.eq_one_of_ne_zero i hi).trans (Fin.eq_one_of_ne_zero j hj).symm
    · intro i
      rw [hcomponents i]
      by_cases hi : i = 0
      · rw [ite_eq_left hi]
        exact hBn
      · rw [ite_eq_right hi]
        exact hEn
  have hnotboth : ¬ (IsCompact (closure B) ∧ IsCompact (closure E)) := by
    rintro ⟨hBc, hEc⟩
    have hcover : closure B ∪ closure E ∪ S = univ := by
      apply Set.eq_univ_of_forall
      intro x
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · have hxBE : x ∈ B ∪ E := by rw [hunion]; exact hxS
        rcases hxBE with hxB | hxE
        · exact Or.inl (Or.inl (subset_closure hxB))
        · exact Or.inl (Or.inr (subset_closure hxE))
    exact noncompact_univ X (hcover ▸ (hBc.union hEc).union hS)
  rcases hsome with hBc | hEc
  · exact Or.inl ⟨hBc, fun hEc => hnotboth ⟨hBc, hEc⟩⟩
  · exact Or.inr ⟨hEc, fun hBc => hnotboth ⟨hBc, hEc⟩⟩

end DifferentialGeometry.Geometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Ends/ComplementComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/EuclideanComplementCompactSide.lean ======
section


noncomputable section

open Set Metric Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private theorem compact_closure_of_disjoint_sphere
    {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    {C : Set V} (hC : IsPreconnected C) {c : V} (hc : c ∈ C) {R : ℝ}
    (hcR : ‖c‖ < R) (havoid : Disjoint C (sphere (0 : V) R)) :
    IsCompact (closure C) := by
  have hbound : C ⊆ closedBall (0 : V) R := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by
      by_contra h
      have hRx : R < ‖x‖ := lt_of_not_ge h
      obtain ⟨y, hyC, hyR⟩ := hC.intermediate_value hc hx continuous_norm.continuousOn
        ⟨le_of_lt hcR, le_of_lt hRx⟩
      exact (Set.disjoint_left.mp havoid) hyC (by simpa [mem_sphere_iff_norm] using hyR)
    simpa [mem_closedBall, dist_zero_right] using hxR
  exact (isBounded_closedBall.subset hbound).isCompact_closure

theorem exactly_one_compact_closure_of_two_complementary_components
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ V)
    {S B E : Set V} (hS : IsCompact S)
    (hB : IsConnected B) (hE : IsConnected E)
    (hBopen : IsOpen B) (hEopen : IsOpen E) (hdisjoint : Disjoint B E)
    (hunion : B ∪ E = Sᶜ) :
    (IsCompact (closure B) ∧ ¬ IsCompact (closure E)) ∨
      (IsCompact (closure E) ∧ ¬ IsCompact (closure B)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hrank : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (by omega : 1 < Module.finrank ℝ V)
  obtain ⟨b, hb⟩ := hB.nonempty
  obtain ⟨e, he⟩ := hE.nonempty
  have hcompact : IsCompact (S ∪ ({b} ∪ {e})) :=
    hS.union (isCompact_singleton.union isCompact_singleton)
  obtain ⟨R, hRpos, hR⟩ :=
    hcompact.isBounded.subset_ball_lt 0 (0 : V)
  have hbR : ‖b‖ < R := by
    simpa [mem_ball, dist_zero_right] using hR (Or.inr (Or.inl (mem_singleton b)))
  have heR : ‖e‖ < R := by
    simpa [mem_ball, dist_zero_right] using hR (Or.inr (Or.inr (mem_singleton e)))
  have hSball : S ⊆ ball (0 : V) R := by
    intro s hs
    exact hR (Or.inl hs)
  have hsphereSub : sphere (0 : V) R ⊆ B ∪ E := by
    intro x hx
    rw [hunion]
    intro hxS
    have hxlt : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hSball hxS
    have hxeq : ‖x‖ = R := by simpa [mem_sphere_iff_norm] using hx
    linarith
  have hsome : IsCompact (closure B) ∨ IsCompact (closure E) := by
    rcases (isConnected_sphere hrank (0 : V) (le_of_lt hRpos)).isPreconnected.subset_or_subset
      hBopen hEopen hdisjoint hsphereSub with hsB | hsE
    · exact Or.inr (compact_closure_of_disjoint_sphere hE.isPreconnected he heR
        (hdisjoint.symm.mono_right hsB))
    · exact Or.inl (compact_closure_of_disjoint_sphere hB.isPreconnected hb hbR
        (hdisjoint.mono_right hsE))
  have hnotboth : ¬ (IsCompact (closure B) ∧ IsCompact (closure E)) := by
    rintro ⟨hBc, hEc⟩
    have hcover : closure B ∪ closure E ∪ S = univ := by
      apply Set.eq_univ_of_forall
      intro x
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · have hxBE : x ∈ B ∪ E := by rw [hunion]; exact hxS
        rcases hxBE with hxB | hxE
        · exact Or.inl (Or.inl (subset_closure hxB))
        · exact Or.inl (Or.inr (subset_closure hxE))
    exact noncompact_univ V (hcover ▸ (hBc.union hEc).union hS)
  rcases hsome with hBc | hEc
  · exact Or.inl ⟨hBc, fun hEc => hnotboth ⟨hBc, hEc⟩⟩
  · exact Or.inr ⟨hEc, fun hBc => hnotboth ⟨hBc, hEc⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/EuclideanComplementCompactSide.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarCompactSides.lean ======
section


noncomputable section

open Set Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private theorem closure_eq_compl_of_two_sides
    {V : Type*} [TopologicalSpace V] {C D S : Set V}
    (hdisjoint : Disjoint C D) (hunion : C ∪ D = Sᶜ)
    (hclosure : closure C = C ∪ S) : closure C = Dᶜ := by
  classical
  rw [hclosure]
  ext x
  have hu : (x ∈ C ∨ x ∈ D) ↔ x ∉ S :=
    Iff.of_eq (congrArg (fun U : Set V => x ∈ U) hunion)
  have hd : ¬ (x ∈ C ∧ x ∈ D) := fun h => Set.disjoint_left.mp hdisjoint h.1 h.2
  change (x ∈ C ∨ x ∈ S) ↔ x ∉ D
  tauto

theorem exists_bicollar_compact_end_sides
    {A M V : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ V) (e : M ≃ₜ V)
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ) :
    ∃ B E : Set M,
      IsConnected B ∧ IsConnected E ∧ IsOpen B ∧ IsOpen E ∧ Disjoint B E ∧
      B ∪ E = (range (fun y => φ (y, 0)))ᶜ ∧
      IsCompact (closure B) ∧ ¬ IsCompact (closure E) ∧
      closure B = B ∪ range (fun y => φ (y, 0)) ∧
      interior (closure B) = B ∧
      frontier (closure B) = range (fun y => φ (y, 0)) ∧
      frontier E = range (fun y => φ (y, 0)) ∧
      (((∀ y z, z < 0 → φ (y, z) ∈ B) ∧ (∀ y z, 0 < z → φ (y, z) ∈ E)) ∨
       ((∀ y z, z < 0 → φ (y, z) ∈ E) ∧ (∀ y z, 0 < z → φ (y, z) ∈ B))) := by
  classical
  let q : A × ℝ → V := e ∘ φ
  have hq : IsOpenEmbedding q := e.isOpenEmbedding.comp hφ
  let S : Set V := range (fun y => q (y, 0))
  have hS : IsCompact S := isCompact_range
    (hq.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨C, D, hC, hD, hCop, hDop, hCD, hCDunion, hCf, hDf, hCcl, hDcl,
    _hcomponents, hnegative, hpositive⟩ := bicollar_complement_components q hq
  have horiented : ∃ C D : Set V,
      IsConnected C ∧ IsConnected D ∧ IsOpen C ∧ IsOpen D ∧ Disjoint C D ∧
      C ∪ D = Sᶜ ∧ IsCompact (closure C) ∧ ¬ IsCompact (closure D) ∧
      frontier C = S ∧ frontier D = S ∧ closure C = C ∪ S ∧ closure D = D ∪ S ∧
      (((∀ y z, z < 0 → q (y, z) ∈ C) ∧ (∀ y z, 0 < z → q (y, z) ∈ D)) ∨
       ((∀ y z, z < 0 → q (y, z) ∈ D) ∧ (∀ y z, 0 < z → q (y, z) ∈ C))) := by
    rcases exactly_one_compact_closure_of_two_complementary_components hdim hS
      hC hD hCop hDop hCD hCDunion with hcompact | hcompact
    · exact ⟨C, D, hC, hD, hCop, hDop, hCD, hCDunion, hcompact.1, hcompact.2,
        hCf, hDf, hCcl, hDcl, Or.inl ⟨hnegative, hpositive⟩⟩
    · exact ⟨D, C, hD, hC, hDop, hCop, hCD.symm, (union_comm D C).trans hCDunion,
        hcompact.1, hcompact.2, hDf, hCf, hDcl, hCcl, Or.inr ⟨hnegative, hpositive⟩⟩
  obtain ⟨C, D, hC, hD, hCop, hDop, hCD, hCDunion, hCc, hDnc, _hCf, hDf,
    hCcl, hDcl, hsign⟩ := horiented
  have hCcompl : closure C = Dᶜ := closure_eq_compl_of_two_sides hCD hCDunion hCcl
  have hDcompl : closure D = Cᶜ := closure_eq_compl_of_two_sides hCD.symm
    ((union_comm D C).trans hCDunion) hDcl
  have hCint : interior (closure C) = C := by
    rw [hCcompl, interior_compl, hDcompl, compl_compl]
  have hCfront : frontier (closure C) = S := by
    rw [hCcompl, frontier_compl, hDf]
  have hcentral : e ⁻¹' S = range (fun y => φ (y, 0)) := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, e.injective hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
  refine ⟨e ⁻¹' C, e ⁻¹' D, e.isConnected_preimage.mpr hC,
    e.isConnected_preimage.mpr hD, e.isOpen_preimage.mpr hCop,
    e.isOpen_preimage.mpr hDop, hCD.preimage e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← preimage_union, hCDunion, preimage_compl, hcentral]
  · rw [← e.preimage_closure]
    exact e.isCompact_preimage.mpr hCc
  · rw [← e.preimage_closure]
    exact fun h => hDnc (e.isCompact_preimage.mp h)
  · rw [← e.preimage_closure, hCcl, preimage_union, hcentral]
  · rw [← e.preimage_closure, ← e.preimage_interior, hCint]
  · rw [← e.preimage_closure, ← e.preimage_frontier, hCfront, hcentral]
  · rw [← e.preimage_frontier, hDf, hcentral]
  · exact hsign

open DifferentialGeometry.Geometry.Topology in
theorem exists_bicollar_compact_end_sides_of_homotopic_disjoint
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [LocallyConnectedSpace M]
    [NoncompactSpace M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ)
    (r : C(M, M)) (hr : ContinuousMap.Homotopic r (ContinuousMap.id M))
    (hdisjoint : Disjoint (range r) (range (fun y => φ (y, 0))))
    (hends : ¬ DifferentialGeometry.Geometry.Topology.HasAtLeastEnds M 2) :
    ∃ B E : Set M,
      IsConnected B ∧ IsConnected E ∧ IsOpen B ∧ IsOpen E ∧ Disjoint B E ∧
      B ∪ E = (range (fun y => φ (y, 0)))ᶜ ∧
      IsCompact (closure B) ∧ ¬ IsCompact (closure E) ∧
      closure B = B ∪ range (fun y => φ (y, 0)) ∧
      interior (closure B) = B ∧
      frontier (closure B) = range (fun y => φ (y, 0)) ∧
      frontier E = range (fun y => φ (y, 0)) ∧
      (((∀ y z, z < 0 → φ (y, z) ∈ B) ∧ (∀ y z, 0 < z → φ (y, z) ∈ E)) ∨
       ((∀ y z, z < 0 → φ (y, z) ∈ E) ∧ (∀ y z, 0 < z → φ (y, z) ∈ B))) := by
  classical
  let S : Set M := range (fun y => φ (y, 0))
  have hS : IsCompact S := isCompact_range
    (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨C, D, hC, hD, hCop, hDop, hCD, hCDunion, hCf, hDf, hCcl, hDcl,
    _hcomponents, hnegative, hpositive⟩ :=
      bicollar_complement_components_of_homotopic_disjoint φ hφ r hr hdisjoint
  have horiented : ∃ C D : Set M,
      IsConnected C ∧ IsConnected D ∧ IsOpen C ∧ IsOpen D ∧ Disjoint C D ∧
      C ∪ D = Sᶜ ∧ IsCompact (closure C) ∧ ¬ IsCompact (closure D) ∧
      frontier C = S ∧ frontier D = S ∧ closure C = C ∪ S ∧ closure D = D ∪ S ∧
      (((∀ y z, z < 0 → φ (y, z) ∈ C) ∧ (∀ y z, 0 < z → φ (y, z) ∈ D)) ∨
       ((∀ y z, z < 0 → φ (y, z) ∈ D) ∧ (∀ y z, 0 < z → φ (y, z) ∈ C))) := by
    rcases exactly_one_compact_closure_of_not_hasAtLeastEnds_two hends hS
        hC hD hCop hDop hCD hCDunion with hcompact | hcompact
    · exact ⟨C, D, hC, hD, hCop, hDop, hCD, hCDunion, hcompact.1, hcompact.2,
        hCf, hDf, hCcl, hDcl, Or.inl ⟨hnegative, hpositive⟩⟩
    · exact ⟨D, C, hD, hC, hDop, hCop, hCD.symm, (union_comm D C).trans hCDunion,
        hcompact.1, hcompact.2, hDf, hCf, hDcl, hCcl, Or.inr ⟨hnegative, hpositive⟩⟩
  obtain ⟨C, D, hC, hD, hCop, hDop, hCD, hCDunion, hCc, hDnc, _hCf, hDf,
    hCcl, hDcl, hsign⟩ := horiented
  have hCcompl : closure C = Dᶜ := closure_eq_compl_of_two_sides hCD hCDunion hCcl
  have hDcompl : closure D = Cᶜ := closure_eq_compl_of_two_sides hCD.symm
    ((union_comm D C).trans hCDunion) hDcl
  have hCint : interior (closure C) = C := by
    rw [hCcompl, interior_compl, hDcompl, compl_compl]
  have hCfront : frontier (closure C) = S := by
    rw [hCcompl, frontier_compl, hDf]
  exact ⟨C, D, hC, hD, hCop, hDop, hCD, hCDunion, hCc, hDnc, hCcl,
    hCint, hCfront, hDf, hsign⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarCompactSides.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckTopology.lean ======
section


set_option autoImplicit false

noncomputable section

open Manifold Set
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance spatialTopologySphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private local instance spatialTopologySphereConnected : ConnectedSpace SpatialNeckSphere := by
  apply Subtype.connectedSpace
  apply isConnected_sphere
  · rw [← Module.finrank_eq_rank]
    norm_num
  · norm_num

private def spatialNeckLineHomeomorph (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    SpatialNeckCylinder ≃ₜ spatialNeckBuffer epsilon :=
  (bicollarLineHomeomorph (A := SpatialNeckSphere) (epsilon⁻¹ + 1) (by positivity)).trans
    (Homeomorph.setCongr
      (s := {p : SpatialNeckCylinder | -(epsilon⁻¹ + 1) < p.2 ∧ p.2 < epsilon⁻¹ + 1}) (by
      ext x
      change (-(epsilon⁻¹ + 1) < x.2 ∧ x.2 < epsilon⁻¹ + 1) ↔
        (-epsilon⁻¹ - 1 < x.2 ∧ x.2 < epsilon⁻¹ + 1)
      simp only [neg_add, sub_eq_add_neg]))

private theorem spatialNeckLine_center (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (y : SpatialNeckSphere) :
    spatialNeckLineHomeomorph epsilon hepsilon (y, 0) =
      spatialNeckCentralPoint epsilon hepsilon y := by
  apply Subtype.ext
  exact bicollarLineHomeomorph_center (epsilon⁻¹ + 1) (by positivity) y

private theorem spatialNeckLine_negative_iff (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (p : SpatialNeckCylinder) :
    (spatialNeckLineHomeomorph epsilon hepsilon p).val.2 < 0 ↔ p.2 < 0 :=
  bicollarLineHomeomorph_negative_iff (epsilon⁻¹ + 1) (by positivity) p.1 p.2

private theorem spatialNeckLine_positive_iff (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (p : SpatialNeckCylinder) :
    0 < (spatialNeckLineHomeomorph epsilon hepsilon p).val.2 ↔ 0 < p.2 :=
  bicollarLineHomeomorph_positive_iff (epsilon⁻¹ + 1) (by positivity) p.1 p.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

namespace SpatialNeckWitness

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

theorem embedding_isOpenEmbedding : Topology.IsOpenEmbedding W.embedding := by
  apply smoothEmbedding_isOpenEmbedding_of_finrank_eq _ W.smooth_embedding
  simpa [Module.finrank_prod] using W.dimension_three.symm

theorem compact_end_sides_of_homeomorph (e : N ≃ₜ E) :
    ∃ B U : Set N,
      IsConnected B ∧ IsConnected U ∧ IsOpen B ∧ IsOpen U ∧ Disjoint B U ∧
      B ∪ U = W.centralSphereᶜ ∧
      IsCompact (closure B) ∧ ¬ IsCompact (closure U) ∧
      closure B = B ∪ W.centralSphere ∧ interior (closure B) = B ∧
      frontier (closure B) = W.centralSphere ∧ frontier U = W.centralSphere ∧
      (((∀ x : spatialNeckBuffer epsilon, x.val.2 < 0 → W.embedding x ∈ B) ∧
        (∀ x : spatialNeckBuffer epsilon, 0 < x.val.2 → W.embedding x ∈ U)) ∨
       ((∀ x : spatialNeckBuffer epsilon, x.val.2 < 0 → W.embedding x ∈ U) ∧
        (∀ x : spatialNeckBuffer epsilon, 0 < x.val.2 → W.embedding x ∈ B))) := by
  let η := spatialNeckLineHomeomorph epsilon W.epsilon_pos
  let φ : SpatialNeckCylinder → N := W.embedding ∘ η
  have hφ : Topology.IsOpenEmbedding φ := W.embedding_isOpenEmbedding.comp η.isOpenEmbedding
  have hdim : 2 ≤ Module.finrank ℝ E := by rw [W.dimension_three]; norm_num
  obtain ⟨B, U, hB, hU, hBop, hUop, hBU, hcover, hBc, hUnc, hcl, hint, hfr, hUfr, hsides⟩ :=
    exists_bicollar_compact_end_sides hdim e φ hφ
  have hcenter : range (fun y => φ (y, 0)) = W.centralSphere := by
    rw [W.centralSphere_eq_range]
    congr 1
    funext y
    change W.embedding (η (y, 0)) = W.centralMap y
    rw [spatialNeckLine_center]
    rfl
  have hneg (T : Set N) (hT : ∀ y z, z < 0 → φ (y, z) ∈ T) :
      ∀ x : spatialNeckBuffer epsilon, x.val.2 < 0 → W.embedding x ∈ T := by
    intro x hx
    have hxs : (η (η.symm x)).val.2 < 0 := by rw [η.apply_symm_apply]; exact hx
    have ht : (η.symm x).2 < 0 :=
      (spatialNeckLine_negative_iff epsilon W.epsilon_pos (η.symm x)).mp hxs
    have hmem := hT (η.symm x).1 (η.symm x).2 ht
    change W.embedding (η (η.symm x)) ∈ T at hmem
    rwa [η.apply_symm_apply] at hmem
  have hpos (T : Set N) (hT : ∀ y z, 0 < z → φ (y, z) ∈ T) :
      ∀ x : spatialNeckBuffer epsilon, 0 < x.val.2 → W.embedding x ∈ T := by
    intro x hx
    have hxs : 0 < (η (η.symm x)).val.2 := by rw [η.apply_symm_apply]; exact hx
    have ht : 0 < (η.symm x).2 :=
      (spatialNeckLine_positive_iff epsilon W.epsilon_pos (η.symm x)).mp hxs
    have hmem := hT (η.symm x).1 (η.symm x).2 ht
    change W.embedding (η (η.symm x)) ∈ T at hmem
    rwa [η.apply_symm_apply] at hmem
  rw [hcenter] at hcover hcl hfr hUfr
  refine ⟨B, U, hB, hU, hBop, hUop, hBU, hcover, hBc, hUnc, hcl, hint, hfr, hUfr, ?_⟩
  rcases hsides with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · exact Or.inl ⟨hneg B hn, hpos U hp⟩
  · exact Or.inr ⟨hneg U hn, hpos B hp⟩

theorem compact_end_sides_of_homotopic_disjoint
    [ConnectedSpace N] [LocallyConnectedSpace N] [NoncompactSpace N]
    (r : C(N, N)) (hr : ContinuousMap.Homotopic r (ContinuousMap.id N))
    (hdisjoint : Disjoint (range r) W.centralSphere)
    (hends : ¬ DifferentialGeometry.Geometry.Topology.HasAtLeastEnds N 2) :
    ∃ B U : Set N,
      IsConnected B ∧ IsConnected U ∧ IsOpen B ∧ IsOpen U ∧ Disjoint B U ∧
      B ∪ U = W.centralSphereᶜ ∧
      IsCompact (closure B) ∧ ¬ IsCompact (closure U) ∧
      closure B = B ∪ W.centralSphere ∧ interior (closure B) = B ∧
      frontier (closure B) = W.centralSphere ∧ frontier U = W.centralSphere ∧
      (((∀ x : spatialNeckBuffer epsilon, x.val.2 < 0 → W.embedding x ∈ B) ∧
        (∀ x : spatialNeckBuffer epsilon, 0 < x.val.2 → W.embedding x ∈ U)) ∨
       ((∀ x : spatialNeckBuffer epsilon, x.val.2 < 0 → W.embedding x ∈ U) ∧
        (∀ x : spatialNeckBuffer epsilon, 0 < x.val.2 → W.embedding x ∈ B))) := by
  let η := spatialNeckLineHomeomorph epsilon W.epsilon_pos
  let φ : SpatialNeckCylinder → N := W.embedding ∘ η
  have hφ : Topology.IsOpenEmbedding φ := W.embedding_isOpenEmbedding.comp η.isOpenEmbedding
  have hcenter : range (fun y => φ (y, 0)) = W.centralSphere := by
    rw [W.centralSphere_eq_range]
    congr 1
    funext y
    change W.embedding (η (y, 0)) = W.centralMap y
    rw [spatialNeckLine_center]
    rfl
  have hdisjointφ : Disjoint (range r) (range (fun y => φ (y, 0))) := by
    rwa [hcenter]
  obtain ⟨B, U, hB, hU, hBop, hUop, hBU, hcover, hBc, hUnc, hcl, hint, hfr, hUfr, hsides⟩ :=
    exists_bicollar_compact_end_sides_of_homotopic_disjoint φ hφ r hr hdisjointφ hends
  have hneg (T : Set N) (hT : ∀ y z, z < 0 → φ (y, z) ∈ T) :
      ∀ x : spatialNeckBuffer epsilon, x.val.2 < 0 → W.embedding x ∈ T := by
    intro x hx
    have hxs : (η (η.symm x)).val.2 < 0 := by rw [η.apply_symm_apply]; exact hx
    have ht : (η.symm x).2 < 0 :=
      (spatialNeckLine_negative_iff epsilon W.epsilon_pos (η.symm x)).mp hxs
    have hmem := hT (η.symm x).1 (η.symm x).2 ht
    change W.embedding (η (η.symm x)) ∈ T at hmem
    rwa [η.apply_symm_apply] at hmem
  have hpos (T : Set N) (hT : ∀ y z, 0 < z → φ (y, z) ∈ T) :
      ∀ x : spatialNeckBuffer epsilon, 0 < x.val.2 → W.embedding x ∈ T := by
    intro x hx
    have hxs : 0 < (η (η.symm x)).val.2 := by rw [η.apply_symm_apply]; exact hx
    have ht : 0 < (η.symm x).2 :=
      (spatialNeckLine_positive_iff epsilon W.epsilon_pos (η.symm x)).mp hxs
    have hmem := hT (η.symm x).1 (η.symm x).2 ht
    change W.embedding (η (η.symm x)) ∈ T at hmem
    rwa [η.apply_symm_apply] at hmem
  rw [hcenter] at hcover hcl hfr hUfr
  refine ⟨B, U, hB, hU, hBop, hUop, hBU, hcover, hBc, hUnc, hcl, hint, hfr, hUfr, ?_⟩
  rcases hsides with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · exact Or.inl ⟨hneg B hn, hpos U hp⟩
  · exact Or.inr ⟨hneg U hn, hpos B hp⟩

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckTopology.lean ======
