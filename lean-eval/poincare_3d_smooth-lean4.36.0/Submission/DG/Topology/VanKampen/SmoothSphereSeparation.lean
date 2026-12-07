-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/VanKampen/TwoSidedCollarRetraction.lean, DifferentialGeometry/Topology/Manifold/SmoothSignedClamp.lean, DifferentialGeometry/Topology/Manifold/RegularSublevelBoundary.lean, DifferentialGeometry/Topology/VanKampen/SmoothSideDefiningFunction.lean, DifferentialGeometry/Topology/VanKampen/SmoothCollarBoundary.lean, DifferentialGeometry/Topology/VanKampen/SmoothSphereSeparation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.VanKampen.TwoSidedCollarCover
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Submission.DG.Topology.Morse.RegularLevel.Sublevel
import Mathlib.Geometry.Manifold.Submersion
import Submission.DG.Topology.Manifold.OpenSubtype
import Submission.DG.Topology.Handle.Manifold
import Submission.DG.Topology.VanKampen.SmoothTwoSidedCollarBridge
import Submission.DG.Topology.Manifold.EuclideanBoundaryCoordinates
import Submission.DG.Topology.Manifold.SmoothBoundaryAtlas
import Submission.DG.Topology.Manifold.SmoothBicollar

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/VanKampen/TwoSidedCollarRetraction.lean ======
section


set_option autoImplicit false

open Filter Topology
open scoped ContinuousMap

universe u v

namespace DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

open Set

variable {S : Type v} [TopologicalSpace S] {X : Type u} [TopologicalSpace X]
  {e : S → X} (h : TwoSidedCollar e)

include h

noncomputable def negativeRetractionValue
    [Nonempty S]
    (x : h.negativeCover) : X := by
  classical
  exact if hx : x.1 ∈ h.range then
      let p := h.homeomorphRange.symm ⟨x.1, hx⟩
      h.toFun (p.1, min p.2 0)
    else x.1

theorem negativeRetractionValue_eq_of_mem_negativeSide
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    (x : h.negativeCover) (hxN : x.1 ∈ h.negativeSide) :
    h.negativeRetractionValue x = x.1 := by
  unfold negativeRetractionValue
  split_ifs with hx
  · let p := h.homeomorphRange.symm (⟨x.1, hx⟩ : h.range)
    have hp : h.toFun p = x.1 :=
      congrArg Subtype.val (h.homeomorphRange.apply_symm_apply ⟨x.1, hx⟩)
    have ht : p.2 < 0 := by
      have := h.time_neg_of_mem_negativeSide_range (⟨x.1, hx⟩ : h.range) hxN
      change p.2 < 0 at this
      exact this
    change h.toFun (p.1, min p.2 0) = x.1
    rw [min_eq_left ht.le]
    exact hp
  · rfl

theorem negativeRetractionValue_eq_of_mem_collarSlice
    [Nonempty S]
    (x : h.negativeCover) (hx : x.1 ∈ h.collarSlice (Set.Iio 1)) :
    h.negativeRetractionValue x =
      let p := h.homeomorphRange.symm
        ⟨x.1, h.collarSlice_subset_range _ hx⟩
      h.toFun (p.1, min p.2 0) := by
  unfold negativeRetractionValue
  rw [dite_eq_left (h.collarSlice_subset_range _ hx)]

theorem continuous_negativeRetractionValue
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] :
    Continuous h.negativeRetractionValue := by
  let A : Set h.negativeCover := Subtype.val ⁻¹' h.negativeSide
  let B : Set h.negativeCover := Subtype.val ⁻¹' h.collarSlice (Set.Iio 1)
  have hA : IsOpen A := h.isOpen_negativeSide.preimage continuous_subtype_val
  have hB : IsOpen B := (h.isOpen_collarSlice isOpen_Iio).preimage continuous_subtype_val
  have hAB : A ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact x.2
  rw [← continuousOn_univ, ← hAB,
    continuousOn_union_iff_of_isOpen hA hB]
  constructor
  · exact continuous_subtype_val.continuousOn.congr fun x hx =>
      h.negativeRetractionValue_eq_of_mem_negativeSide x hx
  · rw [continuousOn_iff_continuous_domRestrict]
    let j : B → h.range := fun x =>
      ⟨x.1.1, h.collarSlice_subset_range _ x.2⟩
    have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _
    let g : B → X := fun x =>
      let p := h.homeomorphRange.symm (j x)
      h.toFun (p.1, min p.2 0)
    have hg : Continuous g := by
      apply h.isOpenEmbedding_toFun.continuous.comp
      apply Continuous.prodMk
      · exact continuous_fst.comp (h.homeomorphRange.symm.continuous.comp hj)
      · exact (continuous_snd.comp (h.homeomorphRange.symm.continuous.comp hj)).min continuous_const
    apply hg.congr
    intro x
    exact (h.negativeRetractionValue_eq_of_mem_collarSlice x.1 x.2).symm

theorem negativeRetractionValue_mem_closure
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    (x : h.negativeCover) :
    h.negativeRetractionValue x ∈ closure h.negativeSide := by
  rw [h.closure_negativeSide]
  unfold negativeRetractionValue
  split_ifs with hx
  · let p := h.homeomorphRange.symm (⟨x.1, hx⟩ : h.range)
    change h.toFun (p.1, min p.2 0) ∈ h.negativeSide ∪ Set.range e
    by_cases ht : p.2 < 0
    · exact Or.inl (by
        rw [min_eq_left ht.le]
        exact h.toFun_mem_negativeSide_of_neg p.1 ht)
    · right
      refine ⟨p.1, ?_⟩
      rw [min_eq_right (le_of_not_gt ht)]
      exact (h.zero_eq p.1).symm
  · exact Or.inl (by
      rcases x.2 with hxN | hxC
      · exact hxN
      · exact False.elim (hx (h.collarSlice_subset_range _ hxC)))

noncomputable def negativeRetraction
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] :
    C(h.negativeCover, closure h.negativeSide) where
  toFun x := ⟨h.negativeRetractionValue x, h.negativeRetractionValue_mem_closure x⟩
  continuous_toFun := h.continuous_negativeRetractionValue.subtype_mk _

theorem negativeRetractionValue_eq_of_mem_zeroSlice
    [Nonempty S]
    (x : h.negativeCover) (hxZ : x.1 ∈ Set.range e) :
    h.negativeRetractionValue x = x.1 := by
  rcases hxZ with ⟨s, hs⟩
  have hxC : x.1 ∈ h.collarSlice (Set.Iio 1) :=
    ⟨(s, 0), ⟨trivial, by norm_num⟩, (h.zero_eq s).trans hs⟩
  have hxR : x.1 ∈ h.range := h.collarSlice_subset_range _ hxC
  unfold negativeRetractionValue
  rw [dite_eq_left hxR]
  let p := h.homeomorphRange.symm
    (⟨x.1, hxR⟩ : h.range)
  have hpval : h.toFun p = x.1 :=
    congrArg Subtype.val
      (h.homeomorphRange.apply_symm_apply
        (⟨x.1, hxR⟩ : h.range))
  have hp : p = (s, 0) := by
    apply h.isOpenEmbedding_toFun.injective
    rw [hpval, h.zero_eq, hs]
  change h.toFun (p.1, min p.2 0) = x.1
  rw [hp]
  simp only [min_self]
  exact (h.zero_eq s).trans hs

theorem negativeRetraction_comp_inclusion
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] :
    h.negativeRetraction.comp h.negativeClosureInclusion =
      ContinuousMap.id (closure h.negativeSide) := by
  ext x
  change h.negativeRetractionValue (h.negativeClosureInclusion x) = x.1
  have hx : x.1 ∈ h.negativeSide ∪ Set.range e :=
    (Set.ext_iff.mp h.closure_negativeSide x.1).mp x.2
  rcases hx with hxN | hxZ
  · exact h.negativeRetractionValue_eq_of_mem_negativeSide _ hxN
  · exact h.negativeRetractionValue_eq_of_mem_zeroSlice _ hxZ

noncomputable def positiveRetractionValue
    [Nonempty S]
    (x : h.positiveCover) : X := by
  classical
  exact if hx : x.1 ∈ h.range then
      let p := h.homeomorphRange.symm ⟨x.1, hx⟩
      h.toFun (p.1, max p.2 0)
    else x.1

theorem positiveRetractionValue_eq_of_mem_positiveSide
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    (x : h.positiveCover) (hxP : x.1 ∈ h.positiveSide) :
    h.positiveRetractionValue x = x.1 := by
  unfold positiveRetractionValue
  split_ifs with hx
  · let p := h.homeomorphRange.symm (⟨x.1, hx⟩ : h.range)
    have hp : h.toFun p = x.1 :=
      congrArg Subtype.val (h.homeomorphRange.apply_symm_apply ⟨x.1, hx⟩)
    have ht : 0 < p.2 := by
      have := h.time_pos_of_mem_positiveSide_range (⟨x.1, hx⟩ : h.range) hxP
      change 0 < p.2 at this
      exact this
    change h.toFun (p.1, max p.2 0) = x.1
    rw [max_eq_left ht.le]
    exact hp
  · rfl

theorem positiveRetractionValue_eq_of_mem_collarSlice
    [Nonempty S]
    (x : h.positiveCover) (hx : x.1 ∈ h.collarSlice (Set.Ioi (-1))) :
    h.positiveRetractionValue x =
      let p := h.homeomorphRange.symm
        ⟨x.1, h.collarSlice_subset_range _ hx⟩
      h.toFun (p.1, max p.2 0) := by
  unfold positiveRetractionValue
  rw [dite_eq_left (h.collarSlice_subset_range _ hx)]

theorem continuous_positiveRetractionValue
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] :
    Continuous h.positiveRetractionValue := by
  let A : Set h.positiveCover := Subtype.val ⁻¹' h.positiveSide
  let B : Set h.positiveCover := Subtype.val ⁻¹' h.collarSlice (Set.Ioi (-1))
  have hA : IsOpen A := h.isOpen_positiveSide.preimage continuous_subtype_val
  have hB : IsOpen B := (h.isOpen_collarSlice isOpen_Ioi).preimage continuous_subtype_val
  have hAB : A ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact x.2
  rw [← continuousOn_univ, ← hAB,
    continuousOn_union_iff_of_isOpen hA hB]
  constructor
  · exact continuous_subtype_val.continuousOn.congr fun x hx =>
      h.positiveRetractionValue_eq_of_mem_positiveSide x hx
  · rw [continuousOn_iff_continuous_domRestrict]
    let j : B → h.range := fun x =>
      ⟨x.1.1, h.collarSlice_subset_range _ x.2⟩
    have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _
    let g : B → X := fun x =>
      let p := h.homeomorphRange.symm (j x)
      h.toFun (p.1, max p.2 0)
    have hg : Continuous g := by
      apply h.isOpenEmbedding_toFun.continuous.comp
      apply Continuous.prodMk
      · exact continuous_fst.comp (h.homeomorphRange.symm.continuous.comp hj)
      · exact (continuous_snd.comp (h.homeomorphRange.symm.continuous.comp hj)).max continuous_const
    apply hg.congr
    intro x
    exact (h.positiveRetractionValue_eq_of_mem_collarSlice x.1 x.2).symm

theorem positiveRetractionValue_mem_closure
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    (x : h.positiveCover) :
    h.positiveRetractionValue x ∈ closure h.positiveSide := by
  rw [h.closure_positiveSide]
  unfold positiveRetractionValue
  split_ifs with hx
  · let p := h.homeomorphRange.symm (⟨x.1, hx⟩ : h.range)
    change h.toFun (p.1, max p.2 0) ∈ h.positiveSide ∪ Set.range e
    by_cases ht : 0 < p.2
    · exact Or.inl (by
        rw [max_eq_left ht.le]
        exact h.toFun_mem_positiveSide_of_pos p.1 ht)
    · right
      refine ⟨p.1, ?_⟩
      rw [max_eq_right (le_of_not_gt ht)]
      exact (h.zero_eq p.1).symm
  · exact Or.inl (by
      rcases x.2 with hxP | hxC
      · exact hxP
      · exact False.elim (hx (h.collarSlice_subset_range _ hxC)))

noncomputable def positiveRetraction
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] :
    C(h.positiveCover, closure h.positiveSide) where
  toFun x := ⟨h.positiveRetractionValue x, h.positiveRetractionValue_mem_closure x⟩
  continuous_toFun := h.continuous_positiveRetractionValue.subtype_mk _

theorem positiveRetractionValue_eq_of_mem_zeroSlice
    [Nonempty S]
    (x : h.positiveCover) (hxZ : x.1 ∈ Set.range e) :
    h.positiveRetractionValue x = x.1 := by
  rcases hxZ with ⟨s, hs⟩
  have hxC : x.1 ∈ h.collarSlice (Set.Ioi (-1)) :=
    ⟨(s, 0), ⟨trivial, by norm_num⟩, (h.zero_eq s).trans hs⟩
  have hxR : x.1 ∈ h.range := h.collarSlice_subset_range _ hxC
  unfold positiveRetractionValue
  rw [dite_eq_left hxR]
  let p := h.homeomorphRange.symm
    (⟨x.1, hxR⟩ : h.range)
  have hpval : h.toFun p = x.1 :=
    congrArg Subtype.val
      (h.homeomorphRange.apply_symm_apply
        (⟨x.1, hxR⟩ : h.range))
  have hp : p = (s, 0) := by
    apply h.isOpenEmbedding_toFun.injective
    rw [hpval, h.zero_eq, hs]
  change h.toFun (p.1, max p.2 0) = x.1
  rw [hp]
  simp only [max_self]
  exact (h.zero_eq s).trans hs

theorem positiveRetraction_comp_inclusion
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] :
    h.positiveRetraction.comp h.positiveClosureInclusion =
      ContinuousMap.id (closure h.positiveSide) := by
  ext x
  change h.positiveRetractionValue (h.positiveClosureInclusion x) = x.1
  have hx : x.1 ∈ h.positiveSide ∪ Set.range e :=
    (Set.ext_iff.mp h.closure_positiveSide x.1).mp x.2
  rcases hx with hxP | hxZ
  · exact h.positiveRetractionValue_eq_of_mem_positiveSide _ hxP
  · exact h.positiveRetractionValue_eq_of_mem_zeroSlice _ hxZ

noncomputable def sideRetractions
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] :
    SideRetractions h where
  negative := h.negativeRetraction
  negative_comp_inclusion := h.negativeRetraction_comp_inclusion
  positive := h.positiveRetraction
  positive_comp_inclusion := h.positiveRetraction_comp_inclusion

theorem simplyConnectedSpace_closure_sides
    [CompactSpace S] [Nonempty S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] [SimplyConnectedSpace S] :
    SimplyConnectedSpace (closure h.negativeSide) ∧
      SimplyConnectedSpace (closure h.positiveSide) :=
  h.simplyConnectedSpace_closure_sides_of_retractions h.sideRetractions

end DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
end
-- ====== end DifferentialGeometry/Topology/VanKampen/TwoSidedCollarRetraction.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothSignedClamp.lean ======
section


set_option autoImplicit false

open Set Topology
open scoped ContDiff Topology

noncomputable section

namespace DifferentialGeometry.Topology

def signedClampBump (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : ℝ) where
  rIn := a / 3
  rOut := 2 * a / 3
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

noncomputable def smoothSignedClamp (a : ℝ) (ha : 0 < a) (t : ℝ) : ℝ :=
  t * signedClampBump a ha t +
    Real.smoothTransition ((t - a / 3) / (a / 3)) -
      Real.smoothTransition ((-t - a / 3) / (a / 3))

theorem contDiff_smoothSignedClamp (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (smoothSignedClamp a ha) := by
  unfold smoothSignedClamp
  have hpos : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition ((t - a / 3) / (a / 3))) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (a / 3))
  have hneg : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition ((-t - a / 3) / (a / 3))) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_id.neg.sub contDiff_const).div_const (a / 3))
  exact ((contDiff_id.mul (signedClampBump a ha).contDiff).add hpos).sub hneg

theorem smoothSignedClamp_eq_self_of_abs_le_third
    (a : ℝ) (ha : 0 < a) {t : ℝ} (ht : |t| ≤ a / 3) :
    smoothSignedClamp a ha t = t := by
  have ht_mem : t ∈ Metric.closedBall (0 : ℝ) (signedClampBump a ha).rIn := by
    simpa [signedClampBump, Real.dist_eq] using ht
  have hpos : (t - a / 3) / (a / 3) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_trans (le_abs_self t) ht)) (by positivity)
  have hneg : (-t - a / 3) / (a / 3) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [sub_nonpos]
    exact le_trans (neg_le_abs t) ht
  simp [smoothSignedClamp, (signedClampBump a ha).one_of_mem_closedBall ht_mem,
    Real.smoothTransition.zero_of_nonpos hpos,
    Real.smoothTransition.zero_of_nonpos hneg]

theorem smoothSignedClamp_eq_one_of_two_thirds_le
    (a : ℝ) (ha : 0 < a) {t : ℝ} (ht : 2 * a / 3 ≤ t) :
    smoothSignedClamp a ha t = 1 := by
  have hb : signedClampBump a ha t = 0 := by
    apply (signedClampBump a ha).zero_of_le_dist
    simpa [signedClampBump, Real.dist_eq, abs_of_nonneg (le_trans (by positivity) ht)] using ht
  have hpos : 1 ≤ (t - a / 3) / (a / 3) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hneg : (-t - a / 3) / (a / 3) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    linarith
  simp [smoothSignedClamp, hb, Real.smoothTransition.one_of_one_le hpos,
    Real.smoothTransition.zero_of_nonpos hneg]

theorem smoothSignedClamp_neg (a : ℝ) (ha : 0 < a) (t : ℝ) :
    smoothSignedClamp a ha (-t) = -smoothSignedClamp a ha t := by
  unfold smoothSignedClamp
  rw [(signedClampBump a ha).neg]
  simp only [neg_neg]
  ring

theorem smoothSignedClamp_eq_neg_one_of_le_neg_two_thirds
    (a : ℝ) (ha : 0 < a) {t : ℝ} (ht : t ≤ -(2 * a / 3)) :
    smoothSignedClamp a ha t = -1 := by
  rw [show t = -(-t) by ring, smoothSignedClamp_neg]
  rw [smoothSignedClamp_eq_one_of_two_thirds_le a ha (by linarith)]

theorem smoothSignedClamp_pos_of_pos
    (a : ℝ) (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    0 < smoothSignedClamp a ha t := by
  rcases le_or_gt (2 * a / 3) t with houter | hinner
  · rw [smoothSignedClamp_eq_one_of_two_thirds_le a ha houter]
    norm_num
  · have hb : 0 < signedClampBump a ha t := by
      apply (signedClampBump a ha).pos_of_mem_ball
      simpa [signedClampBump, Real.dist_eq, abs_of_pos ht] using hinner
    have hneg : Real.smoothTransition ((-t - a / 3) / (a / 3)) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      linarith
    have htransition : 0 ≤ Real.smoothTransition ((t - a / 3) / (a / 3)) :=
      Real.smoothTransition.nonneg _
    unfold smoothSignedClamp
    rw [hneg]
    nlinarith

theorem smoothSignedClamp_neg_of_neg
    (a : ℝ) (ha : 0 < a) {t : ℝ} (ht : t < 0) :
    smoothSignedClamp a ha t < 0 := by
  rw [show t = -(-t) by ring, smoothSignedClamp_neg]
  exact neg_neg_of_pos (smoothSignedClamp_pos_of_pos a ha (by linarith))

theorem smoothSignedClamp_pos_iff (a : ℝ) (ha : 0 < a) (t : ℝ) :
    0 < smoothSignedClamp a ha t ↔ 0 < t := by
  constructor
  · intro hclamp
    by_contra hnot
    have ht : t ≤ 0 := le_of_not_gt hnot
    rcases ht.eq_or_lt with rfl | ht
    · have hzero := smoothSignedClamp_eq_self_of_abs_le_third a ha
          (t := 0) (by simpa only [abs_zero] using (show 0 ≤ a / 3 by positivity))
      linarith
    · linarith [smoothSignedClamp_neg_of_neg a ha ht]
  · exact smoothSignedClamp_pos_of_pos a ha

theorem smoothSignedClamp_neg_iff (a : ℝ) (ha : 0 < a) (t : ℝ) :
    smoothSignedClamp a ha t < 0 ↔ t < 0 := by
  calc
    smoothSignedClamp a ha t < 0 ↔ 0 < -smoothSignedClamp a ha t := neg_pos.symm
    _ ↔ 0 < smoothSignedClamp a ha (-t) := by rw [smoothSignedClamp_neg]
    _ ↔ 0 < -t := smoothSignedClamp_pos_iff a ha (-t)
    _ ↔ t < 0 := neg_pos

theorem smoothSignedClamp_nonpos_iff (a : ℝ) (ha : 0 < a) (t : ℝ) :
    smoothSignedClamp a ha t ≤ 0 ↔ t ≤ 0 := by
  simpa only [not_lt] using not_congr (smoothSignedClamp_pos_iff a ha t)

theorem smoothSignedClamp_eq_zero_iff (a : ℝ) (ha : 0 < a) (t : ℝ) :
    smoothSignedClamp a ha t = 0 ↔ t = 0 := by
  constructor
  · intro hzero
    apply le_antisymm
    · exact (smoothSignedClamp_nonpos_iff a ha t).mp hzero.le
    · have : smoothSignedClamp a ha (-t) ≤ 0 := by
        rw [smoothSignedClamp_neg, neg_nonpos]
        exact hzero.ge
      linarith [(smoothSignedClamp_nonpos_iff a ha (-t)).mp this]
  · rintro rfl
    exact smoothSignedClamp_eq_self_of_abs_le_third a ha
      (by simpa only [abs_zero] using (show 0 ≤ a / 3 by positivity))

theorem hasDerivAt_smoothSignedClamp_zero (a : ℝ) (ha : 0 < a) :
    HasDerivAt (smoothSignedClamp a ha) 1 0 := by
  apply (hasDerivAt_id (x := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < a / 3 by positivity)] with t ht
  apply smoothSignedClamp_eq_self_of_abs_le_third a ha
  have habs : |t| < a / 3 := by simpa [Real.dist_eq] using ht
  exact habs.le

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothSignedClamp.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/RegularSublevelBoundary.lean ======
section


set_option autoImplicit false

open Set
open scoped Manifold Topology

noncomputable section

namespace DifferentialGeometry.Topology.Morse

variable {m : ℕ} {H : Type} [TopologicalSpace H]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)

theorem manifoldSublevelBoundary_iff_mem_levelSet [I.Boundaryless]
    [IsManifold I (⊤ : WithTop ℕ∞) M]
    (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
    (x : SublevelSpace f a) :
    @ModelWithCorners.IsBoundaryPoint ℝ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (SublevelSpace f a) _ (manifoldSublevelChartedSpace I f a hf hreg) x ↔
      f x.1 = a := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (SublevelSpace f a) :=
    manifoldSublevelChartedSpace I f a hf hreg
  rw [@ModelWithCorners.isBoundaryPoint_iff ℝ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (SublevelSpace f a) _ (manifoldSublevelChartedSpace I f a hf hreg)]
  rw [frontier_morseHalfSpace_range]
  constructor
  · intro hx
    by_contra hxne
    have hlt : f x.1 < a := lt_of_le_of_ne (show f x.1 ≤ a from x.2) hxne
    have hchart : chartAt (MorseHalfSpace m) x =
        manifoldSublevelInteriorChart I f a x hlt hf := by
      change (if h : f x.1 = a then manifoldSublevelBoundaryChart I f a x h hf hreg
        else manifoldSublevelInteriorChart I f a x
          (lt_of_le_of_ne (show f x.1 ≤ a from x.2) h) hf) =
        manifoldSublevelInteriorChart I f a x hlt hf
      rw [dite_eq_right hxne]
    change (chartAt (MorseHalfSpace m) x).extend
      (morseModelWithCornersHalfSpace m) x ∈
        {w : MorseModel (m + 1) | w (Fin.last m) = 0} at hx
    rw [hchart] at hx
    have hpos := manifoldSublevelInteriorChart_extend_last_pos I f a hf x hlt
    have hzero :
        (manifoldSublevelInteriorChart I f a x hlt hf).extend
          (morseModelWithCornersHalfSpace m) x (Fin.last m) = 0 := by
      change (manifoldSublevelInteriorChart I f a x hlt hf).extend
        (morseModelWithCornersHalfSpace m) x ∈
          {w : MorseModel (m + 1) | w (Fin.last m) = 0} at hx
      exact hx
    rw [OpenPartialHomeomorph.extend_coe] at hzero
    change (manifoldSublevelInteriorChart I f a x hlt hf x :
      MorseModel (m + 1)) (Fin.last m) = 0 at hzero
    linarith
  · intro hx
    have hchart : chartAt (MorseHalfSpace m) x =
        manifoldSublevelBoundaryChart I f a x hx hf hreg := by
      change (if h : f x.1 = a then manifoldSublevelBoundaryChart I f a x h hf hreg
        else manifoldSublevelInteriorChart I f a x
          (lt_of_le_of_ne (show f x.1 ≤ a from x.2) h) hf) =
        manifoldSublevelBoundaryChart I f a x hx hf hreg
      rw [dite_eq_left hx]
    change (chartAt (MorseHalfSpace m) x).extend
      (morseModelWithCornersHalfSpace m) x ∈
        {w : MorseModel (m + 1) | w (Fin.last m) = 0}
    rw [hchart]
    have hzero := manifoldSublevelBoundaryChart_extend_last_zero I f a hf hreg x hx
    change (manifoldSublevelBoundaryChart I f a x hx hf hreg x :
      MorseModel (m + 1)) (Fin.last m) = 0
    exact hzero

end DifferentialGeometry.Topology.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/RegularSublevelBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/SmoothSideDefiningFunction.lean ======
section


set_option autoImplicit false

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace DifferentialGeometry.Topology.SmoothTwoSidedCollar

open DifferentialGeometry.Topology.Morse

variable
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type} [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {S : Type} [TopologicalSpace S] [ChartedSpace H S]
    {M : Type} [TopologicalSpace M] [ChartedSpace G M]
    {e : S → M} (h : SmoothTwoSidedCollar I J e)

noncomputable def finiteTime (x : h.neighborhood) : ℝ :=
  ((h.toDiffeomorph.symm x).2 : ℝ)

theorem contMDiff_finiteTime :
    ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞ h.finiteTime := by
  exact contMDiff_subtype_val.comp (contMDiff_snd.comp h.toDiffeomorph.symm.contMDiff)

noncomputable def collarSignedValue (x : h.neighborhood) : ℝ :=
  smoothSignedClamp h.radius h.radius_pos (h.finiteTime x)

theorem contMDiff_collarSignedValue :
    ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞ h.collarSignedValue := by
  exact (contDiff_smoothSignedClamp h.radius h.radius_pos).contMDiff.comp
    h.contMDiff_finiteTime

noncomputable def finiteNormalVector (x : h.neighborhood) : F :=
  (h.toDiffeomorph.symm.mfderivToContinuousLinearEquiv (by simp) x).symm (0, 1)

theorem mfderiv_finiteTime_apply_finiteNormalVector (x : h.neighborhood) :
    mfderiv J (modelWithCornersSelf ℝ ℝ) h.finiteTime x (h.finiteNormalVector x) = 1 := by
  let q : S × symmetricOpenInterval h.radius := h.toDiffeomorph.symm x
  have hInv :
      mfderiv J (I.prod (modelWithCornersSelf ℝ ℝ))
          (h.toDiffeomorph.symm : h.neighborhood → S × symmetricOpenInterval h.radius)
          x (h.finiteNormalVector x) = (0, 1) := by
    change (h.toDiffeomorph.symm.mfderivToContinuousLinearEquiv (by simp) x)
        ((h.toDiffeomorph.symm.mfderivToContinuousLinearEquiv (by simp) x).symm (0, 1)) =
      (0, 1)
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have hSymmDiff :
      MDifferentiableAt J (I.prod (modelWithCornersSelf ℝ ℝ))
        (h.toDiffeomorph.symm : h.neighborhood → S × symmetricOpenInterval h.radius) x :=
    h.toDiffeomorph.symm.mdifferentiable (by simp) x
  have hSndDiff :
      MDifferentiableAt (I.prod (modelWithCornersSelf ℝ ℝ))
        (modelWithCornersSelf ℝ ℝ)
        (@Prod.snd S (symmetricOpenInterval h.radius)) q :=
    mdifferentiableAt_snd
  have hValDiff :
      MDifferentiableAt (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ)
        (Subtype.val : symmetricOpenInterval h.radius → ℝ) q.2 :=
    (contMDiff_subtype_val.contMDiffAt).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hCompSnd := mfderiv_comp x hSndDiff hSymmDiff
  have hCompVal := mfderiv_comp x hValDiff (hSndDiff.comp x hSymmDiff)
  change mfderiv J (modelWithCornersSelf ℝ ℝ)
    ((Subtype.val : symmetricOpenInterval h.radius → ℝ) ∘
      (@Prod.snd S (symmetricOpenInterval h.radius)) ∘ h.toDiffeomorph.toEquiv.symm)
      x (h.finiteNormalVector x) = 1
  erw [hCompVal, hCompSnd]
  change mfderiv (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ)
    (Subtype.val : symmetricOpenInterval h.radius → ℝ) q.2
      (mfderiv (I.prod (modelWithCornersSelf ℝ ℝ)) (modelWithCornersSelf ℝ ℝ)
        (@Prod.snd S (symmetricOpenInterval h.radius)) q
          (mfderiv J (I.prod (modelWithCornersSelf ℝ ℝ))
            (h.toDiffeomorph.symm : h.neighborhood → S × symmetricOpenInterval h.radius)
            x (h.finiteNormalVector x))) = 1
  rw [hInv, mfderiv_snd, DifferentialGeometry.mfderiv_subtype_val_apply]
  rfl

theorem not_isCriticalPointAt_finiteTime (x : h.neighborhood) :
    ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt J h.finiteTime x := by
  intro hcrit
  change mfderiv J (modelWithCornersSelf ℝ ℝ) h.finiteTime x = 0 at hcrit
  have hzero :
      mfderiv J (modelWithCornersSelf ℝ ℝ) h.finiteTime x
        (h.finiteNormalVector x) = 0 := by
    rw [hcrit]
    rfl
  rw [h.mfderiv_finiteTime_apply_finiteNormalVector] at hzero
  exact (by norm_num : (1 : ℝ) ≠ 0) hzero

theorem collarSignedValue_eq_zero_iff (x : h.neighborhood) :
    h.collarSignedValue x = 0 ↔ h.finiteTime x = 0 := by
  exact smoothSignedClamp_eq_zero_iff h.radius h.radius_pos (h.finiteTime x)

theorem collarSignedValue_eventuallyEq_finiteTime_of_eq_zero
    (x : h.neighborhood) (hx : h.collarSignedValue x = 0) :
    h.collarSignedValue =ᶠ[nhds x] h.finiteTime := by
  have htime : h.finiteTime x = 0 := (h.collarSignedValue_eq_zero_iff x).mp hx
  have hcontinuous : Continuous h.finiteTime := h.contMDiff_finiteTime.continuous
  have hopen : IsOpen {t : ℝ | |t| < h.radius / 3} :=
    isOpen_lt continuous_abs continuous_const
  have hthird : 0 < h.radius / 3 := by linarith [h.radius_pos]
  have hzero : (0 : ℝ) ∈ {t : ℝ | |t| < h.radius / 3} := by
    simpa only [Set.mem_ofPred_eq, abs_zero] using hthird
  have hmem : h.finiteTime ⁻¹' {t : ℝ | |t| < h.radius / 3} ∈ nhds x := by
    apply (hopen.preimage hcontinuous).mem_nhds
    simpa only [Set.mem_preimage, htime] using hzero
  filter_upwards [hmem] with y hy
  apply smoothSignedClamp_eq_self_of_abs_le_third h.radius h.radius_pos
  exact hy.le

theorem not_isCriticalPointAt_collarSignedValue_of_eq_zero
    (x : h.neighborhood) (hx : h.collarSignedValue x = 0) :
    ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt J h.collarSignedValue x := by
  intro hcrit
  apply h.not_isCriticalPointAt_finiteTime x
  change mfderiv J (modelWithCornersSelf ℝ ℝ) h.collarSignedValue x = 0 at hcrit
  change mfderiv J (modelWithCornersSelf ℝ ℝ) h.finiteTime x = 0
  have heq :
      (mfderiv J (modelWithCornersSelf ℝ ℝ) h.collarSignedValue x : F →L[ℝ] ℝ) =
        mfderiv J (modelWithCornersSelf ℝ ℝ) h.finiteTime x :=
    (h.collarSignedValue_eventuallyEq_finiteTime_of_eq_zero x hx).mfderiv_eq
      (I := J) (I' := modelWithCornersSelf ℝ ℝ)
  exact heq.symm.trans hcrit

noncomputable def rescaledTime (x : h.neighborhood) : ℝ :=
  (ThreeManifold.TwoSidedCollar.realHomeomorphIoo h.radius h.radius_pos).symm
    (h.toDiffeomorph.symm x).2

theorem finiteTime_neg_iff_rescaledTime_neg (x : h.neighborhood) :
    h.finiteTime x < 0 ↔ h.rescaledTime x < 0 := by
  let ψ := ThreeManifold.TwoSidedCollar.realHomeomorphIoo h.radius h.radius_pos
  have happ : ψ (h.rescaledTime x) = (h.toDiffeomorph.symm x).2 := by
    exact ψ.apply_symm_apply _
  have hsign := ThreeManifold.TwoSidedCollar.realHomeomorphIoo_neg_iff
    h.radius h.radius_pos (h.rescaledTime x)
  rw [happ] at hsign
  exact hsign

theorem finiteTime_pos_iff_rescaledTime_pos (x : h.neighborhood) :
    0 < h.finiteTime x ↔ 0 < h.rescaledTime x := by
  let ψ := ThreeManifold.TwoSidedCollar.realHomeomorphIoo h.radius h.radius_pos
  have happ : ψ (h.rescaledTime x) = (h.toDiffeomorph.symm x).2 := by
    exact ψ.apply_symm_apply _
  have hsign := ThreeManifold.TwoSidedCollar.realHomeomorphIoo_pos_iff
    h.radius h.radius_pos (h.rescaledTime x)
  rw [happ] at hsign
  exact hsign

theorem toTwoSidedCollar_toFun_rescaledTime (x : h.neighborhood) :
    h.toTwoSidedCollar.toFun ((h.toDiffeomorph.symm x).1, h.rescaledTime x) = x.1 := by
  rw [h.toTwoSidedCollar_toFun]
  have happ :
      ThreeManifold.TwoSidedCollar.realHomeomorphIoo h.radius h.radius_pos
          (h.rescaledTime x) = (h.toDiffeomorph.symm x).2 := by
    exact (ThreeManifold.TwoSidedCollar.realHomeomorphIoo
      h.radius h.radius_pos).apply_symm_apply _
  rw [happ]
  change (h.toDiffeomorph ((h.toDiffeomorph.symm x).1,
    (h.toDiffeomorph.symm x).2) : M) = x.1
  exact congrArg Subtype.val (h.toDiffeomorph.apply_symm_apply x)

section Sides

variable [CompactSpace S] [Nonempty S] [ConnectedSpace S] [T2Space M]
  [ConnectedSpace M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]

theorem finiteTime_neg_iff_mem_negativeSide (x : h.neighborhood) :
    h.finiteTime x < 0 ↔ x.1 ∈ h.toTwoSidedCollar.negativeSide := by
  constructor
  · intro ht
    rw [← h.toTwoSidedCollar_toFun_rescaledTime x]
    exact h.toTwoSidedCollar.toFun_mem_negativeSide_of_neg _
      ((h.finiteTime_neg_iff_rescaledTime_neg x).mp ht)
  · intro hx
    rcases lt_trichotomy (h.finiteTime x) 0 with ht | ht | ht
    · exact ht
    · have hxzero : x.1 ∈ Set.range e := by
        refine ⟨(h.toDiffeomorph.symm x).1, ?_⟩
        rw [← h.toFun_zero]
        have hpair :
            ((h.toDiffeomorph.symm x).1,
              ⟨0, neg_lt_zero.mpr h.radius_pos, h.radius_pos⟩) =
            h.toDiffeomorph.symm x := by
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            exact ht.symm
        rw [hpair]
        exact congrArg Subtype.val (h.toDiffeomorph.apply_symm_apply x)
      exact ((h.toTwoSidedCollar.negativeSide_subset_complement hx) hxzero).elim
    · have hxpos : x.1 ∈ h.toTwoSidedCollar.positiveSide := by
        rw [← h.toTwoSidedCollar_toFun_rescaledTime x]
        exact h.toTwoSidedCollar.toFun_mem_positiveSide_of_pos _
          ((h.finiteTime_pos_iff_rescaledTime_pos x).mp ht)
      exact (Set.disjoint_left.mp h.toTwoSidedCollar.disjoint_negativeSide_positiveSide hx hxpos).elim

theorem finiteTime_pos_iff_mem_positiveSide (x : h.neighborhood) :
    0 < h.finiteTime x ↔ x.1 ∈ h.toTwoSidedCollar.positiveSide := by
  constructor
  · intro ht
    rw [← h.toTwoSidedCollar_toFun_rescaledTime x]
    exact h.toTwoSidedCollar.toFun_mem_positiveSide_of_pos _
      ((h.finiteTime_pos_iff_rescaledTime_pos x).mp ht)
  · intro hx
    rcases lt_trichotomy (h.finiteTime x) 0 with ht | ht | ht
    · have hxneg : x.1 ∈ h.toTwoSidedCollar.negativeSide := by
        rw [← h.toTwoSidedCollar_toFun_rescaledTime x]
        exact h.toTwoSidedCollar.toFun_mem_negativeSide_of_neg _
          ((h.finiteTime_neg_iff_rescaledTime_neg x).mp ht)
      exact (Set.disjoint_left.mp h.toTwoSidedCollar.disjoint_negativeSide_positiveSide hxneg hx).elim
    · have hxzero : x.1 ∈ Set.range e := by
        refine ⟨(h.toDiffeomorph.symm x).1, ?_⟩
        rw [← h.toFun_zero]
        have hpair :
            ((h.toDiffeomorph.symm x).1,
              ⟨0, neg_lt_zero.mpr h.radius_pos, h.radius_pos⟩) =
            h.toDiffeomorph.symm x := by
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            exact ht.symm
        rw [hpair]
        exact congrArg Subtype.val (h.toDiffeomorph.apply_symm_apply x)
      exact ((h.toTwoSidedCollar.positiveSide_subset_complement hx) hxzero).elim
    · exact ht

end Sides

noncomputable def sideDefiningFunction [Nonempty S] (x : M) : ℝ :=
  by
    classical
    exact if hx : x ∈ h.neighborhood then
      h.collarSignedValue ⟨x, hx⟩
    else if x ∈ h.toTwoSidedCollar.negativeSide then -1 else 1

theorem sideDefiningFunction_of_mem_neighborhood [Nonempty S]
    {x : M} (hx : x ∈ h.neighborhood) :
    h.sideDefiningFunction x = h.collarSignedValue ⟨x, hx⟩ := by
  simp only [sideDefiningFunction, dite_eq_left hx]

section GlobalClassification

variable [CompactSpace S] [Nonempty S] [ConnectedSpace S] [T2Space M]
  [ConnectedSpace M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]

theorem sideDefiningFunction_neg_iff (x : M) :
    h.sideDefiningFunction x < 0 ↔ x ∈ h.toTwoSidedCollar.negativeSide := by
  by_cases hxN : x ∈ h.neighborhood
  · rw [h.sideDefiningFunction_of_mem_neighborhood hxN,
      collarSignedValue, smoothSignedClamp_neg_iff]
    exact h.finiteTime_neg_iff_mem_negativeSide ⟨x, hxN⟩
  · simp only [sideDefiningFunction, dite_eq_right hxN]
    by_cases hxneg : x ∈ h.toTwoSidedCollar.negativeSide
    · simp [hxneg]
    · simp [hxneg]

theorem sideDefiningFunction_pos_iff (x : M) :
    0 < h.sideDefiningFunction x ↔ x ∈ h.toTwoSidedCollar.positiveSide := by
  by_cases hxN : x ∈ h.neighborhood
  · rw [h.sideDefiningFunction_of_mem_neighborhood hxN,
      collarSignedValue, smoothSignedClamp_pos_iff]
    exact h.finiteTime_pos_iff_mem_positiveSide ⟨x, hxN⟩
  · simp only [sideDefiningFunction, dite_eq_right hxN]
    by_cases hxneg : x ∈ h.toTwoSidedCollar.negativeSide
    · have hxnotpos : x ∉ h.toTwoSidedCollar.positiveSide := fun hxpos =>
        Set.disjoint_left.mp h.toTwoSidedCollar.disjoint_negativeSide_positiveSide hxneg hxpos
      simp [hxneg, hxnotpos]
    · have hxcomp : x ∈ h.toTwoSidedCollar.complement := by
        intro hxrange
        have hxneigh : x ∈ h.neighborhood := by
          rcases hxrange with ⟨s, rfl⟩
          rw [← h.toFun_zero]
          exact (h.toDiffeomorph
            (s, ⟨0, neg_lt_zero.mpr h.radius_pos, h.radius_pos⟩)).2
        exact hxN hxneigh
      have hxpos : x ∈ h.toTwoSidedCollar.positiveSide := by
        rw [h.toTwoSidedCollar.complement_eq_negativeSide_union_positiveSide] at hxcomp
        exact hxcomp.resolve_left hxneg
      simp [hxneg, hxpos]

theorem sideDefiningFunction_eq_zero_iff (x : M) :
    h.sideDefiningFunction x = 0 ↔ x ∈ Set.range e := by
  constructor
  · intro hxzero
    by_contra hxrange
    have hxcomp : x ∈ h.toTwoSidedCollar.complement := hxrange
    rw [h.toTwoSidedCollar.complement_eq_negativeSide_union_positiveSide] at hxcomp
    rcases hxcomp with hxneg | hxpos
    · have := (h.sideDefiningFunction_neg_iff x).mpr hxneg
      linarith
    · have := (h.sideDefiningFunction_pos_iff x).mpr hxpos
      linarith
  · rintro ⟨s, rfl⟩
    let z : symmetricOpenInterval h.radius :=
      ⟨0, neg_lt_zero.mpr h.radius_pos, h.radius_pos⟩
    have hmem : e s ∈ h.neighborhood := by
      rw [← h.toFun_zero]
      exact (h.toDiffeomorph (s, z)).2
    rw [h.sideDefiningFunction_of_mem_neighborhood hmem]
    have heq : (⟨e s, hmem⟩ : h.neighborhood) = h.toDiffeomorph (s, z) := by
      apply Subtype.ext
      exact (h.toFun_zero s).symm
    rw [heq]
    change smoothSignedClamp h.radius h.radius_pos
      ((h.toDiffeomorph.symm (h.toDiffeomorph (s, z))).2 : ℝ) = 0
    rw [h.toDiffeomorph.symm_apply_apply]
    exact (smoothSignedClamp_eq_zero_iff h.radius h.radius_pos z).mpr rfl

theorem sideDefiningFunction_nonpos_set :
    {x : M | h.sideDefiningFunction x ≤ 0} =
      closure h.toTwoSidedCollar.negativeSide := by
  rw [h.toTwoSidedCollar.closure_negativeSide]
  ext x
  constructor
  · intro hx
    change h.sideDefiningFunction x ≤ 0 at hx
    rcases hx.eq_or_lt with hxzero | hxneg
    · exact Or.inr ((h.sideDefiningFunction_eq_zero_iff x).mp hxzero)
    · exact Or.inl ((h.sideDefiningFunction_neg_iff x).mp hxneg)
  · rintro (hxneg | hxzero)
    · exact ((h.sideDefiningFunction_neg_iff x).mpr hxneg).le
    · exact ((h.sideDefiningFunction_eq_zero_iff x).mpr hxzero).le

theorem sideDefiningFunction_nonneg_set :
    {x : M | 0 ≤ h.sideDefiningFunction x} =
      closure h.toTwoSidedCollar.positiveSide := by
  rw [h.toTwoSidedCollar.closure_positiveSide]
  ext x
  constructor
  · intro hx
    change 0 ≤ h.sideDefiningFunction x at hx
    rcases hx.eq_or_lt with hxzero | hxpos
    · exact Or.inr ((h.sideDefiningFunction_eq_zero_iff x).mp hxzero.symm)
    · exact Or.inl ((h.sideDefiningFunction_pos_iff x).mp hxpos)
  · rintro (hxpos | hxzero)
    · exact ((h.sideDefiningFunction_pos_iff x).mpr hxpos).le
    · exact ((h.sideDefiningFunction_eq_zero_iff x).mpr hxzero).ge

end GlobalClassification

noncomputable def neighborhoodLiftAt (x₀ : h.neighborhood) (x : M) : h.neighborhood := by
  classical
  exact if hx : x ∈ h.neighborhood then ⟨x, hx⟩ else x₀

@[simp]
theorem neighborhoodLiftAt_of_mem (x₀ : h.neighborhood) {x : M}
    (hx : x ∈ h.neighborhood) :
    h.neighborhoodLiftAt x₀ x = ⟨x, hx⟩ := by
  simp only [neighborhoodLiftAt, dite_eq_left hx]

theorem contMDiffAt_neighborhoodLiftAt (x₀ : h.neighborhood) :
    ContMDiffAt J J ∞ (h.neighborhoodLiftAt x₀) x₀.1 := by
  apply (ContMDiffAt.subtypeVal_comp_iff h.neighborhood (h.neighborhoodLiftAt x₀) x₀.1).mp
  have heq :
      (Subtype.val ∘ h.neighborhoodLiftAt x₀) =ᶠ[nhds x₀.1] (id : M → M) := by
    filter_upwards [h.neighborhood.2.mem_nhds x₀.2] with x hx
    simp [Function.comp_apply, h.neighborhoodLiftAt_of_mem x₀ hx]
  exact contMDiffAt_id.congr_of_eventuallyEq heq

noncomputable def ambientCollarSignedValueAt (x₀ : h.neighborhood) (x : M) : ℝ :=
  h.collarSignedValue (h.neighborhoodLiftAt x₀ x)

theorem contMDiffAt_ambientCollarSignedValueAt (x₀ : h.neighborhood) :
    ContMDiffAt J (modelWithCornersSelf ℝ ℝ) ∞
      (h.ambientCollarSignedValueAt x₀) x₀.1 :=
  h.contMDiff_collarSignedValue.contMDiffAt.comp x₀.1
    (h.contMDiffAt_neighborhoodLiftAt x₀)

theorem sideDefiningFunction_eventuallyEq_ambientCollarSignedValueAt
    [Nonempty S] (x₀ : h.neighborhood) :
    h.sideDefiningFunction =ᶠ[nhds x₀.1] h.ambientCollarSignedValueAt x₀ := by
  filter_upwards [h.neighborhood.2.mem_nhds x₀.2] with x hx
  rw [h.sideDefiningFunction_of_mem_neighborhood hx]
  simp only [ambientCollarSignedValueAt, h.neighborhoodLiftAt_of_mem x₀ hx]

theorem contMDiffAt_sideDefiningFunction_of_mem_neighborhood
    [Nonempty S] {x : M} (hx : x ∈ h.neighborhood) :
    ContMDiffAt J (modelWithCornersSelf ℝ ℝ) ∞ h.sideDefiningFunction x := by
  let x₀ : h.neighborhood := ⟨x, hx⟩
  exact (h.contMDiffAt_ambientCollarSignedValueAt x₀).congr_of_eventuallyEq
    (h.sideDefiningFunction_eventuallyEq_ambientCollarSignedValueAt x₀)

theorem mfderiv_collarSignedValue_apply_finiteNormalVector_of_eq_zero
    (x : h.neighborhood) (hx : h.collarSignedValue x = 0) :
    mfderiv J (modelWithCornersSelf ℝ ℝ) h.collarSignedValue x
      (h.finiteNormalVector x) = 1 := by
  rw [(h.collarSignedValue_eventuallyEq_finiteTime_of_eq_zero x hx).mfderiv_eq]
  exact h.mfderiv_finiteTime_apply_finiteNormalVector x

theorem mfderiv_neighborhoodLiftAt_self (x₀ : h.neighborhood) :
    mfderiv J J (h.neighborhoodLiftAt x₀) x₀.1 = ContinuousLinearMap.id ℝ F := by
  have heq :
      (Subtype.val ∘ h.neighborhoodLiftAt x₀) =ᶠ[nhds x₀.1] (id : M → M) := by
    filter_upwards [h.neighborhood.2.mem_nhds x₀.2] with x hx
    simp [Function.comp_apply, h.neighborhoodLiftAt_of_mem x₀ hx]
  have hLiftDiff : MDifferentiableAt J J (h.neighborhoodLiftAt x₀) x₀.1 :=
    (h.contMDiffAt_neighborhoodLiftAt x₀).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hValDiff : MDifferentiableAt J J (Subtype.val : h.neighborhood → M)
      (h.neighborhoodLiftAt x₀ x₀.1) :=
    (contMDiff_subtype_val.contMDiffAt).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hcomp := mfderiv_comp x₀.1 hValDiff hLiftDiff
  have heqDeriv := heq.mfderiv_eq (I := J) (I' := J)
  rw [heqDeriv, mfderiv_id,
    DifferentialGeometry.mfderiv_subtype_val] at hcomp
  simpa using! hcomp.symm

theorem mfderiv_ambientCollarSignedValueAt_apply_finiteNormalVector_of_eq_zero
    (x₀ : h.neighborhood) (hx : h.collarSignedValue x₀ = 0) :
    mfderiv J (modelWithCornersSelf ℝ ℝ) (h.ambientCollarSignedValueAt x₀) x₀.1
      (h.finiteNormalVector x₀) = 1 := by
  have hLiftDiff : MDifferentiableAt J J (h.neighborhoodLiftAt x₀) x₀.1 :=
    (h.contMDiffAt_neighborhoodLiftAt x₀).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hValueDiff :
      MDifferentiableAt J (modelWithCornersSelf ℝ ℝ) h.collarSignedValue
        (h.neighborhoodLiftAt x₀ x₀.1) :=
    h.contMDiff_collarSignedValue.contMDiffAt.mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hself : h.neighborhoodLiftAt x₀ x₀.1 = x₀ := by
    exact h.neighborhoodLiftAt_of_mem x₀ x₀.2
  have hcomp := mfderiv_comp x₀.1 hValueDiff hLiftDiff
  change mfderiv J (modelWithCornersSelf ℝ ℝ)
      (h.collarSignedValue ∘ h.neighborhoodLiftAt x₀) x₀.1
        (h.finiteNormalVector x₀) = 1
  rw [hcomp, h.mfderiv_neighborhoodLiftAt_self, hself]
  change mfderiv J (modelWithCornersSelf ℝ ℝ) h.collarSignedValue x₀
    (h.finiteNormalVector x₀) = 1
  exact h.mfderiv_collarSignedValue_apply_finiteNormalVector_of_eq_zero x₀ hx

section GlobalRegularity

variable [CompactSpace S] [Nonempty S] [ConnectedSpace S] [T2Space M]
  [ConnectedSpace M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]

omit [CompactSpace S] [Nonempty S] [ConnectedSpace S] [T2Space M]
  [ConnectedSpace M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M] in
theorem zeroSlice_subset_neighborhood : Set.range e ⊆ h.neighborhood := by
  rintro _ ⟨s, rfl⟩
  rw [← h.toFun_zero]
  exact (h.toDiffeomorph
    (s, ⟨0, neg_lt_zero.mpr h.radius_pos, h.radius_pos⟩)).2

theorem not_isCriticalPointAt_sideDefiningFunction_of_eq_zero
    (x : M) (hx : h.sideDefiningFunction x = 0) :
    ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt J h.sideDefiningFunction x := by
  let x₀ : h.neighborhood :=
    ⟨x, h.zeroSlice_subset_neighborhood ((h.sideDefiningFunction_eq_zero_iff x).mp hx)⟩
  have hxLocal : h.collarSignedValue x₀ = 0 := by
    rw [← h.sideDefiningFunction_of_mem_neighborhood x₀.2]
    exact hx
  intro hcrit
  change mfderiv J (modelWithCornersSelf ℝ ℝ) h.sideDefiningFunction x = 0 at hcrit
  have heq := (h.sideDefiningFunction_eventuallyEq_ambientCollarSignedValueAt x₀).mfderiv_eq
    (I := J) (I' := modelWithCornersSelf ℝ ℝ)
  change (mfderiv J (modelWithCornersSelf ℝ ℝ) h.sideDefiningFunction x :
      F →L[ℝ] ℝ) =
    mfderiv J (modelWithCornersSelf ℝ ℝ) (h.ambientCollarSignedValueAt x₀) x at heq
  have hzero :
      mfderiv J (modelWithCornersSelf ℝ ℝ) (h.ambientCollarSignedValueAt x₀) x
        (h.finiteNormalVector x₀) = 0 := by
    exact congrArg (fun L : F →L[ℝ] ℝ => L (h.finiteNormalVector x₀))
      (heq.symm.trans hcrit)
  have hone := h.mfderiv_ambientCollarSignedValueAt_apply_finiteNormalVector_of_eq_zero
    x₀ hxLocal
  change mfderiv J (modelWithCornersSelf ℝ ℝ) (h.ambientCollarSignedValueAt x₀) x
    (h.finiteNormalVector x₀) = 1 at hone
  rw [hone] at hzero
  exact (by norm_num : (1 : ℝ) ≠ 0) hzero

end GlobalRegularity

def centralClosedInterval : Set ℝ :=
  Set.Icc (-(2 * h.radius / 3)) (2 * h.radius / 3)

noncomputable def centralCoreMap (p : S × h.centralClosedInterval) : M :=
  h.toFun (p.1, ⟨p.2, by
    constructor
    · have hp := p.2.2.1
      dsimp [centralClosedInterval] at hp
      nlinarith [h.radius_pos]
    · have hp := p.2.2.2
      dsimp [centralClosedInterval] at hp
      nlinarith [h.radius_pos]⟩)

noncomputable def centralCore : Set M := Set.range h.centralCoreMap

theorem continuous_centralCoreMap : Continuous h.centralCoreMap := by
  apply h.isOpenEmbedding_toFun.continuous.comp
  apply continuous_fst.prodMk
  exact (continuous_subtype_val.comp continuous_snd).subtype_mk _

theorem isCompact_centralCore [CompactSpace S] : IsCompact h.centralCore := by
  let _ : CompactSpace h.centralClosedInterval :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range h.continuous_centralCoreMap

theorem isClosed_centralCore [CompactSpace S] [T2Space M] : IsClosed h.centralCore :=
  h.isCompact_centralCore.isClosed

theorem centralCore_subset_neighborhood : h.centralCore ⊆ h.neighborhood := by
  rintro _ ⟨p, rfl⟩
  exact (h.toDiffeomorph
    (p.1, ⟨p.2, by
      constructor
      · have hp := p.2.2.1
        dsimp [centralClosedInterval] at hp
        nlinarith [h.radius_pos]
      · have hp := p.2.2.2
        dsimp [centralClosedInterval] at hp
        nlinarith [h.radius_pos]⟩)).2

section ConstantSides

variable [CompactSpace S] [Nonempty S] [ConnectedSpace S] [T2Space M]
  [ConnectedSpace M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]

theorem sideDefiningFunction_eq_neg_one_of_mem_negativeSide_diff_centralCore
    {x : M} (hx : x ∈ h.toTwoSidedCollar.negativeSide \ h.centralCore) :
    h.sideDefiningFunction x = -1 := by
  rcases hx with ⟨hxneg, hxcore⟩
  by_cases hxN : x ∈ h.neighborhood
  · rw [h.sideDefiningFunction_of_mem_neighborhood hxN]
    let q : S × symmetricOpenInterval h.radius := h.toDiffeomorph.symm ⟨x, hxN⟩
    have hqneg : (q.2 : ℝ) < 0 :=
      (h.finiteTime_neg_iff_mem_negativeSide ⟨x, hxN⟩).mpr hxneg
    have hqnot : (q.2 : ℝ) ∉ h.centralClosedInterval := by
      intro hqmem
      apply hxcore
      refine ⟨(q.1, ⟨q.2, hqmem⟩), ?_⟩
      change h.toFun q = x
      exact congrArg Subtype.val (h.toDiffeomorph.apply_symm_apply ⟨x, hxN⟩)
    have hqle : (q.2 : ℝ) ≤ -(2 * h.radius / 3) := by
      rw [centralClosedInterval, Set.mem_Icc, not_and_or] at hqnot
      rcases hqnot with hlow | hhigh
      · exact le_of_not_ge hlow
      · have hupper : 2 * h.radius / 3 < (q.2 : ℝ) := lt_of_not_ge hhigh
        have hupperpos : 0 < 2 * h.radius / 3 := by nlinarith [h.radius_pos]
        exfalso
        linarith
    change smoothSignedClamp h.radius h.radius_pos (h.finiteTime ⟨x, hxN⟩) = -1
    exact smoothSignedClamp_eq_neg_one_of_le_neg_two_thirds
      h.radius h.radius_pos hqle
  · simp [sideDefiningFunction, hxN, hxneg]

theorem sideDefiningFunction_eq_one_of_mem_positiveSide_diff_centralCore
    {x : M} (hx : x ∈ h.toTwoSidedCollar.positiveSide \ h.centralCore) :
    h.sideDefiningFunction x = 1 := by
  rcases hx with ⟨hxpos, hxcore⟩
  by_cases hxN : x ∈ h.neighborhood
  · rw [h.sideDefiningFunction_of_mem_neighborhood hxN]
    let q : S × symmetricOpenInterval h.radius := h.toDiffeomorph.symm ⟨x, hxN⟩
    have hqpos : 0 < (q.2 : ℝ) :=
      (h.finiteTime_pos_iff_mem_positiveSide ⟨x, hxN⟩).mpr hxpos
    have hqnot : (q.2 : ℝ) ∉ h.centralClosedInterval := by
      intro hqmem
      apply hxcore
      refine ⟨(q.1, ⟨q.2, hqmem⟩), ?_⟩
      change h.toFun q = x
      exact congrArg Subtype.val (h.toDiffeomorph.apply_symm_apply ⟨x, hxN⟩)
    have hqge : 2 * h.radius / 3 ≤ (q.2 : ℝ) := by
      rw [centralClosedInterval, Set.mem_Icc, not_and_or] at hqnot
      rcases hqnot with hlow | hhigh
      · have : ¬ (q.2 : ℝ) ≤ -(2 * h.radius / 3) := by linarith [h.radius_pos]
        exact (this (le_of_not_ge hlow)).elim
      · exact (lt_of_not_ge hhigh).le
    change smoothSignedClamp h.radius h.radius_pos (h.finiteTime ⟨x, hxN⟩) = 1
    exact smoothSignedClamp_eq_one_of_two_thirds_le h.radius h.radius_pos hqge
  · have hxnotneg : x ∉ h.toTwoSidedCollar.negativeSide := fun hxneg =>
      Set.disjoint_left.mp h.toTwoSidedCollar.disjoint_negativeSide_positiveSide hxneg hxpos
    simp [sideDefiningFunction, hxN, hxnotneg]

omit [SimplyConnectedSpace M] in
theorem neighborhood_union_constantSides :
    (h.neighborhood : Set M) ∪
      (h.toTwoSidedCollar.negativeSide \ h.centralCore) ∪
      (h.toTwoSidedCollar.positiveSide \ h.centralCore) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hxN : x ∈ h.neighborhood
  · exact Or.inl (Or.inl hxN)
  · have hxrange : x ∉ Set.range e := fun hxzero =>
      hxN (h.zeroSlice_subset_neighborhood hxzero)
    have hxcomp : x ∈ h.toTwoSidedCollar.complement := hxrange
    rw [h.toTwoSidedCollar.complement_eq_negativeSide_union_positiveSide] at hxcomp
    have hxcore : x ∉ h.centralCore := fun hxcore =>
      hxN (h.centralCore_subset_neighborhood hxcore)
    rcases hxcomp with hxneg | hxpos
    · exact Or.inl (Or.inr ⟨hxneg, hxcore⟩)
    · exact Or.inr ⟨hxpos, hxcore⟩

theorem contMDiff_sideDefiningFunction :
    ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞ h.sideDefiningFunction := by
  apply contMDiff_of_locally_contMDiffOn
  intro x
  have hcover :
      x ∈ (h.neighborhood : Set M) ∪
        (h.toTwoSidedCollar.negativeSide \ h.centralCore) ∪
        (h.toTwoSidedCollar.positiveSide \ h.centralCore) := by
    rw [h.neighborhood_union_constantSides]
    trivial
  rcases hcover with (hxN | hxneg) | hxpos
  · refine ⟨h.neighborhood, h.neighborhood.2, hxN, ?_⟩
    intro y hy
    exact (h.contMDiffAt_sideDefiningFunction_of_mem_neighborhood hy).contMDiffWithinAt
  · let U : Set M := h.toTwoSidedCollar.negativeSide \ h.centralCore
    have hUopen : IsOpen U :=
      h.toTwoSidedCollar.isOpen_negativeSide.sdiff h.isClosed_centralCore
    refine ⟨U, hUopen, hxneg, ?_⟩
    exact contMDiffOn_const.congr (fun y hy =>
      h.sideDefiningFunction_eq_neg_one_of_mem_negativeSide_diff_centralCore hy)
  · let U : Set M := h.toTwoSidedCollar.positiveSide \ h.centralCore
    have hUopen : IsOpen U :=
      h.toTwoSidedCollar.isOpen_positiveSide.sdiff h.isClosed_centralCore
    refine ⟨U, hUopen, hxpos, ?_⟩
    exact contMDiffOn_const.congr (fun y hy =>
      h.sideDefiningFunction_eq_one_of_mem_positiveSide_diff_centralCore hy)

end ConstantSides

noncomputable def oppositeSideDefiningFunction [Nonempty S] (x : M) : ℝ :=
  -h.sideDefiningFunction x

section OppositeSide

variable [CompactSpace S] [Nonempty S] [ConnectedSpace S] [T2Space M]
  [ConnectedSpace M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]

theorem contMDiff_oppositeSideDefiningFunction :
    ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞ h.oppositeSideDefiningFunction := by
  change ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞
    (fun x : M => -h.sideDefiningFunction x)
  exact h.contMDiff_sideDefiningFunction.neg

theorem oppositeSideDefiningFunction_eq_zero_iff (x : M) :
    h.oppositeSideDefiningFunction x = 0 ↔ x ∈ Set.range e := by
  rw [oppositeSideDefiningFunction, neg_eq_zero]
  exact h.sideDefiningFunction_eq_zero_iff x

theorem not_isCriticalPointAt_oppositeSideDefiningFunction_of_eq_zero
    (x : M) (hx : h.oppositeSideDefiningFunction x = 0) :
    ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt J
      h.oppositeSideDefiningFunction x := by
  intro hcrit
  apply h.not_isCriticalPointAt_sideDefiningFunction_of_eq_zero x
    ((h.sideDefiningFunction_eq_zero_iff x).mpr
      ((h.oppositeSideDefiningFunction_eq_zero_iff x).mp hx))
  change mfderiv J (modelWithCornersSelf ℝ ℝ) (-h.sideDefiningFunction) x = 0 at hcrit
  rw [mfderiv_neg] at hcrit
  exact neg_eq_zero.mp hcrit

theorem oppositeSideDefiningFunction_nonpos_set :
    {x : M | h.oppositeSideDefiningFunction x ≤ 0} =
      closure h.toTwoSidedCollar.positiveSide := by
  ext x
  change h.oppositeSideDefiningFunction x ≤ 0 ↔
    x ∈ closure h.toTwoSidedCollar.positiveSide
  rw [show h.oppositeSideDefiningFunction x = -h.sideDefiningFunction x by
    rfl, neg_nonpos]
  exact Set.ext_iff.mp h.sideDefiningFunction_nonneg_set x

end OppositeSide

noncomputable abbrev euclideanThreeMorseModelWithCorners :
    ModelWithCorners ℝ (MorseModel 3) (EuclideanSpace ℝ (Fin 3)) :=
  (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))).transContinuousLinearEquiv
    (EuclideanSpace.equiv (Fin 3) ℝ)

noncomputable def toMorseThreeModel
    {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type} [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀}
    {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace H₀ S₀]
    {M₀ : Type} [TopologicalSpace M₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀]
    {e₀ : S₀ → M₀}
    (h₀ : SmoothTwoSidedCollar I₀
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) e₀) :
    SmoothTwoSidedCollar I₀ euclideanThreeMorseModelWithCorners e₀ :=
  h₀.transAmbientModel (EuclideanSpace.equiv (Fin 3) ℝ)

section RegularSublevelBridge

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Handle

variable [CompactSpace S] [Nonempty S] [ConnectedSpace S] [T2Space M]
  [ConnectedSpace M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]
  {J₃ : ModelWithCorners ℝ (MorseModel 3) G}
  [J₃.Boundaryless]
  [IsManifold J₃ (⊤ : WithTop ℕ∞) M]

variable (h₃ : SmoothTwoSidedCollar I J₃ e)

@[reducible]
noncomputable def negativeSideSublevelChartedSpace :
    ChartedSpace (MorseHalfSpace 2) (SublevelSpace h₃.sideDefiningFunction 0) := by
  exact manifoldSublevelChartedSpace (m := 2)
    J₃ h₃.sideDefiningFunction 0
    h₃.contMDiff_sideDefiningFunction
    h₃.not_isCriticalPointAt_sideDefiningFunction_of_eq_zero

theorem negativeSideSublevel_isManifold :
    @IsManifold ℝ _ (MorseModel 3) _ _ (MorseHalfSpace 2) _
      (morseModelWithCornersHalfSpace 2) ∞
      (SublevelSpace h₃.sideDefiningFunction 0) _
      h₃.negativeSideSublevelChartedSpace := by
  exact manifoldSublevelIsManifold (m := 2)
    J₃ h₃.sideDefiningFunction 0
    h₃.contMDiff_sideDefiningFunction
    h₃.not_isCriticalPointAt_sideDefiningFunction_of_eq_zero

theorem negativeSideSublevel_isBoundaryPoint_iff
    (x : SublevelSpace h₃.sideDefiningFunction 0) :
    @ModelWithCorners.IsBoundaryPoint ℝ _ (MorseModel 3) _ _
      (MorseHalfSpace 2) _ (morseModelWithCornersHalfSpace 2)
      (SublevelSpace h₃.sideDefiningFunction 0) _
      h₃.negativeSideSublevelChartedSpace x ↔
      x.1 ∈ Set.range e := by
  rw [manifoldSublevelBoundary_iff_mem_levelSet
    J₃ h₃.sideDefiningFunction 0
    h₃.contMDiff_sideDefiningFunction
    h₃.not_isCriticalPointAt_sideDefiningFunction_of_eq_zero]
  exact h₃.sideDefiningFunction_eq_zero_iff x.1

noncomputable def negativeSideClosureHomeomorph :
    {x : M // x ∈ closure h₃.toTwoSidedCollar.negativeSide} ≃ₜ
      SublevelSpace h₃.sideDefiningFunction 0 := by
  apply Homeomorph.setCongr
  change closure h₃.toTwoSidedCollar.negativeSide =
    {x : M | h₃.sideDefiningFunction x ≤ 0}
  exact h₃.sideDefiningFunction_nonpos_set.symm

@[reducible]
noncomputable def negativeSideClosureChartedSpace :
    ChartedSpace (MorseHalfSpace 2)
      {x : M // x ∈ closure h₃.toTwoSidedCollar.negativeSide} := by
  let _ : ChartedSpace (MorseHalfSpace 2) (SublevelSpace h₃.sideDefiningFunction 0) :=
    h₃.negativeSideSublevelChartedSpace
  exact chartedSpaceOfHomeomorph h₃.negativeSideClosureHomeomorph

theorem negativeSideClosure_isManifold :
    @IsManifold ℝ _ (MorseModel 3) _ _ (MorseHalfSpace 2) _
      (morseModelWithCornersHalfSpace 2) ∞
      {x : M // x ∈ closure h₃.toTwoSidedCollar.negativeSide} _
      h₃.negativeSideClosureChartedSpace := by
  let _ : ChartedSpace (MorseHalfSpace 2) (SublevelSpace h₃.sideDefiningFunction 0) :=
    h₃.negativeSideSublevelChartedSpace
  let _ : IsManifold (morseModelWithCornersHalfSpace 2) ∞
      (SublevelSpace h₃.sideDefiningFunction 0) :=
    h₃.negativeSideSublevel_isManifold
  exact isManifoldOfHomeomorph (morseModelWithCornersHalfSpace 2)
    h₃.negativeSideClosureHomeomorph

theorem negativeSideClosure_isBoundaryPoint_iff
    (x : {x : M // x ∈ closure h₃.toTwoSidedCollar.negativeSide}) :
    @ModelWithCorners.IsBoundaryPoint ℝ _ (MorseModel 3) _ _
      (MorseHalfSpace 2) _ (morseModelWithCornersHalfSpace 2)
      {x : M // x ∈ closure h₃.toTwoSidedCollar.negativeSide} _
      h₃.negativeSideClosureChartedSpace x ↔
      x.1 ∈ Set.range e := by
  let _ : ChartedSpace (MorseHalfSpace 2)
      (SublevelSpace h₃.sideDefiningFunction 0) :=
    h₃.negativeSideSublevelChartedSpace
  let _ : IsManifold (morseModelWithCornersHalfSpace 2) ∞
      (SublevelSpace h₃.sideDefiningFunction 0) :=
    h₃.negativeSideSublevel_isManifold
  let _ : ChartedSpace (MorseHalfSpace 2)
      {x : M // x ∈ closure h₃.toTwoSidedCollar.negativeSide} :=
    h₃.negativeSideClosureChartedSpace
  let _ : IsManifold (morseModelWithCornersHalfSpace 2) ∞
      {x : M // x ∈ closure h₃.toTwoSidedCollar.negativeSide} :=
    h₃.negativeSideClosure_isManifold
  let Φ :
      {x : M // x ∈ closure h₃.toTwoSidedCollar.negativeSide} ≃ₘ⟮
          morseModelWithCornersHalfSpace 2, morseModelWithCornersHalfSpace 2⟯
        SublevelSpace h₃.sideDefiningFunction 0 :=
    { toEquiv := h₃.negativeSideClosureHomeomorph.toEquiv
      contMDiff_toFun :=
        contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
          h₃.negativeSideClosureHomeomorph (morseModelWithCornersHalfSpace 2) ∞
      contMDiff_invFun :=
        contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
          h₃.negativeSideClosureHomeomorph (morseModelWithCornersHalfSpace 2) ∞ }
  have hboundary :=
    ((Φ.isLocalDiffeomorph x).isBoundaryPoint_iff
      (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  rw [hboundary]
  have hΦval : (Φ x).1 = x.1 := by
    rfl
  rw [← hΦval]
  exact h₃.negativeSideSublevel_isBoundaryPoint_iff (Φ x)

@[reducible]
noncomputable def positiveSideSublevelChartedSpace :
    ChartedSpace (MorseHalfSpace 2)
      (SublevelSpace h₃.oppositeSideDefiningFunction 0) := by
  exact manifoldSublevelChartedSpace (m := 2)
    J₃ h₃.oppositeSideDefiningFunction 0
    h₃.contMDiff_oppositeSideDefiningFunction
    h₃.not_isCriticalPointAt_oppositeSideDefiningFunction_of_eq_zero

theorem positiveSideSublevel_isManifold :
    @IsManifold ℝ _ (MorseModel 3) _ _ (MorseHalfSpace 2) _
      (morseModelWithCornersHalfSpace 2) ∞
      (SublevelSpace h₃.oppositeSideDefiningFunction 0) _
      h₃.positiveSideSublevelChartedSpace := by
  exact manifoldSublevelIsManifold (m := 2)
    J₃ h₃.oppositeSideDefiningFunction 0
    h₃.contMDiff_oppositeSideDefiningFunction
    h₃.not_isCriticalPointAt_oppositeSideDefiningFunction_of_eq_zero

theorem positiveSideSublevel_isBoundaryPoint_iff
    (x : SublevelSpace h₃.oppositeSideDefiningFunction 0) :
    @ModelWithCorners.IsBoundaryPoint ℝ _ (MorseModel 3) _ _
      (MorseHalfSpace 2) _ (morseModelWithCornersHalfSpace 2)
      (SublevelSpace h₃.oppositeSideDefiningFunction 0) _
      h₃.positiveSideSublevelChartedSpace x ↔
      x.1 ∈ Set.range e := by
  rw [manifoldSublevelBoundary_iff_mem_levelSet
    J₃ h₃.oppositeSideDefiningFunction 0
    h₃.contMDiff_oppositeSideDefiningFunction
    h₃.not_isCriticalPointAt_oppositeSideDefiningFunction_of_eq_zero]
  exact h₃.oppositeSideDefiningFunction_eq_zero_iff x.1

noncomputable def positiveSideClosureHomeomorph :
    {x : M // x ∈ closure h₃.toTwoSidedCollar.positiveSide} ≃ₜ
      SublevelSpace h₃.oppositeSideDefiningFunction 0 := by
  apply Homeomorph.setCongr
  change closure h₃.toTwoSidedCollar.positiveSide =
    {x : M | h₃.oppositeSideDefiningFunction x ≤ 0}
  exact h₃.oppositeSideDefiningFunction_nonpos_set.symm

@[reducible]
noncomputable def positiveSideClosureChartedSpace :
    ChartedSpace (MorseHalfSpace 2)
      {x : M // x ∈ closure h₃.toTwoSidedCollar.positiveSide} := by
  let _ : ChartedSpace (MorseHalfSpace 2)
      (SublevelSpace h₃.oppositeSideDefiningFunction 0) :=
    h₃.positiveSideSublevelChartedSpace
  exact chartedSpaceOfHomeomorph h₃.positiveSideClosureHomeomorph

theorem positiveSideClosure_isManifold :
    @IsManifold ℝ _ (MorseModel 3) _ _ (MorseHalfSpace 2) _
      (morseModelWithCornersHalfSpace 2) ∞
      {x : M // x ∈ closure h₃.toTwoSidedCollar.positiveSide} _
      h₃.positiveSideClosureChartedSpace := by
  let _ : ChartedSpace (MorseHalfSpace 2)
      (SublevelSpace h₃.oppositeSideDefiningFunction 0) :=
    h₃.positiveSideSublevelChartedSpace
  let _ : IsManifold (morseModelWithCornersHalfSpace 2) ∞
      (SublevelSpace h₃.oppositeSideDefiningFunction 0) :=
    h₃.positiveSideSublevel_isManifold
  exact isManifoldOfHomeomorph (morseModelWithCornersHalfSpace 2)
    h₃.positiveSideClosureHomeomorph

theorem positiveSideClosure_isBoundaryPoint_iff
    (x : {x : M // x ∈ closure h₃.toTwoSidedCollar.positiveSide}) :
    @ModelWithCorners.IsBoundaryPoint ℝ _ (MorseModel 3) _ _
      (MorseHalfSpace 2) _ (morseModelWithCornersHalfSpace 2)
      {x : M // x ∈ closure h₃.toTwoSidedCollar.positiveSide} _
      h₃.positiveSideClosureChartedSpace x ↔
      x.1 ∈ Set.range e := by
  let _ : ChartedSpace (MorseHalfSpace 2)
      (SublevelSpace h₃.oppositeSideDefiningFunction 0) :=
    h₃.positiveSideSublevelChartedSpace
  let _ : IsManifold (morseModelWithCornersHalfSpace 2) ∞
      (SublevelSpace h₃.oppositeSideDefiningFunction 0) :=
    h₃.positiveSideSublevel_isManifold
  let _ : ChartedSpace (MorseHalfSpace 2)
      {x : M // x ∈ closure h₃.toTwoSidedCollar.positiveSide} :=
    h₃.positiveSideClosureChartedSpace
  let _ : IsManifold (morseModelWithCornersHalfSpace 2) ∞
      {x : M // x ∈ closure h₃.toTwoSidedCollar.positiveSide} :=
    h₃.positiveSideClosure_isManifold
  let Φ :
      {x : M // x ∈ closure h₃.toTwoSidedCollar.positiveSide} ≃ₘ⟮
          morseModelWithCornersHalfSpace 2, morseModelWithCornersHalfSpace 2⟯
        SublevelSpace h₃.oppositeSideDefiningFunction 0 :=
    { toEquiv := h₃.positiveSideClosureHomeomorph.toEquiv
      contMDiff_toFun :=
        contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
          h₃.positiveSideClosureHomeomorph (morseModelWithCornersHalfSpace 2) ∞
      contMDiff_invFun :=
        contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
          h₃.positiveSideClosureHomeomorph (morseModelWithCornersHalfSpace 2) ∞ }
  have hboundary :=
    ((Φ.isLocalDiffeomorph x).isBoundaryPoint_iff
      (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  rw [hboundary]
  have hΦval : (Φ x).1 = x.1 := by
    rfl
  rw [← hΦval]
  exact h₃.positiveSideSublevel_isBoundaryPoint_iff (Φ x)

end RegularSublevelBridge

@[simp]
theorem finiteTime_toFun (p : S × symmetricOpenInterval h.radius) :
    h.finiteTime ⟨h.toFun p, (h.toDiffeomorph p).2⟩ = p.2 := by
  change ((h.toDiffeomorph.symm (h.toDiffeomorph p)).2 : ℝ) = p.2
  rw [h.toDiffeomorph.symm_apply_apply]

@[simp]
theorem collarSignedValue_toFun (p : S × symmetricOpenInterval h.radius) :
    h.collarSignedValue ⟨h.toFun p, (h.toDiffeomorph p).2⟩ =
      smoothSignedClamp h.radius h.radius_pos p.2 := by
  simp [collarSignedValue]

end DifferentialGeometry.Topology.SmoothTwoSidedCollar
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/SmoothSideDefiningFunction.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/SmoothCollarBoundary.lean ======
section


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function Manifold Set Topology
open scoped Manifold ContDiff
noncomputable section

namespace DifferentialGeometry.Topology.SmoothTwoSidedCollar

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev I2 := modelWithCornersSelf ℝ E2
private abbrev I3 := modelWithCornersSelf ℝ E3

variable {S M : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold I2 ∞ S] [TopologicalSpace M] [ChartedSpace E3 M]
    {e : S → M} (h : SmoothTwoSidedCollar I2 I3 e)

def boundaryChart (x : h.neighborhood) (positive : Bool) :
    _root_.PartialDiffeomorph I3 I3 M E3 ∞ :=
  (((PartialDiffeomorph.subtypeVal (I := I3) h.neighborhood ⟨x⟩).symm.trans
    h.toDiffeomorph.symm.toPartialDiffeomorph).trans
      (PartialDiffeomorph.prod
        (PartialDiffeomorph.extendedChart (I := I2) (h.toDiffeomorph.symm x).1)
        (PartialDiffeomorph.subtypeVal (I := modelWithCornersSelf ℝ ℝ)
          (symmetricOpenInterval h.radius)
          ⟨⟨0, neg_lt_zero.mpr h.radius_pos, h.radius_pos⟩⟩))).trans
    (signedNormalFirstDiffeomorph 2 positive).toPartialDiffeomorph

omit [IsManifold I2 ∞ S] in
private theorem neighborhood_inverse (x : h.neighborhood) {y : M} (hy : y ∈ h.neighborhood) :
    (PartialDiffeomorph.subtypeVal (I := I3) h.neighborhood ⟨x⟩).symm y = ⟨y, hy⟩ := by
  apply Subtype.ext
  exact (h.neighborhood.openPartialHomeomorphSubtypeCoe ⟨x⟩).right_inv
    (by simpa using hy)

theorem boundaryChart_mem_source (x : h.neighborhood) (positive : Bool) :
    x.val ∈ (h.boundaryChart x positive).source := by
  refine ⟨⟨⟨?_, mem_univ _⟩, ?_, mem_univ _⟩, mem_univ _⟩
  · change x.val ∈ (h.neighborhood.openPartialHomeomorphSubtypeCoe ⟨x⟩).target
    simp
  · change (h.toDiffeomorph.symm
      ((PartialDiffeomorph.subtypeVal (I := I3) h.neighborhood ⟨x⟩).symm x.val)).1 ∈
      (extChartAt I2 (h.toDiffeomorph.symm x).1).source
    rw [h.neighborhood_inverse x x.property]
    exact mem_extChartAt_source _

theorem boundaryChart_source_subset (x : h.neighborhood) (positive : Bool) :
    (h.boundaryChart x positive).source ⊆ h.neighborhood := by
  intro y hy
  have htarget := hy.1.1.1
  change y ∈ (h.neighborhood.openPartialHomeomorphSubtypeCoe ⟨x⟩).target at htarget
  simpa using htarget

theorem boundaryChart_zero (x : h.neighborhood) (positive : Bool) {y : M}
    (hy : y ∈ (h.boundaryChart x positive).source) :
    h.boundaryChart x positive y 0 =
      if positive then h.finiteTime ⟨y, h.boundaryChart_source_subset x positive hy⟩
      else -h.finiteTime ⟨y, h.boundaryChart_source_subset x positive hy⟩ := by
  change signedNormalFirstEquiv 2 positive
    ((extChartAt I2 (h.toDiffeomorph.symm x).1)
      (h.toDiffeomorph.symm
        ((PartialDiffeomorph.subtypeVal (I := I3) h.neighborhood ⟨x⟩).symm y)).1,
      ((h.toDiffeomorph.symm
        ((PartialDiffeomorph.subtypeVal (I := I3) h.neighborhood ⟨x⟩).symm y)).2 : ℝ)) 0 = _
  rw [signedNormalFirstEquiv_zero, h.neighborhood_inverse x
    (h.boundaryChart_source_subset x positive hy)]
  rfl

variable [CompactSpace S] [Nonempty S] [ConnectedSpace S] [T2Space M]
    [ConnectedSpace M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]

omit [IsManifold I2 ∞ S] in
theorem finiteTime_eq_zero_iff_mem_sphere (x : h.neighborhood) :
    h.finiteTime x = 0 ↔ x.val ∈ range e := by
  rw [← h.collarSignedValue_eq_zero_iff,
    ← h.sideDefiningFunction_of_mem_neighborhood x.property]
  exact h.sideDefiningFunction_eq_zero_iff x.val

variable [IsManifold I3 ∞ M]

theorem exists_boundaryAtlas_of_collar_side
    (positive : Bool) {K V : Set M} (hV : IsOpen V) (hK : K = V ∪ range e)
    (hdisj : Disjoint V (range e))
    (hmem : ∀ y : h.neighborhood, y.val ∈ K ↔
      0 ≤ if positive then h.finiteTime y else -h.finiteTime y) :
    ∃ C : SmoothBoundaryAtlas I3 3 K,
      ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range e := by
  classical
  have hc : ∀ x : K, ∃ φ : _root_.PartialDiffeomorph I3 I3 M E3 ∞,
      x.val ∈ φ.source ∧ (∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0) ∧
      (φ x.val 0 = 0 ↔ x.val ∈ range e) := by
    intro x
    by_cases hxN : x.val ∈ h.neighborhood
    · let xN : h.neighborhood := ⟨x.val, hxN⟩
      refine ⟨h.boundaryChart xN positive, h.boundaryChart_mem_source xN positive, ?_, ?_⟩
      · intro y hy
        rw [h.boundaryChart_zero xN positive hy]
        exact hmem ⟨y, h.boundaryChart_source_subset xN positive hy⟩
      · rw [h.boundaryChart_zero xN positive (h.boundaryChart_mem_source xN positive)]
        cases positive <;> simpa using h.finiteTime_eq_zero_iff_mem_sphere xN
    · have hxV : x.val ∈ V := by
        have : x.val ∈ V ∪ range e := by simpa only [hK] using x.property
        exact this.resolve_right (fun hs ↦ hxN (h.zeroSlice_subset_neighborhood hs))
      obtain ⟨φ, hxφ, hφV, hpos⟩ := exists_positiveChart_of_mem_open (n := 3) hV hxV
      refine ⟨φ, hxφ, ?_, ?_⟩
      · intro y hy
        exact iff_of_true (by rw [hK]; exact Or.inl (hφV hy)) (hpos y hy).le
      · exact iff_of_false (ne_of_gt (hpos x.val hxφ))
          (fun hs ↦ Set.disjoint_left.mp hdisj hxV hs)
  choose φ hm hi hz using hc
  exact ⟨{ ambientChart := φ, mem_source := hm, mem_iff := hi }, hz⟩

theorem exists_boundaryAtlas_closure_negativeSide :
    ∃ C : SmoothBoundaryAtlas I3 3 (closure h.toTwoSidedCollar.negativeSide),
      ∀ x : (closure h.toTwoSidedCollar.negativeSide : Set M),
        C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range e := by
  apply h.exists_boundaryAtlas_of_collar_side false h.toTwoSidedCollar.isOpen_negativeSide
    h.toTwoSidedCollar.closure_negativeSide
    h.toTwoSidedCollar.zeroSlice_disjoint_negativeSide.symm
  intro y
  rw [h.toTwoSidedCollar.closure_negativeSide, mem_union,
    ← h.finiteTime_neg_iff_mem_negativeSide, ← h.finiteTime_eq_zero_iff_mem_sphere]
  simp [le_iff_lt_or_eq]

theorem exists_boundaryAtlas_closure_positiveSide :
    ∃ C : SmoothBoundaryAtlas I3 3 (closure h.toTwoSidedCollar.positiveSide),
      ∀ x : (closure h.toTwoSidedCollar.positiveSide : Set M),
        C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range e := by
  apply h.exists_boundaryAtlas_of_collar_side true h.toTwoSidedCollar.isOpen_positiveSide
    h.toTwoSidedCollar.closure_positiveSide
    h.toTwoSidedCollar.zeroSlice_disjoint_positiveSide.symm
  intro y
  rw [h.toTwoSidedCollar.closure_positiveSide, mem_union,
    ← h.finiteTime_pos_iff_mem_positiveSide, ← h.finiteTime_eq_zero_iff_mem_sphere]
  simp [le_iff_lt_or_eq, eq_comm]

end DifferentialGeometry.Topology.SmoothTwoSidedCollar
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/SmoothCollarBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/SmoothSphereSeparation.lean ======
section


set_option autoImplicit false

open Function Manifold Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace DifferentialGeometry.Topology.ThreeManifold

variable {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞ M]
    [SimplyConnectedSpace M]
    {e : SphereTwo → M}

theorem nonempty_connectedComponents_complement_equiv_bool_of_smoothSphereEmbedding
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞ e) :
    Nonempty (ConnectedComponents ((range e)ᶜ : Set M) ≃ Bool) := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨c⟩ := exists_smoothTwoSidedCollar_of_smoothSphereEmbedding e he
  exact ⟨c.toTwoSidedCollar.connectedComponentsComplementEquivBool⟩

theorem exists_boundaryAtlas_closure_component_of_smoothSphereEmbedding
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞ e)
    (p : ((range e)ᶜ : Set M)) :
    ∃ C : SmoothBoundaryAtlas (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) 3
        (closure (Subtype.val '' connectedComponent p)),
      ∀ q : (closure (Subtype.val '' connectedComponent p) : Set M),
        C.ambientChart q q.val 0 = 0 ↔ q.val ∈ range e := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨c⟩ := exists_smoothTwoSidedCollar_of_smoothSphereEmbedding e he
  let h := c.toTwoSidedCollar
  rcases h.component_eq_negative_or_positive p with hp | hp
  · have hside : Subtype.val '' connectedComponent p = h.negativeSide :=
      congrArg (fun s : Set h.complement ↦ Subtype.val '' s)
        (ConnectedComponents.coe_eq_coe.mp hp)
    rw [hside]
    exact c.exists_boundaryAtlas_closure_negativeSide
  · have hside : Subtype.val '' connectedComponent p = h.positiveSide :=
      congrArg (fun s : Set h.complement ↦ Subtype.val '' s)
        (ConnectedComponents.coe_eq_coe.mp hp)
    rw [hside]
    exact c.exists_boundaryAtlas_closure_positiveSide

theorem exists_chartedSpace_closure_component_of_smoothSphereEmbedding
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞ e)
    (p : ((range e)ᶜ : Set M)) :
    ∃ c : ChartedSpace (EuclideanHalfSpace 3)
        (closure (Subtype.val '' connectedComponent p) : Set M),
      letI := c
      IsManifold (modelWithCornersEuclideanHalfSpace 3) ∞
        (closure (Subtype.val '' connectedComponent p) : Set M) ∧
      ContMDiff (modelWithCornersEuclideanHalfSpace 3)
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞
        (Subtype.val : (closure (Subtype.val '' connectedComponent p) : Set M) → M) ∧
      ∀ q : (closure (Subtype.val '' connectedComponent p) : Set M),
        (modelWithCornersEuclideanHalfSpace 3).IsBoundaryPoint q ↔ q.val ∈ range e := by
  obtain ⟨C, hC⟩ := exists_boundaryAtlas_closure_component_of_smoothSphereEmbedding he p
  exact ⟨C.toChartedSpace, C.isManifold, C.contMDiff_subtype_val,
    fun q ↦ (C.isBoundaryPoint_iff q).trans (hC q)⟩

theorem sphere_separation_of_smoothSphereEmbedding
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞ e) :
    Nonempty (ConnectedComponents ((range e)ᶜ : Set M) ≃ Bool) ∧
    ∀ p : ((range e)ᶜ : Set M),
      ∃ c : ChartedSpace (EuclideanHalfSpace 3)
          (closure (Subtype.val '' connectedComponent p) : Set M),
        letI := c
        IsManifold (modelWithCornersEuclideanHalfSpace 3) ∞
          (closure (Subtype.val '' connectedComponent p) : Set M) ∧
        ContMDiff (modelWithCornersEuclideanHalfSpace 3)
          (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞
          (Subtype.val : (closure (Subtype.val '' connectedComponent p) : Set M) → M) ∧
        ∀ q : (closure (Subtype.val '' connectedComponent p) : Set M),
          (modelWithCornersEuclideanHalfSpace 3).IsBoundaryPoint q ↔ q.val ∈ range e :=
  ⟨nonempty_connectedComponents_complement_equiv_bool_of_smoothSphereEmbedding he,
    exists_chartedSpace_closure_component_of_smoothSphereEmbedding he⟩

theorem simplyConnectedSpace_closure_component_of_smoothSphereEmbedding
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞ M]
    [SimplyConnectedSpace M] {e : SphereTwo → M}
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞ e)
    (p : ((range e)ᶜ : Set M)) :
    SimplyConnectedSpace (closure (Subtype.val '' connectedComponent p) : Set M) := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨c⟩ := exists_smoothTwoSidedCollar_of_smoothSphereEmbedding e he
  let h := c.toTwoSidedCollar
  rcases h.component_eq_negative_or_positive p with hp | hp
  · have hside : Subtype.val '' connectedComponent p = h.negativeSide :=
      congrArg (fun s : Set h.complement ↦ Subtype.val '' s)
        (ConnectedComponents.coe_eq_coe.mp hp)
    rw [hside]
    exact h.simplyConnectedSpace_closure_sides.1
  · have hside : Subtype.val '' connectedComponent p = h.positiveSide :=
      congrArg (fun s : Set h.complement ↦ Subtype.val '' s)
        (ConnectedComponents.coe_eq_coe.mp hp)
    rw [hside]
    exact h.simplyConnectedSpace_closure_sides.2

theorem exists_twoSided_side_data_of_smoothSphereEmbedding
    [CompactSpace M] [ConnectedSpace M]
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞ e) :
    ∃ B C : Set M, IsOpen B ∧ IsOpen C ∧ IsConnected B ∧ IsConnected C ∧
      IsCompact (closure B) ∧ IsCompact (closure C) ∧
      B ⊆ (Set.range e)ᶜ ∧ C ⊆ (Set.range e)ᶜ ∧ Disjoint B C ∧
      B ∪ C = (Set.range e)ᶜ ∧
      closure B = B ∪ Set.range e ∧ closure C = C ∪ Set.range e ∧
      frontier B = Set.range e ∧ frontier C = Set.range e := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨c⟩ := exists_smoothTwoSidedCollar_of_smoothSphereEmbedding e he
  let h := c.toTwoSidedCollar
  have hconn : ∀ y : h.complement, IsConnected (Subtype.val '' connectedComponent y) :=
    fun y => isConnected_connectedComponent.image (Subtype.val : h.complement → M)
      continuous_subtype_val.continuousOn
  exact ⟨h.negativeSide, h.positiveSide, h.isOpen_negativeSide, h.isOpen_positiveSide,
    hconn h.negativePoint, hconn h.positivePoint,
    isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _),
    isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _),
    h.negativeSide_subset_complement, h.positiveSide_subset_complement,
    h.disjoint_negativeSide_positiveSide, h.complement_eq_negativeSide_union_positiveSide.symm,
    h.closure_negativeSide, h.closure_positiveSide, h.frontier_negativeSide,
    h.frontier_positiveSide⟩

end DifferentialGeometry.Topology.ThreeManifold
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/SmoothSphereSeparation.lean ======
