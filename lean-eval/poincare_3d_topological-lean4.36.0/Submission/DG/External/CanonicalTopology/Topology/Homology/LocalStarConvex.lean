-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/StarConvexComplement.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalStarConvex.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeComparison
import Submission.DG.External.CanonicalTopology.Topology.Homology.CochainHomotopy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/StarConvexComplement.lean ======
section


noncomputable section

open ContinuousMap Set Metric
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def complementPointInclusion {K : Set E} {c : E} (hc : c ∈ K) :
    C((Kᶜ : Set E), ({c}ᶜ : Set E)) :=
  ContinuousMap.inclusion (compl_subset_compl.mpr (singleton_subset_iff.mpr hc))

private def radialExpansion (c : E) (r : ℝ) : C(unitInterval × ({c}ᶜ : Set E), E) where
  toFun p := c + (1 + (1 - p.1.val) * r / ‖p.2.val - c‖) • (p.2.val - c)
  continuous_toFun := by
    apply Continuous.add continuous_const
    apply Continuous.smul
    · apply Continuous.add (M := ℝ) continuous_const
      apply Continuous.div₀
      · fun_prop
      · fun_prop
      · intro p
        exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr p.2.property)
    · fun_prop

private theorem radialExpansion_norm (c : E) (r : ℝ) (hr : 0 ≤ r)
    (t : unitInterval) (x : ({c}ᶜ : Set E)) :
    ‖radialExpansion c r (t, x) - c‖ = ‖x.val - c‖ + (1 - t.val) * r := by
  have hx : 0 < ‖x.val - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr x.property)
  have hs : 0 ≤ (1 - t.val) * r := mul_nonneg (sub_nonneg.mpr t.property.2) hr
  change ‖(c + (1 + (1 - t.val) * r / ‖x.val - c‖) • (x.val - c)) - c‖ = _
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

private theorem radialExpansion_one (c : E) (r : ℝ) (x : ({c}ᶜ : Set E)) :
    radialExpansion c r (1, x) = x.val := by
  simp [radialExpansion]

private theorem radialExpansion_zero_mem_closedBall_complement
    (c : E) (r : ℝ) (hr : 0 ≤ r) (x : ({c}ᶜ : Set E)) :
    radialExpansion c r (0, x) ∈ (closedBall c r)ᶜ := by
  simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
  rw [radialExpansion_norm c r hr]
  have hx : 0 < ‖x.val - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr x.property)
  change r < ‖x.val - c‖ + (1 - (0 : ℝ)) * r
  linarith

private theorem starConvex_radialExpansion_mem_complement
    {K : Set E} {c : E} (hs : StarConvex ℝ c K) (r : ℝ) (hr : 0 ≤ r)
    (t : unitInterval) (x : ({c}ᶜ : Set E)) (hx : x.val ∉ K) :
    radialExpansion c r (t, x) ∈ Kᶜ := by
  let a : ℝ := 1 + (1 - t.val) * r / ‖x.val - c‖
  have ha : 1 ≤ a := by
    dsimp [a]
    exact le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (sub_nonneg.mpr t.property.2) hr) (norm_nonneg _))
  have ha0 : a ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ha)
  intro h
  have hshrink := hs.add_smul_sub_mem h (inv_nonneg.mpr (zero_le_one.trans ha))
    (inv_le_one_of_one_le₀ ha)
  apply hx
  change c + a⁻¹ • ((c + a • (x.val - c)) - c) ∈ K at hshrink
  have heq : c + a⁻¹ • ((c + a • (x.val - c)) - c) = x.val := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    abel
  exact heq ▸ hshrink

private def starConvexComplementPush {K : Set E} (c : E) (r : ℝ) (hr : 0 ≤ r)
    (hK : K ⊆ closedBall c r) : C(({c}ᶜ : Set E), (Kᶜ : Set E)) := by
  let f : C(({c}ᶜ : Set E), E) :=
    (radialExpansion c r).comp ⟨fun x => ((0 : unitInterval), x),
      continuous_const.prodMk continuous_id⟩
  have hf (x : ({c}ᶜ : Set E)) : f x ∈ Kᶜ :=
    fun hx => radialExpansion_zero_mem_closedBall_complement c r hr x (hK hx)
  exact ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk hf⟩

private def starConvexComplementHomotopyEquivOfBound {K : Set E} {c : E}
    (hc : c ∈ K) (hs : StarConvex ℝ c K) (r : ℝ) (hr : 0 ≤ r)
    (hK : K ⊆ closedBall c r) : (Kᶜ : Set E) ≃ₕ ({c}ᶜ : Set E) where
  toFun := complementPointInclusion hc
  invFun := starConvexComplementPush c r hr hK
  left_inv := by
    refine ⟨⟨⟨fun p => ⟨radialExpansion c r (p.1, complementPointInclusion hc p.2), ?_⟩,
      ?_⟩, ?_, ?_⟩⟩
    · exact starConvex_radialExpansion_mem_complement hs r hr p.1
        (complementPointInclusion hc p.2) p.2.property
    · apply Continuous.subtype_mk
      exact (radialExpansion c r).continuous.comp
        (continuous_fst.prodMk ((complementPointInclusion hc).continuous.comp continuous_snd))
    · intro x
      rfl
    · intro x
      exact Subtype.ext (radialExpansion_one c r _)
  right_inv := by
    refine ⟨⟨⟨fun p => ⟨radialExpansion c r p, ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · change radialExpansion c r p ≠ c
      apply sub_ne_zero.mp
      apply norm_pos_iff.mp
      rw [radialExpansion_norm c r hr]
      exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr p.2.property))
        (mul_nonneg (sub_nonneg.mpr p.1.property.2) hr)
    · exact (radialExpansion c r).continuous.subtype_mk _
    · intro x
      rfl
    · intro x
      exact Subtype.ext (radialExpansion_one c r _)

def boundedStarConvexComplementHomotopyEquiv {K : Set E} {c : E}
    (hc : c ∈ K) (hs : StarConvex ℝ c K) (hK : Bornology.IsBounded K) :
    (Kᶜ : Set E) ≃ₕ ({c}ᶜ : Set E) :=
  let r := Classical.choose (hK.subset_closedBall_lt 0 c)
  let hr := Classical.choose_spec (hK.subset_closedBall_lt 0 c)
  starConvexComplementHomotopyEquivOfBound hc hs r (le_of_lt hr.1) hr.2

theorem boundedStarConvexComplementHomotopyEquiv_toFun {K : Set E} {c : E}
    (hc : c ∈ K) (hs : StarConvex ℝ c K) (hK : Bornology.IsBounded K) :
    (boundedStarConvexComplementHomotopyEquiv hc hs hK).toFun =
      ContinuousMap.inclusion (compl_subset_compl.mpr (singleton_subset_iff.mpr hc)) := rfl


end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/StarConvexComplement.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalStarConvex.lean ======
section


noncomputable section

open CategoryTheory ContinuousMap Set

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integralSingularChainMap_quasiIso_of_homotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
    QuasiIso (integralSingularChainMap e.toFun) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  exact (integralSingularHomologyHomotopyEquiv n e).bijective

private theorem integralBoundedStarConvexToLocalChainMap_quasiIso {K : Set E} {c : E}
    (hc : c ∈ K) (hs : StarConvex ℝ c K) (hK : Bornology.IsBounded K) :
    QuasiIso (integralRelativeChainMap (ContinuousMap.id E)
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hc))) := by
  have hA : QuasiIso (integralSingularChainMap
      (singularPairRestriction (ContinuousMap.id E)
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hc)))) :=
    integralSingularChainMap_quasiIso_of_homotopyEquiv
      (boundedStarConvexComplementHomotopyEquiv hc hs hK)
  have hE : QuasiIso (integralSingularChainMap (ContinuousMap.id E)) :=
    integralSingularChainMap_quasiIso_of_homotopyEquiv (ContinuousMap.HomotopyEquiv.refl E)
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    (integralRelativeSequenceMap (ContinuousMap.id E)
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hc)))
    (integralRelativeChainSequence_shortExact Kᶜ)
    (integralRelativeChainSequence_shortExact ({c}ᶜ : Set E)) hA hE

def integralBoundedStarConvexLocalHomologyIso (n : ℕ) {K : Set E} {c : E}
    (hc : c ∈ K) (hs : StarConvex ℝ c K) (hK : Bornology.IsBounded K) :
    integralRelativeHomology n Kᶜ ≅ integralLocalHomology n c := by
  let := integralBoundedStarConvexToLocalChainMap_quasiIso hc hs hK
  exact asIso (HomologicalComplex.homologyMap
    (integralRelativeChainMap (ContinuousMap.id E)
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hc))) n)

theorem integralBoundedStarConvexLocalHomologyIso_hom (n : ℕ) {K : Set E} {c : E}
    (hc : c ∈ K) (hs : StarConvex ℝ c K) (hK : Bornology.IsBounded K) :
    (integralBoundedStarConvexLocalHomologyIso n hc hs hK).hom.hom =
      integralRelativeHomologyMap n (ContinuousMap.id E)
        (show Kᶜ ⊆ ({c}ᶜ : Set E) from fun _ hx h => hx (h.symm ▸ hc)) := rfl

theorem integralRelativeCohomologyMap_boundedStarConvex_bijective
    (n : ℕ) {K : Set E} {c : E}
    (hc : c ∈ K) (hs : StarConvex ℝ c K) (hK : Bornology.IsBounded K) :
    Function.Bijective (integralRelativeCohomologyMap n (ContinuousMap.id E)
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hc))) := by
  let hf : MapsTo (ContinuousMap.id E) Kᶜ ({c}ᶜ : Set E) :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr hc)
  let e := boundedStarConvexComplementHomotopyEquiv hc hs hK
  have he : singularPairRestriction (ContinuousMap.id E) hf = e.toFun := by
    rw [boundedStarConvexComplementHomotopyEquiv_toFun]
    rfl
  change Function.Bijective (integralRelativeCohomologyMap n (ContinuousMap.id E) hf)
  apply integralRelativeCohomologyMap_bijective_of_absolute_and_subspace
  · intro k
    rw [integralSingularCohomologyMap_id]
    exact Function.bijective_id
  · intro k
    rw [he]
    exact integralSingularCohomologyMap_bijective_of_homotopyEquiv e k

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalStarConvex.lean ======
