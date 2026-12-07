-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ProjectiveSpace/AffineThree.lean, DifferentialGeometry/Topology/ProjectiveSpace/AffineThreeBall.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ProjectiveCapCore.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.RicciSoliton.CylinderQuotientDiffeomorph
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Open
import Submission.DG.Topology.Manifold.LocalDiffeomorphImmersion
import Submission.DG.Topology.ProjectiveSpace.Real
import Submission.DG.Topology.ProjectiveSpace.PuncturedThree
import Submission.DG.Topology.Manifold.PartialDiffeomorphTrans
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveComponentModels
import Submission.DG.Topology.Manifold.ULift
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ProjectiveSpace/AffineThree.lean ======
section


noncomputable section

open scoped Manifold ContDiff
open TopologicalSpace

namespace DifferentialGeometry

open private realProjectiveThreeSplit realProjectiveThreeScalarLine
  realProjectiveThreeScalarLine_apply realProjectiveThreeScalarLine_ext
  realProjectiveThreeScalarLine_smul
  from Submission.DG.Topology.ProjectiveSpace.PuncturedThree

local instance : Fact (Module.finrank Real (EuclideanSpace Real (Fin 4)) = 3 + 1) :=
  ⟨by simp⟩

private def realProjectiveThreeAffineVector (v : EuclideanSpace Real (Fin 3)) :
    EuclideanSpace Real (Fin 4) :=
  realProjectiveThreeSplit.symm (v, realProjectiveThreeScalarLine 1)

private def realProjectiveThreeHeight : EuclideanSpace Real (Fin 4) →L[Real] Real :=
  (PiLp.proj 2 (fun _ : Fin 1 => Real) 0).comp
    ((ContinuousLinearMap.snd Real (EuclideanSpace Real (Fin 3))
      (EuclideanSpace Real (Fin 1))).comp
        realProjectiveThreeSplit.toContinuousLinearMap)

private theorem realProjectiveThreeHeight_affineVector (v : EuclideanSpace Real (Fin 3)) :
    realProjectiveThreeHeight (realProjectiveThreeAffineVector v) = 1 := by
  change (realProjectiveThreeSplit (realProjectiveThreeSplit.symm
    (v, realProjectiveThreeScalarLine 1))).2 0 = 1
  rw [realProjectiveThreeSplit.apply_symm_apply]
  rfl

private theorem realProjectiveThreeAffineVector_ne_zero (v : EuclideanSpace Real (Fin 3)) :
    realProjectiveThreeAffineVector v ≠ 0 := by
  intro h
  have hh := realProjectiveThreeHeight_affineVector v
  rw [h, map_zero] at hh
  exact zero_ne_one hh

def realProjectiveThreeAffineLift (v : EuclideanSpace Real (Fin 3)) :
    Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1 :=
  ⟨NormedSpace.normalize (realProjectiveThreeAffineVector v),
    mem_sphere_zero_iff_norm.mpr
      (NormedSpace.norm_normalize (realProjectiveThreeAffineVector_ne_zero v))⟩

def realProjectiveThreeAffineChart (v : EuclideanSpace Real (Fin 3)) :
    RealProjectiveThreeSpace :=
  realProjectiveSpaceQuotientMap (realProjectiveThreeAffineLift v)

private theorem realProjectiveThreeAffineLift_coe (v : EuclideanSpace Real (Fin 3)) :
    (realProjectiveThreeAffineLift v : EuclideanSpace Real (Fin 4)) =
      ‖realProjectiveThreeAffineVector v‖⁻¹ • realProjectiveThreeAffineVector v :=
  rfl

private theorem realProjectiveThreeHeight_affineLift (v : EuclideanSpace Real (Fin 3)) :
    realProjectiveThreeHeight (realProjectiveThreeAffineLift v) =
      ‖realProjectiveThreeAffineVector v‖⁻¹ := by
  rw [realProjectiveThreeAffineLift_coe, map_smul,
    realProjectiveThreeHeight_affineVector, smul_eq_mul, mul_one]

private theorem realProjectiveThreeHeight_affineLift_pos (v : EuclideanSpace Real (Fin 3)) :
    0 < realProjectiveThreeHeight (realProjectiveThreeAffineLift v) := by
  rw [realProjectiveThreeHeight_affineLift]
  exact inv_pos.mpr (norm_pos_iff.mpr (realProjectiveThreeAffineVector_ne_zero v))

private def realProjectiveThreePositiveHemisphere :
    Opens (Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1) :=
  ⟨{z | 0 < realProjectiveThreeHeight z.1},
    isOpen_lt continuous_const
      (realProjectiveThreeHeight.continuous.comp continuous_subtype_val)⟩

private def realProjectiveThreeAffineLiftPositive (v : EuclideanSpace Real (Fin 3)) :
    realProjectiveThreePositiveHemisphere :=
  ⟨realProjectiveThreeAffineLift v, realProjectiveThreeHeight_affineLift_pos v⟩

private def realProjectiveThreeAffineInverse (z : realProjectiveThreePositiveHemisphere) :
    EuclideanSpace Real (Fin 3) :=
  (realProjectiveThreeHeight z.1.1)⁻¹ • (realProjectiveThreeSplit z.1.1).1

private theorem realProjectiveThreeAffineInverse_left_inv (v : EuclideanSpace Real (Fin 3)) :
    realProjectiveThreeAffineInverse (realProjectiveThreeAffineLiftPositive v) = v := by
  change (realProjectiveThreeHeight (realProjectiveThreeAffineLift v))⁻¹ •
    (realProjectiveThreeSplit (realProjectiveThreeAffineLift v)).1 = v
  rw [realProjectiveThreeHeight_affineLift, realProjectiveThreeAffineLift_coe,
    map_smul, realProjectiveThreeAffineVector,
    realProjectiveThreeSplit.apply_symm_apply]
  change (‖realProjectiveThreeAffineVector v‖⁻¹)⁻¹ •
    (‖realProjectiveThreeAffineVector v‖⁻¹ • v) = v
  rw [inv_inv, smul_smul, mul_inv_cancel₀
    (norm_ne_zero_iff.mpr (realProjectiveThreeAffineVector_ne_zero v)), one_smul]

private theorem realProjectiveThreeAffineInverse_right_inv
    (z : realProjectiveThreePositiveHemisphere) :
    realProjectiveThreeAffineLiftPositive (realProjectiveThreeAffineInverse z) = z := by
  have hv : realProjectiveThreeAffineVector (realProjectiveThreeAffineInverse z) =
      (realProjectiveThreeHeight z.1.1)⁻¹ • z.1.1 := by
    apply realProjectiveThreeSplit.injective
    rw [realProjectiveThreeAffineVector, realProjectiveThreeSplit.apply_symm_apply, map_smul]
    apply Prod.ext
    · rfl
    · change realProjectiveThreeScalarLine 1 =
        (realProjectiveThreeHeight z.1.1)⁻¹ • (realProjectiveThreeSplit z.1.1).2
      rw [← realProjectiveThreeScalarLine_ext (realProjectiveThreeSplit z.1.1).2,
        ← realProjectiveThreeScalarLine_smul]
      change realProjectiveThreeScalarLine 1 =
        realProjectiveThreeScalarLine
          ((realProjectiveThreeHeight z.1.1)⁻¹ * realProjectiveThreeHeight z.1.1)
      rw [inv_mul_cancel₀ (ne_of_gt z.2)]
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.normalize
    (realProjectiveThreeAffineVector (realProjectiveThreeAffineInverse z)) = z.1.1
  rw [hv, NormedSpace.normalize_smul_of_pos
      (inv_pos.mpr (show 0 < realProjectiveThreeHeight z.1.1 from z.2)),
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere z.1)]

private theorem realProjectiveThreeAffineLift_contMDiff :
    ContMDiff (𝓡 3) (𝓡 3) ∞ realProjectiveThreeAffineLift := by
  have hv : ContMDiff (𝓡 3) 𝓘(Real, EuclideanSpace Real (Fin 4)) ∞
      realProjectiveThreeAffineVector :=
    realProjectiveThreeSplit.symm.contDiff.contMDiff.comp
      (contMDiff_id.prodMk_space contMDiff_const)
  have hn : ContMDiff (𝓡 3) 𝓘(Real, Real) ∞
      (fun v => ‖realProjectiveThreeAffineVector v‖⁻¹) := by
    intro v
    exact ((contDiffAt_norm Real (realProjectiveThreeAffineVector_ne_zero v)).comp_contMDiffAt
      hv.contMDiffAt).inv₀ (norm_ne_zero_iff.mpr (realProjectiveThreeAffineVector_ne_zero v))
  have hmem (v) : ‖realProjectiveThreeAffineVector v‖⁻¹ • realProjectiveThreeAffineVector v ∈
      Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1 :=
    (realProjectiveThreeAffineLift v).2
  exact (hn.smul hv).codRestrict_sphere (n := 3) hmem

private theorem realProjectiveThreeAffineInverse_contMDiff :
    ContMDiff (𝓡 3) (𝓡 3) ∞ realProjectiveThreeAffineInverse := by
  have hsphere : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : realProjectiveThreePositiveHemisphere →
        Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1) :=
    contMDiff_subtype_val (U := realProjectiveThreePositiveHemisphere)
  have he : ContMDiff (𝓡 3) 𝓘(Real, EuclideanSpace Real (Fin 4)) ∞
      (fun z : realProjectiveThreePositiveHemisphere => z.1.1) :=
    contMDiff_coe_sphere.comp hsphere
  have ht : ContMDiff (𝓡 3) 𝓘(Real, Real) ∞
      (fun z : realProjectiveThreePositiveHemisphere => realProjectiveThreeHeight z.1.1) :=
    realProjectiveThreeHeight.contDiff.contMDiff.comp he
  have hu : ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun z : realProjectiveThreePositiveHemisphere => (realProjectiveThreeSplit z.1.1).1) :=
    (ContinuousLinearMap.fst Real (EuclideanSpace Real (Fin 3))
      (EuclideanSpace Real (Fin 1))).contDiff.contMDiff.comp
        (realProjectiveThreeSplit.contDiff.contMDiff.comp he)
  exact (ht.inv₀ (fun z => ne_of_gt z.2)).smul hu

private def realProjectiveThreeAffineDiffeomorph :
    EuclideanSpace Real (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ realProjectiveThreePositiveHemisphere where
  toFun := realProjectiveThreeAffineLiftPositive
  invFun := realProjectiveThreeAffineInverse
  left_inv := realProjectiveThreeAffineInverse_left_inv
  right_inv := realProjectiveThreeAffineInverse_right_inv
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff realProjectiveThreePositiveHemisphere _).mp
      realProjectiveThreeAffineLift_contMDiff
  contMDiff_invFun := realProjectiveThreeAffineInverse_contMDiff

theorem realProjectiveThreeAffineChart_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ realProjectiveThreeAffineChart := by
  have hlift : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ realProjectiveThreeAffineLift :=
    isLocalDiffeomorph_comp
      (isLocalDiffeomorph_subtype_val realProjectiveThreePositiveHemisphere)
      realProjectiveThreeAffineDiffeomorph.isLocalDiffeomorph
  exact isLocalDiffeomorph_comp realProjectiveSpaceQuotientMap_isLocalDiffeomorph hlift

theorem realProjectiveThreeAffineChart_injective :
    Function.Injective realProjectiveThreeAffineChart := by
  intro v w h
  rcases realProjectiveSpaceQuotientMap_eq_iff.mp h with hsame | hneg
  · apply realProjectiveThreeAffineDiffeomorph.injective
    exact Subtype.ext hsame
  · have he := congrArg realProjectiveThreeHeight hneg
    rw [map_neg] at he
    have hv := realProjectiveThreeHeight_affineLift_pos v
    have hw := realProjectiveThreeHeight_affineLift_pos w
    linarith

theorem realProjectiveThreeAffineChart_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ realProjectiveThreeAffineChart :=
  Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
    realProjectiveThreeAffineChart_isLocalDiffeomorph realProjectiveThreeAffineChart_injective

def realProjectiveThreeAffinePartialDiffeomorph :
    PartialDiffeomorph (𝓡 3) (𝓡 3)
      (EuclideanSpace Real (Fin 3)) RealProjectiveThreeSpace ∞ := by
  let U := realProjectiveThreeAffineChart_isLocalDiffeomorph.image
  let _ : Nonempty U := ⟨⟨realProjectiveThreeAffineChart 0, ⟨0, rfl⟩⟩⟩
  exact PartialDiffeomorph.liftTargetOpen
    (Topology.Manifold.diffeomorphOntoImage realProjectiveThreeAffineChart
      realProjectiveThreeAffineChart_isLocalDiffeomorph
      realProjectiveThreeAffineChart_injective).toPartialDiffeomorph rfl

@[simp] theorem realProjectiveThreeAffinePartialDiffeomorph_apply
    (v : EuclideanSpace Real (Fin 3)) :
    realProjectiveThreeAffinePartialDiffeomorph v = realProjectiveThreeAffineChart v :=
  rfl

@[simp] theorem realProjectiveThreeAffinePartialDiffeomorph_source :
    realProjectiveThreeAffinePartialDiffeomorph.source = Set.univ :=
  rfl

@[simp] theorem realProjectiveThreeAffinePartialDiffeomorph_target :
    realProjectiveThreeAffinePartialDiffeomorph.target = Set.range realProjectiveThreeAffineChart :=
  rfl

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Topology/ProjectiveSpace/AffineThree.lean ======

-- ====== begin DifferentialGeometry/Topology/ProjectiveSpace/AffineThreeBall.lean ======
section


section
open private realProjectiveThreeSplit realProjectiveThreeScalarLine
  realProjectiveThreeScalarLine_apply realProjectiveThreeScalarLine_smul
  twoSphereProdRealVector twoSphereProdRealVector_ne_zero twoSphereProdRealToThreeSphere
  twoSphereProdRealToThreeSphere_coe realProjectiveThreeNorthVector realProjectiveThreeNorthPole
  from Submission.DG.Topology.ProjectiveSpace.PuncturedThree

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry

def realProjectiveThreeAffineBallMap (L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    RealProjectiveThreeSpace :=
  realProjectiveThreeAffineChart (L⁻¹ • x)

@[simp] theorem realProjectiveThreeAffineBallMap_zero (L : ℝ) :
    realProjectiveThreeAffineBallMap L 0 = realProjectiveThreeSpacePuncture := by
  simp only [realProjectiveThreeAffineBallMap, smul_zero]
  rfl

theorem realProjectiveThreeAffineBallMap_injective {L : ℝ} (hL : L ≠ 0) :
    Function.Injective (realProjectiveThreeAffineBallMap L) := by
  intro x y hxy
  have h := realProjectiveThreeAffineChart_injective hxy
  have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => L • v) h
  simpa only [smul_smul, mul_inv_cancel₀ hL, one_smul] using hs

private theorem projectiveAffineVector_ne_zero (v : EuclideanSpace ℝ (Fin 3)) :
    realProjectiveThreeSplit.symm (v, realProjectiveThreeScalarLine 1) ≠ 0 := by
  intro h
  have hs := congrArg (fun z => (realProjectiveThreeSplit z).2 0) h
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero,
    realProjectiveThreeScalarLine_apply] at hs
  exact one_ne_zero hs

theorem realProjectiveThreeAffineChart_eq_cylinder_iff
    (v : EuclideanSpace ℝ (Fin 3))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    realProjectiveThreeAffineChart v = realProjectiveSpaceQuotientMap
      (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture p).1 ↔
      p.2 ≠ 0 ∧ v = p.2⁻¹ • (p.1 : EuclideanSpace ℝ (Fin 3)) := by
  have hquot := realProjectiveSpaceQuotientMap_normalize_eq_iff
    (projectiveAffineVector_ne_zero v) (twoSphereProdRealVector_ne_zero p)
  have hpoint :
      (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture p).1 =
        (⟨NormedSpace.normalize (twoSphereProdRealVector p),
          mem_sphere_zero_iff_norm.mpr
            (NormedSpace.norm_normalize (twoSphereProdRealVector_ne_zero p))⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    apply Subtype.ext
    exact twoSphereProdRealToThreeSphere_coe p
  rw [hpoint]
  change realProjectiveSpaceQuotientMap
      (⟨NormedSpace.normalize (realProjectiveThreeSplit.symm
        (v, realProjectiveThreeScalarLine 1)), _⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _ ↔ _
  rw [hquot]
  constructor
  · rintro ⟨c, hc, heq⟩
    have hcoord := congrArg realProjectiveThreeSplit heq
    simp only [twoSphereProdRealVector, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk] at hcoord
    have hfirst : v = c • (p.1 : EuclideanSpace ℝ (Fin 3)) := congrArg Prod.fst hcoord
    have hlast : (1 : ℝ) = c * p.2 := by
      have h := congrArg
        (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) => z.2 0) hcoord
      change (1 : ℝ) = c * p.2 at h
      exact h
    have ht : p.2 ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hlast
      exact one_ne_zero hlast
    have hcInv : c = p.2⁻¹ := by
      calc
        c = (c * p.2) * p.2⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ht, mul_one]
        _ = p.2⁻¹ := by rw [← hlast, one_mul]
    exact ⟨ht, hcInv ▸ hfirst⟩
  · rintro ⟨ht, hv⟩
    refine ⟨p.2⁻¹, inv_ne_zero ht, ?_⟩
    apply realProjectiveThreeSplit.injective
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, twoSphereProdRealVector,
      ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · exact hv
    · ext i
      fin_cases i
      change (1 : ℝ) = p.2⁻¹ * p.2
      exact (inv_mul_cancel₀ ht).symm

theorem realProjectiveThreeCylinderMap_mem_affineBall_iff
    {L : ℝ} (hL : 0 < L)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    realProjectiveSpaceQuotientMap
      (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture p).1 ∈
      realProjectiveThreeAffineBallMap L '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      L < |p.2| := by
  constructor
  · rintro ⟨x, hx, hxp⟩
    have h := (realProjectiveThreeAffineChart_eq_cylinder_iff (L⁻¹ • x) p).mp hxp
    have hxEq : x = (L * p.2⁻¹) • (p.1 : EuclideanSpace ℝ (Fin 3)) := by
      calc
        x = L • (L⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
        _ = (L * p.2⁻¹) • (p.1 : EuclideanSpace ℝ (Fin 3)) := by rw [h.2, smul_smul]
    have hxnorm : ‖x‖ = L / |p.2| := by
      rw [hxEq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL, abs_inv,
        norm_eq_of_mem_sphere, mul_one, div_eq_mul_inv]
    have hxlt : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    rw [hxnorm] at hxlt
    exact (div_lt_one (abs_pos.mpr h.1)).mp hxlt
  · intro ht
    have hnonzero : p.2 ≠ 0 := (abs_pos.mp (hL.trans ht))
    refine ⟨(L * p.2⁻¹) • (p.1 : EuclideanSpace ℝ (Fin 3)), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos hL, abs_inv, norm_eq_of_mem_sphere, mul_one, ← div_eq_mul_inv]
      exact (div_lt_one (abs_pos.mpr hnonzero)).mpr ht
    · apply (realProjectiveThreeAffineChart_eq_cylinder_iff _ p).mpr
      refine ⟨hnonzero, ?_⟩
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

theorem realProjectiveThreeCylinderMap_not_mem_affineBall_iff
    {L : ℝ} (hL : 0 < L)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    realProjectiveSpaceQuotientMap
      (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture p).1 ∉
      realProjectiveThreeAffineBallMap L '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      |p.2| ≤ L := by
  rw [realProjectiveThreeCylinderMap_mem_affineBall_iff hL, not_lt]

theorem realProjectiveThreeAffineBall_complement_preimage
    {L : ℝ} (hL : 0 < L) :
    (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
      realProjectiveSpaceQuotientMap
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture p).1) ⁻¹'
      (realProjectiveThreeAffineBallMap L ''
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ =
      Set.univ ×ˢ Set.Icc (-L) L := by
  ext p
  change (_ ∉ realProjectiveThreeAffineBallMap L ''
    Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔ _
  rw [realProjectiveThreeCylinderMap_not_mem_affineBall_iff hL]
  simpa only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc] using
    (abs_le : |p.2| ≤ L ↔ -L ≤ p.2 ∧ p.2 ≤ L)

theorem realProjectiveThreeAffineBall_complement_eq_cylinder_image
    {L : ℝ} (hL : 0 < L) :
    (realProjectiveThreeAffineBallMap L ''
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ =
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
        realProjectiveSpaceQuotientMap
          (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture p).1) ''
        (Set.univ ×ˢ Set.Icc (-L) L) := by
  ext q
  constructor
  · intro hq
    have hne : q ≠ realProjectiveThreeSpacePuncture := by
      intro heq
      apply hq
      refine ⟨0, by simp, ?_⟩
      exact (realProjectiveThreeAffineBallMap_zero L).trans heq.symm
    obtain ⟨z, hz⟩ := realProjectiveSpaceQuotientMap_surjective q
    let z' : threeSphereAwayFromRealProjectivePuncture :=
      ⟨z, fun h => hne (hz.symm.trans h)⟩
    let p := twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.symm z'
    have hp : realProjectiveSpaceQuotientMap
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture p).1 = q := by
      have h := congrArg
        (fun y : threeSphereAwayFromRealProjectivePuncture => realProjectiveSpaceQuotientMap y.1)
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.apply_symm_apply z')
      exact h.trans hz
    have hbound : |p.2| ≤ L :=
      (realProjectiveThreeCylinderMap_not_mem_affineBall_iff hL p).mp (hp ▸ hq)
    exact ⟨p, ⟨Set.mem_univ _, abs_le.mp hbound⟩, hp⟩
  · rintro ⟨p, hp, rfl⟩
    exact (realProjectiveThreeCylinderMap_not_mem_affineBall_iff hL p).mpr
      (abs_le.mpr hp.2)


end DifferentialGeometry

end

end

section
noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry

private def projectiveAffineBallScale (L : ℝ) (hL : L ≠ 0) :
    (EuclideanSpace ℝ (Fin 3)) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun x := L⁻¹ • x
  invFun x := L • x
  left_inv x := by
    change L • (L⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hL, one_smul]
  right_inv x := by
    change L⁻¹ • (L • x) = x
    rw [smul_smul, inv_mul_cancel₀ hL, one_smul]
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => L⁻¹ • x) from
    (contDiff_id (𝕜 := ℝ)).const_smul (L⁻¹ : ℝ)).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => L • x) from
    (contDiff_id (𝕜 := ℝ)).const_smul L).contMDiff

def realProjectiveThreeAffineBall (L : ℝ) (hL : L ≠ 0) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) RealProjectiveThreeSpace ∞ :=
  (projectiveAffineBallScale L hL).toPartialDiffeomorph.trans
    realProjectiveThreeAffinePartialDiffeomorph

@[simp] theorem realProjectiveThreeAffineBall_apply (L : ℝ) (hL : L ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    realProjectiveThreeAffineBall L hL x = realProjectiveThreeAffineBallMap L x := rfl

@[simp] theorem realProjectiveThreeAffineBall_source (L : ℝ) (hL : L ≠ 0) :
    (realProjectiveThreeAffineBall L hL).source = Set.univ := by
  change Set.univ ∩ (projectiveAffineBallScale L hL) ⁻¹'
    realProjectiveThreeAffinePartialDiffeomorph.source = Set.univ
  rw [realProjectiveThreeAffinePartialDiffeomorph_source]
  simp

theorem realProjectiveThreeAffineBall_contains_closedBall (L : ℝ) (hL : L ≠ 0) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆
      (realProjectiveThreeAffineBall L hL).source := by
  rw [realProjectiveThreeAffineBall_source]
  exact Set.subset_univ _

theorem realProjectiveThreeAffineBall_complement_eq_slab_image
    {L : ℝ} (hL : 0 < L) :
    (realProjectiveThreeAffineBall L hL.ne' ''
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ =
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
        realProjectiveSpaceQuotientMap
          (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture p).1) ''
        (Set.univ ×ˢ Set.Icc (-L) L) := by
  have hmaps : (realProjectiveThreeAffineBall L hL.ne' :
      EuclideanSpace ℝ (Fin 3) → RealProjectiveThreeSpace) =
      realProjectiveThreeAffineBallMap L := by
    funext x
    exact realProjectiveThreeAffineBall_apply L hL.ne' x
  rw [hmaps]
  exact realProjectiveThreeAffineBall_complement_eq_cylinder_image hL

end DifferentialGeometry

end

end
end
-- ====== end DifferentialGeometry/Topology/ProjectiveSpace/AffineThreeBall.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ProjectiveCapCore.lean ======
section


section
noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private theorem capCore_of_puncturedProjectiveDiffeomorph
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮I3, I3⟯ M)
    (ball : PartialDiffeomorph I3 I3 ThreeSpace RealProjectiveThreeSpace ∞)
    (hball : Metric.closedBall (0 : ThreeSpace) 2 ⊆ ball.source)
    (hcenter : ball 0 = realProjectiveThreeSpacePuncture) :
    ∃ F : PartialDiffeomorph I3 I3 RealProjectiveThreeSpace M ∞,
      F.source = {q | q ≠ realProjectiveThreeSpacePuncture} ∧
      (∀ q : PuncturedRealProjectiveThreeSpace, F q.val = e q) ∧
      Nonempty (CapCore (F '' (ball '' Metric.ball (0 : ThreeSpace) 1)ᶜ)) := by
  let O : TopologicalSpace.Opens RealProjectiveThreeSpace :=
    ⟨{q | q ≠ realProjectiveThreeSpacePuncture}, isOpen_compl_singleton⟩
  let : Nonempty O := by
    let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
    let y := twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture (z,0)
    exact ⟨⟨realProjectiveSpaceQuotientMap y.val,y.property⟩⟩
  let G : PartialDiffeomorph I3 I3 M RealProjectiveThreeSpace ∞ :=
    PartialDiffeomorph.liftTargetOpen (U := O) e.symm.toPartialDiffeomorph rfl
  let F := G.symm
  have hFsource : F.source = {q | q ≠ realProjectiveThreeSpacePuncture} := rfl
  have hFe (q : PuncturedRealProjectiveThreeSpace) : F q.val = e q := by
    have heq : G (e q) = q := by
      change ((e.symm (e q) : PuncturedRealProjectiveThreeSpace) : RealProjectiveThreeSpace) = q.val
      simp
    change G.toPartialEquiv.invFun q.val = e q
    rw [← heq]
    exact G.left_inv' (show e q ∈ G.source from mem_univ _)
  let K := (ball '' Metric.ball (0 : ThreeSpace) 1)ᶜ
  have hK : K ⊆ F.source := by
    intro q hq
    change q ≠ realProjectiveThreeSpacePuncture
    intro heq
    exact hq ⟨0, by simp, hcenter.trans heq.symm⟩
  let Z := ULift.{u} RealProjectiveThreeSpace
  let : ChartedSpace ThreeSpace Z := Topology.uliftChartedSpace _ _
  let : IsManifold I3 ∞ Z := Topology.isManifold_ulift I3 _
  let lift : RealProjectiveThreeSpace ≃ₘ⟮I3,I3⟯ Z := Topology.uliftDiffeomorph I3 _
  let bp := ball.trans lift.toPartialDiffeomorph
  let fp := lift.symm.toPartialDiffeomorph.trans F
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let pr : ProjectivePresentation Z :=
    { quotient := fun x => lift (realProjectiveThreePresentation.quotient x)
      smooth := lift.contMDiff.comp realProjectiveThreePresentation.smooth
      onto := lift.surjective.comp realProjectiveThreePresentation.onto
      fibers := fun a b => (lift.injective.eq_iff).trans (realProjectiveThreePresentation.fibers a b)
      local_diffeo := by
        intro x
        have hl := lift.isLocalDiffeomorph
        have hq := realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
        exact ((isLocalDiffeomorph_comp hl hq).mfderivToContinuousLinearEquiv (by simp) x).bijective }
  have hb : Metric.closedBall (0 : ThreeSpace) 2 ⊆ bp.source := by
    intro x hx
    exact ⟨hball hx, mem_univ _⟩
  have hbimage : bp '' Metric.ball (0 : ThreeSpace) 1 =
      lift '' (ball '' Metric.ball (0 : ThreeSpace) 1) := by
    rw [Set.image_image]
    rfl
  have hc : (bp '' Metric.ball (0 : ThreeSpace) 1)ᶜ = lift '' K := by
    rw [hbimage]
    change (lift.toHomeomorph '' (ball '' Metric.ball (0 : ThreeSpace) 1))ᶜ =
      lift.toHomeomorph '' K
    rw [lift.toHomeomorph.image_compl]
  have hcontains : (bp '' Metric.ball (0 : ThreeSpace) 1)ᶜ ⊆ fp.source := by
    rw [hc]
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨mem_univ _, ?_⟩
    change lift.symm (lift q) ∈ F.source
    rw [Diffeomorph.symm_apply_apply]
    exact hK hq
  have heq : fp '' (bp '' Metric.ball (0 : ThreeSpace) 1)ᶜ = F '' K := by
    rw [hc, Set.image_image]
    congr 1
  exact ⟨F,hFsource,hFe,⟨CapCore.projective Z pr bp hb fp hcontains heq⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end

section
noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private theorem capCore_diagonalSlab
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮IC, I3⟯ M)
    {L : ℝ} (hL : 0 < L) :
    Nonempty (CapCore (d '' (Geometry.cylinderDiagonalQuotientMap ''
      (univ ×ˢ Icc (-L) L)))) := by
  let E := Geometry.cylinderDiagonalQuotientDiffeomorph
  let e := E.symm.trans d
  obtain ⟨F,hFsource,hFe,hcore⟩ := capCore_of_puncturedProjectiveDiffeomorph e
    (realProjectiveThreeAffineBall L hL.ne')
    (realProjectiveThreeAffineBall_contains_closedBall L hL.ne')
    (by rw [realProjectiveThreeAffineBall_apply, realProjectiveThreeAffineBallMap_zero])
  have heq : F '' (realProjectiveThreeAffineBall L hL.ne' ''
      Metric.ball (0 : ThreeSpace) 1)ᶜ =
      d '' (Geometry.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) := by
    rw [realProjectiveThreeAffineBall_complement_eq_slab_image hL, Set.image_image,
      Set.image_image]
    apply Set.image_congr
    intro p hp
    have hh := hFe (E (Geometry.cylinderDiagonalQuotientMap p))
    have hproj : (E (Geometry.cylinderDiagonalQuotientMap p)).val =
        realProjectiveSpaceQuotientMap
          (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture p).val := rfl
    rw [hproj] at hh
    change F _ = d (E.symm (E (Geometry.cylinderDiagonalQuotientMap p))) at hh
    simpa only [Diffeomorph.symm_apply_apply] using hh
  rw [heq] at hcore
  exact hcore

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ProjectiveCapCore.lean ======
