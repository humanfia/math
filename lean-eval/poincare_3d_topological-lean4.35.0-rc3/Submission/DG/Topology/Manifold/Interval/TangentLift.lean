-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/Interval/Tangent.lean, DifferentialGeometry/Topology/Manifold/Interval/TangentLift.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Geometry.Manifold.Diffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/Interval/Tangent.lean ======
section


open Set Function Manifold Bundle
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.Interval

variable {a b : ℝ} [Fact (a < b)]

def tangentCoordinateIcc (z : Icc a b) : TangentSpace (𝓡∂ 1) z ≃L[ℝ] ℝ := by
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡∂ 1) z) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
  let _ : T2Space (TangentSpace (𝓡∂ 1) z) :=
    inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 1)))
  let L : TangentSpace (𝓡∂ 1) z →L[ℝ] ℝ :=
    (NormedSpace.fromTangentSpace (z : ℝ)).toContinuousLinearMap.comp
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc a b → ℝ) z)
  have hs : Surjective L := by
    intro y
    refine ⟨y • (1 : TangentSpace (𝓡∂ 1) z), ?_⟩
    rw [map_smul]
    have hone : L 1 = 1 := by
      dsimp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [mfderiv_subtypeVal_Icc_one]
      rfl
    rw [hone]
    exact mul_one y
  have hd : Module.finrank ℝ (TangentSpace (𝓡∂ 1) z) = Module.finrank ℝ ℝ := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ ℝ
    simp
  have hi : Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv


theorem tangentCoordinateIcc_apply (z : Icc a b) (v : TangentSpace (𝓡∂ 1) z) :
    tangentCoordinateIcc z v = (NormedSpace.fromTangentSpace (z : ℝ))
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc a b → ℝ) z v) := rfl


theorem tangentCoordinateIcc_one (z : Icc a b) : tangentCoordinateIcc z 1 = 1 := by
  rw [tangentCoordinateIcc_apply, mfderiv_subtypeVal_Icc_one]
  rfl

theorem tangentCoordinateIcc_symm_apply (z : Icc a b) (r : ℝ) :
    (tangentCoordinateIcc z).symm r = r • (1 : TangentSpace (𝓡∂ 1) z) := by
  apply (tangentCoordinateIcc z).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, tangentCoordinateIcc_one]
  simp


theorem contMDiff_tangentCoordinateIcc :
    ContMDiff (𝓡∂ 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun p : TangentBundle (𝓡∂ 1) (Icc a b) => tangentCoordinateIcc p.proj p.2) := by
  have hT := (contMDiff_subtypeVal_Icc (x := a) (y := b) (n := ∞)).contMDiff_tangentMap
    (m := ∞) (by simp)
  apply ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp hT).congr
  intro p
  rfl

private theorem tangentCoordinateIcc_symm_one_of_lt (t : Icc a b) (ht : t.val < b) :
    (tangentCoordinateIcc t).symm 1 =
      EuclideanSpace.single 0 (1 : ℝ) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
  have hfun : (extChartAt (𝓡∂ 1) t : Icc a b → EuclideanSpace ℝ (Fin 1)) =
      fun y : Icc a b => L (y.val + -a) := by
    funext y
    rw [extChartAt_coe, Icc_chartedSpaceChartAt_of_le_top ht]
    ext i
    change y.val - a = y.val + -a
    ring
  have hder := congrArg (fun A : TangentSpace (𝓡∂ 1) t →L[ℝ] EuclideanSpace ℝ (Fin 1) =>
      A (1 : TangentSpace (𝓡∂ 1) t))
    (mfderiv_extChartAt_self (I := 𝓡∂ 1) (x := t))
  have hs : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (fun y : Icc a b => y.val + -a) t :=
    ((contMDiff_subtypeVal_Icc (n := ∞)).add contMDiff_const).mdifferentiableAt (by simp)
  have heq : mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (extChartAt (𝓡∂ 1) t) t (1 : TangentSpace (𝓡∂ 1) t) = L 1 := by
    rw [hfun]
    erw [mfderiv_comp_apply t ((L.contMDiff (n := ∞)).mdifferentiableAt (by simp)) hs]
    erw [mfderiv_add ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp))
      mdifferentiableAt_const, mfderiv_const]
    erw [mfderiv_eq_fderiv, L.fderiv]
    change L (((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc a b → ℝ) t :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) + 0) (1 : TangentSpace (𝓡∂ 1) t)) = L 1
    rw [add_zero]
    exact congrArg L (mfderiv_subtypeVal_Icc_one t)
  have hunit : L 1 = (1 : TangentSpace (𝓡∂ 1) t) := heq.symm.trans hder
  rw [tangentCoordinateIcc_symm_apply, one_smul]
  change (1 : TangentSpace (𝓡∂ 1) t) = _
  rw [← hunit]
  change (L 1 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [L]

theorem tangentCoordinateIcc_symm_apply_of_lt (t : Icc a b) (ht : t.val < b) (r : ℝ) :
    (tangentCoordinateIcc t).symm r = EuclideanSpace.single 0 r := by
  have hr : (tangentCoordinateIcc t).symm r = r • (tangentCoordinateIcc t).symm 1 := by
    simpa only [smul_eq_mul, mul_one] using (map_smul (tangentCoordinateIcc t).symm r (1 : ℝ))
  rw [hr, tangentCoordinateIcc_symm_one_of_lt t ht]
  change r • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = EuclideanSpace.single (0 : Fin 1) r
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp

theorem mfderiv_subtypeVal_Icc_single_of_lt (t : Icc a b) (ht : t.val < b) (r : ℝ) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc a b → ℝ) t
      (EuclideanSpace.single 0 r) = r := by
  rw [← tangentCoordinateIcc_symm_apply_of_lt t ht r]
  change tangentCoordinateIcc t ((tangentCoordinateIcc t).symm r) = r
  exact ContinuousLinearEquiv.apply_symm_apply _ _

end DifferentialGeometry.Manifold.Interval
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Interval/Tangent.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Interval/TangentLift.lean ======
section


set_option autoImplicit false
open Set Function Bundle Manifold
open scoped ContDiff Topology
noncomputable section
namespace DifferentialGeometry.Manifold.Interval

theorem contMDiff_tangentCoordinateIcc_symm
    {a b : ℝ} [Fact (a < b)] :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 1).tangent ∞
      (fun q : Icc a b × ℝ =>
        (⟨q.1, (tangentCoordinateIcc q.1).symm q.2⟩ : TangentBundle (𝓡∂ 1) (Icc a b))) := by
  have hinput : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
      (fun q : Icc a b × ℝ => (⟨q.1.val, q.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    intro q
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨(contMDiff_subtypeVal_Icc.comp contMDiff_fst) q, ?_⟩
    convert (contMDiff_snd (I := 𝓡∂ 1) (J := 𝓘(ℝ, ℝ)) (M := Icc a b) (N := ℝ) q) using 1
    simp only [mfld_simps]
  have hproj := (contMDiffOn_projIcc (x := a) (y := b) (n := ∞)).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) (uniqueDiffOn_Icc (Fact.out : a < b)).uniqueMDiffOn
  have hh := hproj.comp_contMDiff hinput (fun q => q.1.property)
  apply hh.congr
  intro q
  rw [tangentCoordinateIcc_symm_apply]
  simp only [Function.comp_apply, tangentMapWithin]
  apply TotalSpace.ext
  · exact (projIcc_of_mem (Fact.out : a < b).le q.1.property).symm
  · change HEq (q.2 • (1 : TangentSpace (𝓡∂ 1) q.1))
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc a b (Fact.out : a < b).le) (Icc a b) q.1.val q.2)
    have hlin : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1)
        (projIcc a b (Fact.out : a < b).le) (Icc a b) q.1.val q.2 =
        q.2 • (1 : TangentSpace (𝓡∂ 1) (projIcc a b (Fact.out : a < b).le q.1.val)) := by
      have hr : (q.2 : TangentSpace 𝓘(ℝ, ℝ) q.1.val) =
          q.2 • (1 : TangentSpace 𝓘(ℝ, ℝ) q.1.val) := by
        change q.2 = q.2 * 1
        exact (mul_one _).symm
      conv_lhs => rw [hr]
      rw [map_smul, mfderivWithin_projIcc_one q.1.property]
    rw [hlin, projIcc_of_mem (Fact.out : a < b).le q.1.property]

def tangentBundleIccDiffeomorph {a b : ℝ} [Fact (a < b)] :
    Diffeomorph (𝓡∂ 1).tangent ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (TangentBundle (𝓡∂ 1) (Icc a b)) (Icc a b × ℝ) ∞ where
  toFun p := (p.proj, tangentCoordinateIcc p.proj p.2)
  invFun q := ⟨q.1, (tangentCoordinateIcc q.1).symm q.2⟩
  left_inv p := by
    change (⟨p.proj, (tangentCoordinateIcc p.proj).symm (tangentCoordinateIcc p.proj p.2)⟩ :
      TangentBundle (𝓡∂ 1) (Icc a b)) = p
    rw [ContinuousLinearEquiv.symm_apply_apply]
  right_inv q := Prod.ext rfl ((tangentCoordinateIcc q.1).apply_symm_apply q.2)
  contMDiff_toFun := (contMDiff_proj (TangentSpace (𝓡∂ 1))).prodMk contMDiff_tangentCoordinateIcc
  contMDiff_invFun := contMDiff_tangentCoordinateIcc_symm


theorem tangentBundleIccDiffeomorph_apply {a b : ℝ} [Fact (a < b)]
    (p : TangentBundle (𝓡∂ 1) (Icc a b)) :
    tangentBundleIccDiffeomorph p = (p.proj, tangentCoordinateIcc p.proj p.2) := rfl


theorem tangentBundleIccDiffeomorph_symm_apply {a b : ℝ} [Fact (a < b)]
    (q : Icc a b × ℝ) :
    tangentBundleIccDiffeomorph.symm q =
      (⟨q.1, q.2 • (1 : TangentSpace (𝓡∂ 1) q.1)⟩ : TangentBundle (𝓡∂ 1) (Icc a b)) := by
  change (⟨q.1, (tangentCoordinateIcc q.1).symm q.2⟩ : TangentBundle (𝓡∂ 1) (Icc a b)) = _
  rw [tangentCoordinateIcc_symm_apply]

end DifferentialGeometry.Manifold.Interval
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Interval/TangentLift.lean ======
