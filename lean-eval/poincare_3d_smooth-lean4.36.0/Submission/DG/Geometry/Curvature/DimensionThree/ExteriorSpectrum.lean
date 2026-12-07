-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/CurvatureOperator/ExteriorConjugation.lean, DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorSpectrum.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.CurvatureOperator.ExteriorRepresentation
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorReaction
import Submission.DG.Geometry.Metric.BundlePullback

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/ExteriorConjugation.lean ======
section


set_option autoImplicit false

noncomputable section

namespace exteriorPower

open DifferentialGeometry.Geometry.Curvature
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem traceNormalizedCurvatureEndomorphism_pullback_eq_conjugate
    (e : E ≃ₗᵢ[ℝ] F)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
    (hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d])) :
    traceNormalizedCurvatureEndomorphism
      (T.compContinuousLinearMap (fun _ => e.toContinuousLinearEquiv.toContinuousLinearMap))
      (hT.compContinuousLinearMap e.toContinuousLinearEquiv.toContinuousLinearMap) =
      (mapLinearIsometryEquiv 2 e).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((traceNormalizedCurvatureEndomorphism T hT).comp
          (mapLinearIsometryEquiv 2 e).toContinuousLinearEquiv.toContinuousLinearMap) := by
  apply endomorphismTensor_injective 2
  ext v
  have hv : v = Fin.append ![v 0, v 1] ![v 2, v 3] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, endomorphismTensor_apply_append, endomorphismTensor_apply_append]
  rw [inner_traceNormalizedCurvatureEndomorphism_ιMulti]
  change _ = ⟪(mapLinearIsometryEquiv 2 e).symm
    (traceNormalizedCurvatureEndomorphism T hT
      (mapLinearIsometryEquiv 2 e (ιMulti ℝ 2 ![v 0, v 1]))), ιMulti ℝ 2 ![v 2, v 3]⟫
  rw [(mapLinearIsometryEquiv 2 e).symm.inner_map_eq_flip]
  simp only [LinearIsometryEquiv.symm_symm, mapLinearIsometryEquiv_apply, map_apply_ιMulti]
  rw [inner_traceNormalizedCurvatureEndomorphism_ιMulti]
  congr 1
  change T (fun i => e (![v 0, v 1, v 3, v 2] i)) = _
  congr 1
  ext i
  fin_cases i <;> rfl

theorem traceNormalizedCurvatureEndomorphism_conjugate_inner_wedge
    (e : E ≃ₗᵢ[ℝ] F)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
    (hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d])) (a b c d : E) :
    ⟪((mapLinearIsometryEquiv 2 e).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((traceNormalizedCurvatureEndomorphism T hT).comp
          (mapLinearIsometryEquiv 2 e).toContinuousLinearEquiv.toContinuousLinearMap))
        (ιMulti ℝ 2 ![a, b]), ιMulti ℝ 2 ![c, d]⟫ =
      2 * T ![e a, e b, e d, e c] := by
  rw [← traceNormalizedCurvatureEndomorphism_pullback_eq_conjugate e T hT,
    inner_traceNormalizedCurvatureEndomorphism_ιMulti]
  congr 1
  change T (fun i => e (![a, b, d, c] i)) = _
  congr 1
  ext i
  fin_cases i <;> rfl

theorem traceNormalizedCurvatureEndomorphism_conjugate_isSelfAdjoint
    (e : E ≃ₗᵢ[ℝ] F)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
    (hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d])) :
    IsSelfAdjoint ((mapLinearIsometryEquiv 2 e).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((traceNormalizedCurvatureEndomorphism T hT).comp
        (mapLinearIsometryEquiv 2 e).toContinuousLinearEquiv.toContinuousLinearMap)) := by
  rw [← traceNormalizedCurvatureEndomorphism_pullback_eq_conjugate e T hT]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (traceNormalizedCurvatureEndomorphism_isSymmetric _ _)

theorem traceNormalizedCurvatureEndomorphism_pullback_conjugate
    {P Q Z : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Z) ℝ)
    (hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]))
    (ι : Q ≃L[ℝ] Z) (κ : P ≃L[ℝ] Z) (φ : P ≃ₗᵢ[ℝ] Q)
    (heq : κ = φ.toContinuousLinearEquiv.trans ι) :
    exteriorPower.traceNormalizedCurvatureEndomorphism
        (T.compContinuousLinearMap (fun _ => κ.toContinuousLinearMap))
        (hT.compContinuousLinearMap κ.toContinuousLinearMap) =
      (exteriorPower.mapLinearIsometryEquiv 2 φ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((exteriorPower.traceNormalizedCurvatureEndomorphism
          (T.compContinuousLinearMap (fun _ => ι.toContinuousLinearMap))
          (hT.compContinuousLinearMap ι.toContinuousLinearMap)).comp
          (exteriorPower.mapLinearIsometryEquiv 2 φ).toContinuousLinearEquiv.toContinuousLinearMap) := by
  have hcomp : T.compContinuousLinearMap (fun _ => κ.toContinuousLinearMap) =
      (T.compContinuousLinearMap (fun _ => ι.toContinuousLinearMap)).compContinuousLinearMap
        (fun _ => φ.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext v
    change T (fun i => κ (v i)) = T (fun i => ι (φ (v i)))
    simp only [heq, ContinuousLinearEquiv.trans_apply]
    rfl
  refine Eq.trans ?_ (exteriorPower.traceNormalizedCurvatureEndomorphism_pullback_eq_conjugate
    φ (T.compContinuousLinearMap (fun _ => ι.toContinuousLinearMap))
    (hT.compContinuousLinearMap ι.toContinuousLinearMap))
  congr 1

end exteriorPower
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/ExteriorConjugation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorSpectrum.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Geometry.Curvature.DimensionThree
open Bundle
open scoped Manifold ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]

theorem traceNormalizedCurvatureEndomorphism_metric_pullback_eigenvalues_last
    (g : SmoothRiemannianMetric I M) (h : RiemannianMetric V)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι : ∀ x v w, g.inner x (ι x v) (ι x w) = h.inner x v w) (x : M)
    (hdim : Module.finrank ℝ (V x) = 3)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ := (A : Tensor04At (I := I) (M := M) x)
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      have heq : tensor04StandardAt (A : Tensor04At (I := I) (M := M) x) =
          fun a b c d => T ![a, b, c, d] := by
        funext a b c d
        unfold tensor04StandardAt
        congr 1
        ext k
        fin_cases k <;> rfl
      rw [← heq]
      exact mem_algebraicCurvatureTensorSubmodule.mp A.property
    letI : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
    letI : RiemannianBundle V := ⟨h⟩
    letI sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
    letI : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
    let Rbar := exteriorPower.traceNormalizedCurvatureEndomorphism
      (T.compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
      (hT.compContinuousLinearMap (ι x).toContinuousLinearMap)
    let hRbar : Rbar.toLinearMap.IsSymmetric := exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric
      (T.compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
      (hT.compContinuousLinearMap (ι x).toContinuousLinearMap)
    let hdbar : Module.finrank ℝ (⋀[ℝ]^2 (V x)) = 3 := by
      rw [exteriorPower.finrank_eq, hdim]
      norm_num
    hRbar.eigenvalues hdbar 2 =
      2 * leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
  intro T hT Rbar hRbar hdbar
  let _ : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
  let _ : RiemannianBundle V := ⟨h⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let _ : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (targetNorm y).toSeminormedAddCommGroup
  let _ : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := fun y => Bundle.instInnerProductSpaceReal y
  let e := g.toRiemannianMetric.toLinearIsometryEquiv h id ι hι x
  let F₂ := exteriorPower.mapLinearIsometryEquiv 2 e
  let Rg := exteriorPower.traceNormalizedCurvatureEndomorphism T hT
  have heq : Rbar = F₂.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Rg.comp F₂.toContinuousLinearEquiv.toContinuousLinearMap) :=
    exteriorPower.traceNormalizedCurvatureEndomorphism_pullback_eq_conjugate e T hT
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [← (ι x).toLinearEquiv.finrank_eq]
    exact hdim
  let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdimT)
  let B := curvatureBivectorBasis b
  have horth : OrthonormalBasisAt g x b.toBasis := by
    intro i j
    exact b.inner_eq_ite i j
  have hRg := exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric T hT
  have hdg : Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)) = 3 := by
    rw [exteriorPower.finrank_eq, hdimT]
    norm_num
  have heigen : hRbar.eigenvalues hdbar = hRg.eigenvalues hdg := by
    apply (hRbar.eigenvalues_eq_eigenvalues_iff hdbar hRg hdg).mpr
    change Rbar.toLinearMap.charpoly = Rg.toLinearMap.charpoly
    rw [heq]
    change (F₂.symm.toLinearEquiv.conj Rg.toLinearMap).charpoly = _
    exact LinearEquiv.charpoly_conj _ _
  rw [heigen]
  let Rmat := traceNormalizedCurvatureOperatorMatrixAt (I := I) x b.toBasis A
  have hA : Rmat.IsHermitian := traceNormalizedCurvatureOperatorMatrixAt_isHermitian
    (I := I) x b.toBasis A
  have heigenA : hRg.eigenvalues hdg = hA.eigenvalues₀ := by
    apply (hRg.eigenvalues_eq_eigenvalues_iff hdg
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace).mpr
    rw [← Rg.toLinearMap.charpoly_toMatrix B.toBasis, traceNormalizedCurvatureEndomorphism_toMatrix]
    have hmat : (fun i j => 2 * T ![b (bivectorIndex3 i).1, b (bivectorIndex3 i).2,
        b (bivectorIndex3 j).2, b (bivectorIndex3 j).1]) = Rmat := by
      ext i j
      change 2 * T _ = 2 * T _
      congr 2
      ext k
      fin_cases k <;> rfl
    rw [hmat]
    exact (Matrix.charpoly_toLin Rmat (PiLp.basisFun 2 ℝ (Fin 3))).symm
  rw [heigenA]
  exact traceNormalizedCurvatureOperatorMatrixAt_least_eigenvalue g x b.toBasis horth _
end DifferentialGeometry.Geometry.Curvature.DimensionThree
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorSpectrum.lean ======
