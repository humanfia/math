import Submission.Obl.Weinstein__hessianSpectralWindows.ChartTests
import Submission.Obl.Weinstein__hessianSpectralWindows.BoxGrid
import Submission.Lib.RealEllipticRegularity

/-! # Principal symbol in physical fiber and chart coordinates -/

noncomputable section
namespace Submission.Obl.Weinstein__hessianSpectralWindows

open Set Module Function MeasureTheory
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Lib.FramedHessianL2 Submission.Lib.FourierEllipticRegularity Submission.Lib.RealEllipticRegularity
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_in_double chart_invertible)
open scoped Manifold ContDiff RealInnerProductSpace

abbrev PhysIndex := Fin (finrank ℝ Fiber)
def physBasis : Basis PhysIndex ℝ Fiber := finBasis ℝ Fiber

def physCoord : Fiber ≃L[ℝ] (PhysIndex → ℝ) := physBasis.equivFun.toContinuousLinearEquiv
def boxBasis : CoordinateSpace 3 ≃L[ℝ] BoxSpace :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).trans BoxGrid.coords.symm

def testMatrix (ρ : ℝ) (col : PhysIndex → Fiber) (i l : PhysIndex) : ℝ :=
  ρ * ⟪physBasis l, col i⟫

theorem testMatrix_apply (ρ : ℝ) (col : PhysIndex → Fiber) (z : PhysIndex → ℝ) (i : PhysIndex) :
    realVec (testMatrix ρ col) z i = ρ * ⟪physCoord.symm z, col i⟫ := by
  change ∑ l, (ρ * ⟪physBasis l, col i⟫) * z l = ρ * ⟪physBasis.equivFun.symm z, col i⟫
  rw [physBasis.equivFun_symm_apply, sum_inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [real_inner_smul_left]
  ring

def symbolMap (ξ : Fin 3 → ℝ) : Variation →L[ℝ] Variation := ∑ j, ξ j • hessianSymbolRow j

theorem symbolMap_apply (ξ : Fin 3 → ℝ) (b : Variation) : symbolMap ξ b = hessianSymbol ξ b := by
  rcases b with ⟨b,s,z⟩
  apply Prod.ext
  · funext j
    fin_cases j <;> simp [symbolMap, hessianSymbolRow_apply, hessianSymbol, Fin.sum_univ_three,
      Pi.single_apply, Prod.smul_mk, smul_eq_mul] <;> ring
  · apply Prod.ext
    · apply Prod.ext <;> apply Complex.ext <;>
        norm_num [symbolMap, hessianSymbolRow_apply, hessianSymbol, Fin.sum_univ_three, Pi.single_apply,
          cliff, smul_eq_mul, Prod.smul_mk, Complex.add_re, Complex.add_im] <;> ring
    · simp [symbolMap, hessianSymbolRow_apply, hessianSymbol, Fin.sum_univ_three,
        Pi.single_apply, Prod.smul_mk, smul_eq_mul]

def physicalSymbol (ξ : Fin 3 → ℝ) : Fiber →L[ℝ] Fiber :=
  fiberEquiv.toContinuousLinearMap.comp ((symbolMap ξ).comp fiberEquiv.symm.toContinuousLinearMap)

theorem physicalSymbol_surjective {ξ : Fin 3 → ℝ} (hξ : ξ ≠ 0) : Surjective (physicalSymbol ξ) := by
  apply (LinearMap.injective_iff_surjective (f := (physicalSymbol ξ).toLinearMap)).mp
  intro b c h
  apply fiberEquiv.symm.injective
  apply hessianSymbol_injective hξ
  simpa only [← symbolMap_apply] using! fiberEquiv.injective h

theorem physicalSymbol_sum (α : Fin 3 → ℝ) (η : Fin 3 → Fin 3 → ℝ) (b : Fiber) :
    (∑ j, α j • physicalSymbol (η j) b) = physicalSymbol (fun l ↦ ∑ j, α j * η j l) b := by
  simp only [physicalSymbol, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, symbolMap,
    sum_apply, smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem model_expansion (v : BoxSpace) : ∑ j, boxBasis.symm v j • boxBasis (EuclideanSpace.single j 1) = v := by
  have h := congrArg boxBasis ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (boxBasis.symm v))
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearEquiv.apply_symm_apply] using h

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def coeffAxes (f : Frame I M) (e : BoxSpace → M) (j : Fin 3) (y : BoxSpace) (m : Fin 3) : ℝ :=
  boxBasis.symm (ChartAxes.reference f e m y) j

theorem coeffAxes_smooth (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e)
    (j : Fin 3) : ContDiffOn ℝ ∞ (coeffAxes f e j) box := by
  intro p hp
  apply (contDiffAt_pi.mpr ?_).contDiffWithinAt
  intro m
  exact ((EuclideanSpace.proj j).contDiff.comp boxBasis.symm.contDiff).contDiffAt.comp p
    (ChartAxes.reference_smoothAt f he (box_in_double hp) m)

theorem coeffAxes_covector_ne [FiniteDimensional ℝ E] (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e)
    {p : BoxSpace} (hp : p ∈ box) {ξ : CoordinateSpace 3} (hξ : ξ ≠ 0) :
    (fun m ↦ ∑ j, ξ j * coeffAxes f e j p m) ≠ 0 := by
  intro hz
  let L : BoxSpace →L[ℝ] ℝ := (innerSL ℝ ξ).comp boxBasis.symm.toContinuousLinearMap
  have heq (m : Fin 3) : L (ChartAxes.reference f e m p) = 0 := by
    simpa [L, PiLp.inner_apply, RCLike.inner_apply, coeffAxes, mul_comm] using congrFun hz m
  have hzero (y : BoxSpace) : y = ∑ m, f.covec m (e p) (mfderiv 𝓘(ℝ,BoxSpace) I e p y) •
      ChartAxes.reference f e m p := by
    apply (chart_invertible he hp).injective
    let D : BoxSpace →L[ℝ] TangentSpace I (e p) := mfderiv 𝓘(ℝ,BoxSpace) I e p
    change D y = D (∑ m, f.covec m (e p) (D y) • ChartAxes.reference f e m p)
    have hD (m) : D (ChartAxes.reference f e m p) = f.vec m (e p) :=
      ChartAxes.reference_push f he (box_in_double hp) m
    simp only [map_sum, map_smul, hD, f.expand]
  have h := congrArg L (hzero (boxBasis ξ))
  simp only [map_sum, map_smul, heq, smul_zero, Finset.sum_const_zero] at h
  apply hξ
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, innerSL_apply_apply] using h

theorem principal_matrix_injective [FiniteDimensional ℝ E] (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ box) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : CoordinateSpace 3) (z : PhysIndex → ℝ) (hξ : ξ ≠ 0)
    (hz : ∀ i, ∑ j, ξ j * realVec (testMatrix ρ
      (fun i ↦ physicalSymbol (coeffAxes f e j p) (physBasis i))) z i = 0) : z = 0 := by
  let η := fun m ↦ ∑ j, ξ j * coeffAxes f e j p m
  have hη : η ≠ 0 := coeffAxes_covector_ne f he hp hξ
  let S := physicalSymbol η
  let y := physCoord.symm z
  have horth (i : PhysIndex) : ⟪y, S (physBasis i)⟫ = 0 := by
    have h := hz i
    simp only [testMatrix_apply] at h
    have e₁ : (∑ j, ξ j * (ρ * ⟪y, physicalSymbol (coeffAxes f e j p) (physBasis i)⟫)) =
        ρ * ⟪y, S (physBasis i)⟫ := by
      change _ = ρ * ⟪y, physicalSymbol (fun m ↦ ∑ j, ξ j * coeffAxes f e j p m) (physBasis i)⟫
      rw [← physicalSymbol_sum, inner_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_smul_right]
      ring
    exact (mul_eq_zero.mp (e₁.symm.trans h)).resolve_left hρ.ne'
  obtain ⟨t,ht⟩ := physicalSymbol_surjective hη y
  have h : ⟪y, S t⟫ = 0 := by
    rw [← physBasis.sum_equivFun t, map_sum, inner_sum]
    simp only [map_smul, real_inner_smul_right, horth, mul_zero, Finset.sum_const_zero]
  change S t = y at ht
  rw [ht] at h
  exact physCoord.symm.injective (by simpa only [map_zero] using! (inner_self_eq_zero.mp h))

end Submission.Obl.Weinstein__hessianSpectralWindows
