-- Adapted from LOT o012/x0027, fe75cf2, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/LinkPrimitive.lean.
import Mathlib.Analysis.Calculus.Deriv.Pi
import Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink.AngularEdgePeriod

/-!
# Splitting the angular form on the round linked pair

In the coordinates (θ,s,φ) on the circle and the sphere away from its poles,
the difference between the actual angular pullback and the normalized product
form has an explicit two-form primitive. Its phase coefficient depends on the
circle point. Its latitude coefficient contains the squared radius of the
parallel.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink

open Set Real Matrix Function Filter
open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskAngular
open scoped ContDiff

noncomputable section

def coordinateDet (n : ℕ) : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  ⟨⟨Matrix.detRowAlternating.toMultilinearMap, by
    change Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ)
    fun_prop⟩, Matrix.detRowAlternating.map_eq_zero_of_eq'⟩

private abbrev basis3 := Pi.basisFun ℝ (Fin 3)

def normalPlane (i : Fin 3) := (coordinateDet 3).curryLeft (basis3 i)

private theorem normalPlane_basis (i j : Fin 3) :
    normalPlane i (j.removeNth basis3) = if i = j then (-1 : ℝ)^i.val else 0 := by
  change (Matrix.of (Matrix.vecCons (basis3 i) (j.removeNth basis3))).det = _
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.det_fin_three, Fin.removeNth, Fin.succAbove, Fin.tail, Pi.basisFun_apply, Pi.single_apply]

/-- In (θ,h,φ) coordinates the differential of P(h) dφ ∧ dθ has
coefficient P'(h) on the positive coordinate frame. -/
theorem latitudePlane_deriv {P : ℝ → ℝ} {x : LinkCoordinates} {d : ℝ}
    (hP : HasDerivAt P d (x 1)) :
    extDeriv (fun y : LinkCoordinates ↦ P (y 1) • normalPlane 1) x basis3 = d := by
  let a (y : LinkCoordinates) := P (y 1)
  have h := hP.comp_hasFDerivAt (f := fun y : LinkCoordinates ↦ y 1) x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt)
  have ha : HasFDerivAt a _ x := h
  have he (j : Fin 3) : (fun y : LinkCoordinates ↦ (a y • normalPlane 1) (j.removeNth basis3)) =
      if j = 1 then -a else 0 := by
    funext y
    simp only [ContinuousAlternatingMap.smul_apply,normalPlane_basis,smul_eq_mul]
    fin_cases j <;> simp
  rw [extDeriv_apply (ha.differentiableAt.smul_const (normalPlane 1))]
  change (∑ j : Fin 3, (-1 : ℤ)^j.val • fderiv ℝ (fun y : LinkCoordinates ↦ (a y • normalPlane 1) (j.removeNth basis3)) x (basis3 j)) = d
  simp only [he]
  simp [Fin.sum_univ_succ,fderiv_neg,ha.fderiv,basis3,Pi.basisFun_apply]

theorem phasePrimitive_smooth {z : ℝ × ℝ × ℝ} (hs : 0 ≤ z.1) (hc : -1 ≤ z.2.1) :
    ContDiffAt ℝ ∞ (fun u : ℝ × ℝ × ℝ ↦ phasePrimitive u.1 u.2.1 u.2.2) z := by
  have hr : 0 < 1+4*z.1 := by positivity
  have hd : 1 ≤ √(1+4*z.1) := by
    nlinarith [sqrt_nonneg (1+4*z.1), sq_sqrt hr.le]
  have h₁ : 0 < √(1+4*z.1)+1+(√(1+4*z.1)-1)*z.2.1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1 + z.2.1 by linarith)]
  have h₂ : 0 < 1+2*z.1*(1+z.2.1) := by
    have := mul_nonneg hs (show 0 ≤ 1+z.2.1 by linarith)
    linarith
  have hatan : ContDiff ℝ ∞ arctan := contDiff_arctan
  dsimp only [phasePrimitive, sectionMean]
  fun_prop (disch := first | positivity | exact h₁.ne' | exact h₂.ne')

theorem polePrimitive_smooth {s : ℝ} (hs : 0 ≤ s) : ContDiffAt ℝ ∞ polePrimitive s := by
  have hr : 0 < 1+4*s := by positivity
  unfold polePrimitive
  fun_prop (disch := positivity)

def phaseCoefficient (x : LinkCoordinates) :=
  phasePrimitive (x 1) (cos (x 0)) (sin (x 0))

def latitudeCoefficient (x : LinkCoordinates) :=
  x 1*(2-x 1)*polePrimitive (x 1)

/-- The two coordinate two-forms in the primitive are ds ∧ dφ and dφ ∧ dθ. -/
def chartLinkPrimitive (x : LinkCoordinates) :=
  (2*π^2)⁻¹ • (phaseCoefficient x • normalPlane 0 + latitudeCoefficient x • normalPlane 1)

private theorem partial_eq {f : LinkCoordinates → ℝ} {x : LinkCoordinates} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) {a : ℝ} (h : HasDerivAt (f ∘ update x i) a (x i)) :
    fderiv ℝ f x (basis3 i) = a := by
  have hfu : DifferentiableAt ℝ f (update x i (x i)) := by simpa using hf
  have hcomp := hfu.hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
  simpa [Pi.basisFun_apply] using hcomp.unique h

/-- On the link coordinates the exterior derivative is the difference
between the prescribed angular three-form and the unit product form. -/
theorem chartLinkPrimitive_deriv {x : LinkCoordinates} (hs : x 1 ∈ Ioo 0 2) :
    extDeriv chartLinkPrimitive x basis3 =
      pull parametrizedChord normalizedAngular x basis3 - (8*π^2)⁻¹ := by
  have ha : DifferentiableAt ℝ phaseCoefficient x :=
    ((phasePrimitive_smooth (z := (x 1,cos (x 0),sin (x 0))) hs.1.le (neg_one_le_cos _)).comp x
      (f := fun y : LinkCoordinates ↦ (y 1,cos (y 0),sin (y 0))) (by fun_prop)).differentiableAt (by simp)
  have hp : DifferentiableAt ℝ (fun y : LinkCoordinates ↦ polePrimitive (y 1)) x :=
    ((polePrimitive_smooth hs.1.le).differentiableAt (by simp)).comp (f := fun y : LinkCoordinates ↦ y 1) x
      (differentiableAt_apply 1 x)
  have hb : DifferentiableAt ℝ latitudeCoefficient x := by
    unfold latitudeCoefficient
    fun_prop
  have ha₀ : fderiv ℝ phaseCoefficient x (basis3 0) = edgeSection (x 1) (x 0) - sectionMean (x 1) := by
    apply partial_eq _ ha
    simpa [Function.comp_def, phaseCoefficient] using phasePrimitive_deriv hs.1.le (x 0)
  have hb₁ : fderiv ℝ latitudeCoefficient x (basis3 1) = sectionMean (x 1) - 1/4 := by
    apply partial_eq _ hb
    simpa [Function.comp_def, latitudeCoefficient] using polePrimitive_deriv hs.1.le
  let A (y : LinkCoordinates) := phaseCoefficient y • normalPlane 0 + latitudeCoefficient y • normalPlane 1
  have hA : DifferentiableAt ℝ A x := (ha.smul_const _).add (hb.smul_const _)
  have he (j : Fin 3) : (fun y ↦ A y (j.removeNth basis3)) =
      if j = 0 then phaseCoefficient else if j = 1 then -latitudeCoefficient else 0 := by
    funext y
    simp only [A, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, normalPlane_basis]
    fin_cases j <;> simp
  change ((extDeriv ((2*π^2)⁻¹ • A) x) basis3) = _
  rw [extDeriv_fun_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, extDeriv_apply hA, round_chord_density hs]
  simp only [basis3, Pi.basisFun_apply] at ha₀ hb₁
  simp only [he]
  simp [Fin.sum_univ_succ, fderiv_neg, ha₀, hb₁, zsmul_eq_mul]
  field_simp
  ring

end

end Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink
