import Mathlib
import ChallengeDeps
import Submission.Seed.SphereBridge
import Submission.Obl.SphereFlow__connection_regularity
import Submission.Obl.SphereFlow__normalize_curvature

/-!
# The conformal connection

For a function `u` on a Riemannian manifold `(M, g₀)` (the metric is the `RiemannianBundle`
instance), this file defines

* `grad I u`: the `g₀`-gradient of `u`, by the Riesz representation of `d u` in each fibre;
* `confForm I u`: the difference tensor `(w, v) ↦ du(v) w + du(w) v - g₀(w, v) grad u`;
* `confCov I cov u = cov + confForm I u`, the Levi-Civita connection of `e^{2u} g₀` when `cov`
  is the one of `g₀`;
* `confMetric I u`: the metric `e^{2u} g₀`.

It proves that `confCov` is torsion-free when `cov` is, that it is compatible with `confMetric`
when `cov` is compatible with `g₀`, the smoothness of `grad u` and of the correction fields, and
Parseval's identity for an orthonormal pair in dimension 2.
-/

open Bundle VectorField
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
namespace Submission.Obl.SphereFlow__conformal_surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma mvfderiv_exp {f : M → ℝ} {x : M} (hf : MDiffAt f x) (v : TangentSpace I x) :
    mvfderiv I (fun y => Real.exp (f y)) x v = Real.exp (f x) * mvfderiv I f x v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.exp (f x) :=
    Real.differentiable_exp.differentiableAt.mdifferentiableAt
  have h := mvfderiv_comp_apply x h1 hf v
  have h2 : (fun y => Real.exp (f y)) = Real.exp ∘ f := rfl
  rw [h2, h, mvfderiv_eq_fderiv, (Real.hasDerivAt_exp (f x)).hasFDerivAt.fderiv]
  simp [mvfderiv]
  ring

lemma mvfderiv_const_mul {f : M → ℝ} {x : M} (c : ℝ) (hf : MDiffAt f x) (v : TangentSpace I x) :
    mvfderiv I (fun y => c * f y) x v = c * mvfderiv I f x v := by
  rw [mvfderiv_fun_mul mdifferentiableAt_const hf, mvfderiv_const]
  simp

variable [RiemannianBundle (TangentSpace I : M → Type _)]

variable (I) in
noncomputable def grad (u : M → ℝ) (x : M) : TangentSpace I x :=
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (mvfderiv I u x)

lemma inner_grad (u : M → ℝ) (x : M) (v : TangentSpace I x) :
    inner ℝ (grad I u x) v = mvfderiv I u x v := by
  simp [grad, InnerProductSpace.toDual_symm_apply]

lemma inner_eq_metric (x : M) (v w : TangentSpace I x) :
    inner ℝ v w = (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)).inner x v w :=
  rfl

variable (I) in
/-- The difference tensor of the conformal connection. -/
noncomputable def confForm (u : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  ContinuousLinearMap.smulRightL ℝ (TangentSpace I x) (TangentSpace I x) (mvfderiv I u x)
    + (mvfderiv I u x).smulRight (ContinuousLinearMap.id ℝ (TangentSpace I x))
    - ((ContinuousLinearMap.smulRightL ℝ (TangentSpace I x) (TangentSpace I x)).flip
        (grad I u x)).comp
        ((RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)).inner x)

set_option synthInstance.maxHeartbeats 400000 in
lemma confForm_apply (u : M → ℝ) (x : M) (w v : TangentSpace I x) :
    confForm I u x w v = mvfderiv I u x v • w + mvfderiv I u x w • v
      - inner ℝ w v • grad I u x := by
  simp [confForm, inner_eq_metric]

lemma inner_confForm_left (u : M → ℝ) (x : M) (w v z : TangentSpace I x) :
    inner ℝ (confForm I u x w v) z = mvfderiv I u x v * inner ℝ w z
      + mvfderiv I u x w * inner ℝ v z - inner ℝ w v * mvfderiv I u x z := by
  rw [confForm_apply, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, inner_grad]

lemma inner_confForm_right (u : M → ℝ) (x : M) (w v z : TangentSpace I x) :
    inner ℝ z (confForm I u x w v) = mvfderiv I u x v * inner ℝ z w
      + mvfderiv I u x w * inner ℝ z v - inner ℝ w v * mvfderiv I u x z := by
  rw [real_inner_comm, inner_confForm_left, real_inner_comm w z, real_inner_comm v z]

variable (I) in
noncomputable def confCov (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (u : M → ℝ) : CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cov.addOneForm (confForm I u)

lemma confCov_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (u : M → ℝ) (σ : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    confCov I cov u σ x v = cov σ x v + confForm I u x (σ x) v := rfl

lemma confCov_torsion (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (u : M → ℝ) (htor : cov.torsion = 0) : (confCov I cov u).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff] at htor ⊢
  intro X Y x hX hY
  rw [confCov_apply, confCov_apply, confForm_apply, confForm_apply, ← htor hX hY,
    real_inner_comm]
  abel

variable (I) in
noncomputable def confMetric (u : M → ℝ) : RiemannianMetric (TangentSpace I : M → Type _) :=
  Submission.Obl.SphereFlow__normalize_curvature.rescaleMetric
    (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _))
    (fun x => Real.exp (2 * u x)) (fun _ => Real.exp_pos _)

lemma confMetric_inner (u : M → ℝ) (x : M) (v w : TangentSpace I x) :
    (confMetric I u).inner x v w = Real.exp (2 * u x) * inner ℝ v w := rfl

lemma parseval_two (hdim : Module.finrank ℝ E = 2) {x : M} (e₁ e₂ v : TangentSpace I x)
    (h11 : inner ℝ e₁ e₁ = (1 : ℝ)) (h22 : inner ℝ e₂ e₂ = (1 : ℝ))
    (h12 : inner ℝ e₁ e₂ = (0 : ℝ)) :
    inner ℝ v v = (inner ℝ v e₁) ^ 2 + (inner ℝ v e₂) ^ 2 := by
  have hon : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using h11
    · simpa using h12
    · simpa [real_inner_comm e₂ e₁] using h12
    · simpa using h22
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace I x) := by
    simp only [Fintype.card_fin]
    exact hdim.symm
  let b := (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis (by simpa using hon)
  have hb := b.sum_inner_mul_inner v v
  simp only [Fin.sum_univ_two, b, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
  rw [← hb, real_inner_comm e₁ v, real_inner_comm e₂ v]
  ring

section smooth
variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

lemma contMDiff_grad {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff I I.tangent ∞ (T% (grad I u)) := by
  intro x
  apply Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_vectorField_of_inner
  intro Z hZ
  have := Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_mvfderiv_apply (hu x) hZ
  refine this.congr_of_eventuallyEq ?_
  filter_upwards with y
  exact inner_grad u y (Z y)

lemma contMDiff_dirDeriv {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    {V : Π x : M, TangentSpace I x} (hV : ContMDiff I I.tangent ∞ (T% V)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => mvfderiv I u y (V y)) := fun x =>
  Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_mvfderiv_apply (hu x) (hV x)

lemma contMDiff_inner {V W : Π x : M, TangentSpace I x} (hV : ContMDiff I I.tangent ∞ (T% V))
    (hW : ContMDiff I I.tangent ∞ (T% W)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => inner ℝ (V y) (W y)) :=
  ContMDiff.inner_bundle (E := TangentSpace I) hV hW

lemma contMDiff_confForm {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    {V W : Π x : M, TangentSpace I x} (hV : ContMDiff I I.tangent ∞ (T% V))
    (hW : ContMDiff I I.tangent ∞ (T% W)) :
    ContMDiff I I.tangent ∞ (T% (fun y => confForm I u y (W y) (V y))) := by
  have e : (fun y => confForm I u y (W y) (V y)) =
      (fun y => mvfderiv I u y (V y)) • W + (fun y => mvfderiv I u y (W y)) • V
        - (fun y => inner ℝ (W y) (V y)) • grad I u := by
    funext y
    simp [confForm_apply]
  have h := (((contMDiff_dirDeriv hu hV).smul_section hW).add_section
    ((contMDiff_dirDeriv hu hW).smul_section hV)).sub_section
    ((contMDiff_inner hW hV).smul_section (contMDiff_grad hu))
  rw [← e] at h
  exact h

lemma confCov_compat (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov) :
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk (confMetric I u)) (confCov I cov u) := by
  intro Y Z hY hZ x v
  change mvfderiv I (fun y => Real.exp (2 * u y) * inner ℝ (Y y) (Z y)) x v =
    Real.exp (2 * u x) * inner ℝ (confCov I cov u Y x v) (Z x) +
    Real.exp (2 * u x) * inner ℝ (Y x) (confCov I cov u Z x v)
  have hu' : MDiffAt u x := (hu x).mdifferentiableAt (by simp)
  have h2u : MDiffAt (fun y => 2 * u y) x := mdifferentiableAt_const.mul hu'
  have hexp : MDiffAt (fun y => Real.exp (2 * u y)) x :=
    Real.differentiable_exp.differentiableAt.mdifferentiableAt.comp x h2u
  have hYZ : MDiffAt (fun y => inner ℝ (Y y) (Z y)) x :=
    ((contMDiff_inner hY hZ) x).mdifferentiableAt (by simp)
  rw [mvfderiv_fun_mul hexp hYZ]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hmet Y Z hY hZ x v, mvfderiv_exp h2u, mvfderiv_const_mul 2 hu', confCov_apply, confCov_apply,
    inner_add_left, inner_add_right, inner_confForm_left, inner_confForm_right,
    real_inner_comm v (Z x)]
  ring

end smooth

end Submission.Obl.SphereFlow__conformal_surface_rounding
