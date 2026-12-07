import Submission.Obl.SphereFlow__conformal_surface_rounding.Conformal

/-!
# Curvature of the conformal connection

`inner_curv_confCov`: if `cov` is a smooth, torsion-free, `g₀`-compatible connection and `X`, `Y`
are smooth fields that are `g₀`-orthonormal at `x`, then

`g₀(R'(X,Y)Y, X) = g₀(R(X,Y)Y, X) - Hess u(X,X) - Hess u(Y,Y) + (Xu)² + (Yu)² - |du|²`

at `x`, where `R'` is the curvature of `confCov I cov u = cov + confForm I u`. The proof pairs
with `X` and uses the compatibility of `cov` to move the outer derivative onto scalar functions,
so that no derivative of `grad u` is needed.
-/

open Bundle VectorField
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
namespace Submission.Obl.SphereFlow__conformal_surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

lemma contMDiff_cov_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    ContMDiff I I.tangent ∞ (T% (fun y => cov Y y (X y))) := by
  have h := hc.contMDiff.contMDiff (σ := Y) (by simpa using hY.contMDiffOn)
  exact (contMDiffOn_univ.mp h).clm_bundle_apply hX

lemma cov_add_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {σ σ' : Π x : M, TangentSpace I x} {x : M} (hσ : MDiffAt (T% σ) x)
    (hσ' : MDiffAt (T% σ') x) :
    cov (fun y => σ y + σ' y) x = cov σ x + cov σ' x :=
  cov.isCovariantDerivativeOn.add hσ hσ' (hx := Set.mem_univ x)

lemma mvfderiv_confForm (u : M → ℝ) (x : M) (w v : TangentSpace I x) :
    mvfderiv I u x (confForm I u x w v) =
      2 * (mvfderiv I u x v * mvfderiv I u x w) - inner ℝ w v * mvfderiv I u x (grad I u x) := by
  rw [← inner_grad u x, inner_confForm_right, inner_grad, inner_grad]
  ring

/-- Expansion of the curvature of the conformal connection. -/
lemma curv_confCov (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) (x : M) :
    LeanEval.Geometry.SphereTheorem.curv (confCov I cov u) X Y Y x =
      LeanEval.Geometry.SphereTheorem.curv cov X Y Y x
      + cov (fun y => confForm I u y (Y y) (Y y)) x (X x)
      - cov (fun y => confForm I u y (Y y) (X y)) x (Y x)
      + confForm I u x (cov Y x (Y x) + confForm I u x (Y x) (Y x)) (X x)
      - confForm I u x (cov Y x (X x) + confForm I u x (Y x) (X x)) (Y x)
      - confForm I u x (Y x) (mlieBracket I X Y x) := by
  have hNYY := ((contMDiff_cov_apply cov hY hY) x).mdifferentiableAt (by simp)
  have hNXY := ((contMDiff_cov_apply cov hX hY) x).mdifferentiableAt (by simp)
  have hSYY := ((contMDiff_confForm hu hY hY) x).mdifferentiableAt (by simp)
  have hSXY := ((contMDiff_confForm hu hX hY) x).mdifferentiableAt (by simp)
  simp only [LeanEval.Geometry.SphereTheorem.curv, confCov_apply]
  rw [cov_add_apply cov hNYY hSYY, cov_add_apply cov hNXY hSXY]
  simp only [add_apply]
  abel


lemma mvfderiv_mul_apply {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => f y * g y) x v = f x * mvfderiv I g x v + g x * mvfderiv I f x v := by
  rw [mvfderiv_fun_mul hf hg]
  simp

lemma mvfderiv_two_mul_sub {a b p q : M → ℝ} {x : M} (ha : MDiffAt a x) (hb : MDiffAt b x)
    (hp : MDiffAt p x) (hq : MDiffAt q x) (v : TangentSpace I x) :
    mvfderiv I (fun y => 2 * (b y * p y) - q y * a y) x v =
      2 * (b x * mvfderiv I p x v + p x * mvfderiv I b x v)
        - (q x * mvfderiv I a x v + a x * mvfderiv I q x v) := by
  have hbp : MDiffAt (fun y => b y * p y) x := hb.mul hp
  have h1 : MDiffAt (fun y => 2 * (b y * p y)) x := mdifferentiableAt_const.mul hbp
  have h2 : MDiffAt (fun y => q y * a y) x := hq.mul ha
  rw [mvfderiv_fun_sub h1 h2, sub_apply, mvfderiv_const_mul 2 hbp,
    mvfderiv_mul_apply hb hp, mvfderiv_mul_apply hq ha]

theorem inner_curv_confCov (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) (x : M)
    (hXX : inner ℝ (X x) (X x) = (1 : ℝ)) (hYY : inner ℝ (Y x) (Y x) = (1 : ℝ))
    (hXY : inner ℝ (X x) (Y x) = (0 : ℝ)) :
    inner ℝ (LeanEval.Geometry.SphereTheorem.curv (confCov I cov u) X Y Y x) (X x) =
      inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)
      - (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) - mvfderiv I u x (cov X x (X x)))
      - (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) - mvfderiv I u x (cov Y x (Y x)))
      + (mvfderiv I u x (X x)) ^ 2 + (mvfderiv I u x (Y x)) ^ 2
      - mvfderiv I u x (grad I u x) := by
  have hSYY := contMDiff_confForm hu hY hY
  have hSXY := contMDiff_confForm hu hX hY
  have ha : MDiffAt (fun y => mvfderiv I u y (X y)) x :=
    ((contMDiff_dirDeriv hu hX) x).mdifferentiableAt (by simp)
  have hb : MDiffAt (fun y => mvfderiv I u y (Y y)) x :=
    ((contMDiff_dirDeriv hu hY) x).mdifferentiableAt (by simp)
  have hpXX : MDiffAt (fun y => inner ℝ (X y) (X y)) x :=
    ((contMDiff_inner hX hX) x).mdifferentiableAt (by simp)
  have hpYX : MDiffAt (fun y => inner ℝ (Y y) (X y)) x :=
    ((contMDiff_inner hY hX) x).mdifferentiableAt (by simp)
  have hpYY : MDiffAt (fun y => inner ℝ (Y y) (Y y)) x :=
    ((contMDiff_inner hY hY) x).mdifferentiableAt (by simp)
  have hL : mlieBracket I X Y x = cov Y x (X x) - cov X x (Y x) :=
    ((cov.torsion_eq_zero_iff.mp htor) ((hX x).mdifferentiableAt (by simp))
      ((hY x).mdifferentiableAt (by simp))).symm
  have hC1 := hmet _ _ hSYY hX x (X x)
  have hC2 := hmet _ _ hSXY hX x (Y x)
  have hD1 := hmet Y X hY hX x (X x)
  have hD2 := hmet Y Y hY hY x (X x)
  have hD3 := hmet X X hX hX x (Y x)
  have hF1 : (fun y => inner ℝ (confForm I u y (Y y) (Y y)) (X y)) =
      fun y => 2 * (mvfderiv I u y (Y y) * inner ℝ (Y y) (X y))
        - inner ℝ (Y y) (Y y) * mvfderiv I u y (X y) := by
    funext y
    rw [inner_confForm_left]
    ring
  have hF2 : (fun y => inner ℝ (confForm I u y (Y y) (X y)) (X y)) =
      fun y => mvfderiv I u y (Y y) * inner ℝ (X y) (X y) := by
    funext y
    rw [inner_confForm_left]
    ring
  rw [hF1, mvfderiv_two_mul_sub ha hb hpYX hpYY, inner_confForm_left] at hC1
  rw [hF2, mvfderiv_mul_apply hb hpXX, inner_confForm_left] at hC2
  have hYX : inner ℝ (Y x) (X x) = (0 : ℝ) := by rw [real_inner_comm]; exact hXY
  rw [curv_confCov cov hu hX hY x]
  simp only [inner_add_left, inner_sub_left, inner_confForm_left, map_add, map_sub, add_apply,
    mvfderiv_confForm, hL]
  have hCYY := eq_sub_of_add_eq hC1.symm
  have hCXY := eq_sub_of_add_eq hC2.symm
  rw [hCYY, hCXY, hD1, hD2, hD3]
  simp only [hXX, hYY, hYX, hXY, real_inner_comm (cov Y x (X x)) (Y x),
    real_inner_comm (cov X x (Y x)) (X x), real_inner_comm (cov X x (Y x)) (Y x),
    real_inner_comm (cov X x (X x)) (Y x)]
  ring

end Submission.Obl.SphereFlow__conformal_surface_rounding
