import Submission.Obl.SphereFlow__surface_rounding.Reduction
import Submission.Obl.SphereFlow__normalize_curvature
import Submission.Obl.SphereFlow__connection_regularity
import Submission.Obl.SphereFlow__metric_regularity

open Bundle
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__surface_rounding

open Submission.Obl.SphereFlow__normalize_curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The connection change associated to a one-form and its metric dual.
When the one-form is `du`, this is the Levi-Civita connection of `exp (2*u) g`. -/
noncomputable def conformalConnection
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (A : (x : M) → TangentSpace I x) :
    CovariantDerivative I E (TangentSpace I : M → Type _) where
  toFun Y x := cov Y x + α x (Y x) • ContinuousLinearMap.id ℝ (TangentSpace I x) +
    (α x).smulRight (Y x) - (g.inner x (Y x)).smulRight (A x)
  isCovariantDerivativeOnUniv := {
    add := by
      intro Y Z x hY hZ hx
      ext v
      simp only [cov.isCovariantDerivativeOnUniv.add hY hZ, Pi.add_apply,
        add_apply, sub_apply,
        smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, map_add, add_smul, smul_add]
      abel
    leibniz := by
      intro Y f x hY hf hx
      ext v
      simp only [cov.isCovariantDerivativeOnUniv.leibniz hY hf, Pi.smul_apply',
        add_apply, sub_apply,
        smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, map_smul,
        smul_eq_mul, smul_add, smul_sub, smul_smul]
      module }

lemma conformalConnection_apply
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (A Y : (x : M) → TangentSpace I x) (x : M) (v : TangentSpace I x) :
    conformalConnection g cov α A Y x v = cov Y x v + α x (Y x) • v +
      α x v • Y x - g.inner x (Y x) v • A x := rfl

/-- The usual exponential conformal factor is smooth. -/
theorem contMDiff_exp_two_mul {u : M → ℝ}
    (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => Real.exp (2 * u x)) :=
  Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hu)

/-- The derivative identity used in conformal metric compatibility. -/
theorem mvfderiv_exp_two_mul {u : M → ℝ}
    (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => Real.exp (2 * u y)) x v =
      2 * Real.exp (2 * u x) * mvfderiv I u x v := by
  have hd := ((hu x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (2 : ℝ)
  have he := (Real.hasDerivAt_exp (2 * u x)).hasFDerivAt.hasMFDerivAt.comp x hd
  have hv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) he.mfderiv
  change mvfderiv I (fun y => Real.exp (2 * u y)) x v =
    ((2 : ℝ) * mvfderiv I u x v) * Real.exp (2 * u x) at hv
  rw [hv]
  ring

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The symmetric conformal correction preserves zero torsion. -/
theorem torsion_conformalConnection
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (A : (x : M) → TangentSpace I x) (htor : cov.torsion = 0) :
    (conformalConnection g cov α A).torsion = 0 := by
  apply (CovariantDerivative.torsion_eq_zero_iff _).mpr
  intro X Y x hX hY
  have h := cov.torsion_eq_zero_iff.mp htor hX hY
  simp only [conformalConnection_apply]
  rw [g.symm x (Y x) (X x)]
  calc
    _ = cov Y x (X x) - cov X x (Y x) := by abel
    _ = _ := h

/-- Smoothness of the pairings is preserved by a smooth positive conformal factor. -/
theorem smooth_pairing_rescaleMetric
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => g.inner x (X x) (Y x)))
    (q : M → ℝ) (hq : ∀ x, 0 < q x)
    (hqs : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ q) :
    ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞
        (fun x => (rescaleMetric g q hq).inner x (X x) (Y x)) := by
  intro X Y hX hY
  exact hqs.mul (hg X Y hX hY)

/-- A conformal connection is compatible with `q g` if `dq = 2 q α` and
`A` is the metric dual of `α`. -/
theorem compatible_conformalConnection
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => g.inner x (X x) (Y x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) cov)
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (A : (x : M) → TangentSpace I x)
    (hA : ∀ x (v : TangentSpace I x), g.inner x (A x) v = α x v)
    (q : M → ℝ) (hq : ∀ x, 0 < q x)
    (hqs : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ q)
    (hqd : ∀ x (v : TangentSpace I x), mvfderiv I q x v = 2 * q x * α x v) :
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (rescaleMetric g q hq)) (conformalConnection g cov α A) := by
  intro Y Z hY hZ x v
  change mvfderiv I (fun y => q y * g.inner y (Y y) (Z y)) x v =
    q x * g.inner x (conformalConnection g cov α A Y x v) (Z x) +
    q x * g.inner x (Y x) (conformalConnection g cov α A Z x v)
  have hdq := (hqs x).mdifferentiableAt (by simp)
  have hdg := (hg Y Z hY hZ x).mdifferentiableAt (by simp)
  rw [mvfderiv_fun_mul hdq hdg]
  simp only [add_apply, smul_apply,
    smul_eq_mul, hqd, conformalConnection_apply, map_add, map_sub,
    map_smul, sub_apply]
  have hm : mvfderiv I (fun y => g.inner y (Y y) (Z y)) x v =
      g.inner x (cov Y x v) (Z x) + g.inner x (Y x) (cov Z x v) :=
    hmet Y Z hY hZ x v
  rw [hm, hA, g.symm x (Y x) (A x), hA,
    g.symm x (Z x) v, g.symm x (Y x) v]
  ring

end Submission.Obl.SphereFlow__surface_rounding
