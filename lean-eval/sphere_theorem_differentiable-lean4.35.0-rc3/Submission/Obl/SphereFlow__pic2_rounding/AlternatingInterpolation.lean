import Submission.Obl.SphereFlow__pic2_rounding.ScalarGradient

/-! Combining compact tensor interpolation, the alternating-product Bianchi
estimate, and the normalized scalar trace. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

set_option linter.unusedSectionVars false

/-- Alternating with a bounded fixed tensor cancels any scalar multiple of it. -/
theorem alternating_product_abs_le {r₁ r₂ i₁ i₂ κ A : ℝ}
    (hr₁ : |r₁ - κ * i₁| ≤ A) (hr₂ : |r₂ - κ * i₂| ≤ A)
    (hi₁ : |i₁| ≤ 2) (hi₂ : |i₂| ≤ 2) :
    |r₁ * i₂ - i₁ * r₂| ≤ 4 * A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hr₁
  calc
    _ = |(r₁ - κ * i₁) * i₂ - i₁ * (r₂ - κ * i₂)| := by congr 1; ring
    _ ≤ |r₁ - κ * i₁| * |i₂| + |i₁| * |r₂ - κ * i₂| := by
      simpa only [abs_mul] using abs_sub ((r₁ - κ * i₁) * i₂) (i₁ * (r₂ - κ * i₂))
    _ ≤ A * 2 + 2 * A := add_le_add
      (mul_le_mul hr₁ hi₂ (abs_nonneg _) hA)
      (mul_le_mul hi₁ hr₂ (abs_nonneg _) (by norm_num))
    _ = _ := by ring

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The alternating-product route to small curvature derivative with an
explicit square-root rate. -/
theorem drm_bound_of_alternating_tensor
    (hn : 3 ≤ Module.finrank ℝ E) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (T : SmoothTensor (I := I) (M := M) 8)
    (D : SmoothTensor (I := I) (M := M) 9)
    (DD : SmoothTensor (I := I) (M := M) 10)
    (hD : T.IsDerivative cov D) (hDD : D.IsDerivative cov DD)
    (hformula : ∀ (U : Fields I M) (X Y : Fin 4 → Fields I M) (x : M),
      D.eval (Fin.cons U (Fin.append X Y)) x =
        drm cov U (X 0) (X 1) (X 3) (X 2) x * roundEvaluation Y x -
          roundEvaluation X x * drm cov U (Y 0) (Y 1) (Y 3) (Y 2) x)
    {a b : ℝ} (hb : 0 ≤ b)
    (hTbound : ∀ X : Fin 8 → Fields I M, ∀ x, UnitFields X x → |T.eval X x| ≤ a)
    (hDDbound : ∀ X : Fin 10 → Fields I M, ∀ x, UnitFields X x → |DD.eval X x| ≤ b)
    (U : Fields I M) (X : Fin 4 → Fields I M) (x : M)
    (hU : ‖U x‖ = 1) (hX : UnitFields X x) :
    |drm cov U (X 0) (X 1) (X 3) (X 2) x| ≤ 14 * Real.sqrt (a * b) := by
  have halt (V : Fields I M) (Y Z : Fin 4 → Fields I M)
      (hV : ‖V x‖ = 1) (hY : UnitFields Y x) (hZ : UnitFields Z x) :
      |drm cov V (Y 0) (Y 1) (Y 3) (Y 2) x * roundEvaluation Z x -
          roundEvaluation Y x * drm cov V (Z 0) (Z 1) (Z 3) (Z 2) x| ≤
        2 * Real.sqrt (a * b) := by
    have hunit : UnitFields (Fin.cons V (Fin.append Y Z)) x := by
      intro i
      refine Fin.cases hV (fun j => ?_) i
      refine Fin.addCases ?_ ?_ j
      · intro k; simpa using hY k
      · intro k
        have hk : k.addNat 4 = Fin.natAdd 4 k := by ext; simp
        simpa only [hk, Fin.cons_succ, Fin.append_right] using hZ k
    have h := tensor_interpolation_abs cov hmet T D DD hD hDD hb hTbound hDDbound
      (Fin.cons V (Fin.append Y Z)) x hunit
    rwa [hformula] at h
  have h := drm_bound_of_alternating_product cov hn htor hmet x halt U X hU hX
  linarith

/-- The same rate passes to normalized scalar curvature, without a scalar
Hessian estimate. -/
theorem scalar_gradient_of_alternating_tensor
    (hn : 3 ≤ Module.finrank ℝ E) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (T : SmoothTensor (I := I) (M := M) 8)
    (D : SmoothTensor (I := I) (M := M) 9)
    (DD : SmoothTensor (I := I) (M := M) 10)
    (hD : T.IsDerivative cov D) (hDD : D.IsDerivative cov DD)
    (hformula : ∀ (U : Fields I M) (X Y : Fin 4 → Fields I M) (x : M),
      D.eval (Fin.cons U (Fin.append X Y)) x =
        drm cov U (X 0) (X 1) (X 3) (X 2) x * roundEvaluation Y x -
          roundEvaluation X x * drm cov U (Y 0) (Y 1) (Y 3) (Y 2) x)
    {a b : ℝ} (hb : 0 ≤ b)
    (hTbound : ∀ X : Fin 8 → Fields I M, ∀ x, UnitFields X x → |T.eval X x| ≤ a)
    (hDDbound : ∀ X : Fin 10 → Fields I M, ∀ x, UnitFields X x → |DD.eval X x| ≤ b)
    (κ : Scalars I M)
    (htrace : ∀ (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M),
      (∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) →
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ x =
        ∑ i, ∑ j, rm cov (e i) (e j) (e j) (e i) x)
    (x : M) (v : TangentSpace I x) (hv : ‖v‖ = 1) :
    |mvfderiv I κ x v| ≤ 14 * Real.sqrt (a * b) :=
  normalized_scalar_gradient_bound cov (by omega) htor hmet κ htrace
    (drm_bound_of_alternating_tensor cov hn htor hmet T D DD hD hDD hformula hb hTbound hDDbound)
    x v hv

end Submission.Obl.SphereFlow__pic2_rounding
