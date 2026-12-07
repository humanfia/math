import Submission.Obl.SphereFlow__pic2_rounding.TensorProducts
import Submission.Obl.SphereFlow__pic2_rounding.AlternatingInterpolation

/-! The alternating curvature tensor and its first two covariant derivatives. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

set_option linter.unusedSectionVars false

/-- Exchange two blocks of four tensor arguments. -/
noncomputable def tensorBlockSwap : Equiv.Perm (Fin 8) :=
  (finSumFinEquiv (m := 4) (n := 4)).symm.trans
    ((Equiv.sumComm (Fin 4) (Fin 4)).trans finSumFinEquiv)

theorem tensorBlockSwap_left (i : Fin 4) : tensorBlockSwap (Fin.castAdd 4 i) = Fin.natAdd 4 i := by
  change finSumFinEquiv (Sum.swap ((finSumFinEquiv (m := 4) (n := 4)).symm
    (Fin.castAdd 4 i))) = Fin.natAdd 4 i
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem tensorBlockSwap_right (i : Fin 4) : tensorBlockSwap (Fin.natAdd 4 i) = Fin.castAdd 4 i := by
  change finSumFinEquiv (Sum.swap ((finSumFinEquiv (m := 4) (n := 4)).symm
    (Fin.natAdd 4 i))) = Fin.castAdd 4 i
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem tensorBlockSwap_append {V : Type*} (X Y : Fin 4 → V) :
    (fun i => Fin.append X Y (tensorBlockSwap i)) = Fin.append Y X := by
  funext i
  refine Fin.addCases (m := 4) (n := 4) ?_ ?_ i
  · intro j; simp only [tensorBlockSwap_left, Fin.append_left, Fin.append_right]
  · intro j; simp only [tensorBlockSwap_right, Fin.append_left, Fin.append_right]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Alternating the product of a four-tensor with the metric wedge removes
all multiples of the metric wedge. -/
noncomputable def alternatingTensor (R : SmoothTensor (I := I) (M := M) 4) :
    SmoothTensor (I := I) (M := M) 8 :=
  (R.product roundTensor).sub ((R.product roundTensor).reindex tensorBlockSwap)

noncomputable def alternatingTensorD (D : SmoothTensor (I := I) (M := M) 5) :
    SmoothTensor (I := I) (M := M) 9 :=
  (D.product roundTensor).sub ((D.product roundTensor).reindex (tensorLiftPerm tensorBlockSwap))

noncomputable def alternatingTensorDD (DD : SmoothTensor (I := I) (M := M) 6) :
    SmoothTensor (I := I) (M := M) 10 :=
  (DD.product roundTensor).sub
    ((DD.product roundTensor).reindex (tensorLiftPerm (tensorLiftPerm tensorBlockSwap)))

theorem alternatingTensor_eval (R : SmoothTensor (I := I) (M := M) 4)
    (X Y : Fin 4 → Fields I M) (x : M) :
    (alternatingTensor R).eval (Fin.append X Y) x =
      R.eval X x * roundEvaluation Y x - roundEvaluation X x * R.eval Y x := by
  change (R.product roundTensor).eval (Fin.append X Y) x -
    (R.product roundTensor).eval (fun i => Fin.append X Y (tensorBlockSwap i)) x = _
  rw [tensorBlockSwap_append, SmoothTensor.product_append, SmoothTensor.product_append]
  change R.eval X x * roundEvaluation Y x - R.eval Y x * roundEvaluation X x = _
  ring

theorem product_cons_append {k : ℕ} (D : SmoothTensor (I := I) (M := M) (k + 1))
    (S : SmoothTensor (I := I) (M := M) 4)
    (U : Fields I M) (X : Fin k → Fields I M) (Y : Fin 4 → Fields I M) :
    (D.product S).eval (Fin.cons U (Fin.append X Y) : Fin (k + 5) → Fields I M) =
      D.eval (Fin.cons U X : Fin (k + 1) → Fields I M) * S.eval Y := by
  have h : (Fin.append (m := k + 1) (n := 4) (Fin.cons U X : Fin (k + 1) → Fields I M) Y : Fin (k + 5) → Fields I M) =
      (Fin.cons U (Fin.append X Y) : Fin (k + 5) → Fields I M) := by
    simpa only [Fin.cast_eq_self, Function.comp_def] using Fin.append_cons U X Y
  rw [← h, SmoothTensor.product_append]

theorem alternatingTensorD_eval (D : SmoothTensor (I := I) (M := M) 5)
    (U : Fields I M) (X Y : Fin 4 → Fields I M) (x : M) :
    (alternatingTensorD D).eval (Fin.cons U (Fin.append X Y) : Fin 9 → Fields I M) x =
      D.eval (Fin.cons U X) x * roundEvaluation Y x -
        roundEvaluation X x * D.eval (Fin.cons U Y) x := by
  change (D.product roundTensor).eval (Fin.cons U (Fin.append X Y) : Fin 9 → Fields I M) x -
    (D.product roundTensor).eval
      (fun i => (Fin.cons U (Fin.append X Y) : Fin 9 → Fields I M)
        (tensorLiftPerm tensorBlockSwap i)) x = _
  rw [tensorLiftPerm_cons, tensorBlockSwap_append, product_cons_append, product_cons_append]
  change D.eval (Fin.cons U X) x * roundEvaluation Y x -
    D.eval (Fin.cons U Y) x * roundEvaluation X x = _
  ring

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

/-- The displayed alternating first derivative is the actual covariant derivative. -/
theorem alternatingTensor_isDerivative
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (R : SmoothTensor (I := I) (M := M) 4)
    (D : SmoothTensor (I := I) (M := M) 5) (hD : R.IsDerivative cov D) :
    (alternatingTensor R).IsDerivative cov (alternatingTensorD D) := by
  have h := tensor_product_parallel_derivative cov R D roundTensor hD (roundTensor_parallel cov hmet)
  exact tensor_sub_derivative cov _ _ _ _ h
    (tensor_reindex_derivative cov _ _ h tensorBlockSwap)

/-- The displayed alternating second derivative is the actual covariant derivative. -/
theorem alternatingTensorD_isDerivative
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (D : SmoothTensor (I := I) (M := M) 5)
    (DD : SmoothTensor (I := I) (M := M) 6) (hDD : D.IsDerivative cov DD) :
    (alternatingTensorD D).IsDerivative cov (alternatingTensorDD DD) := by
  have h := tensor_product_parallel_derivative cov D DD roundTensor hDD (roundTensor_parallel cov hmet)
  exact tensor_sub_derivative cov _ _ _ _ h
    (tensor_reindex_derivative cov _ _ h (tensorLiftPerm tensorBlockSwap))

/-- A pointwise roundness defect bounds the alternating tensor; the roundness
center need not be continuous. -/
theorem alternatingTensor_bound
    (R : SmoothTensor (I := I) (M := M) 4) {a : ℝ}
    (hR : ∀ x : M, ∃ κ : ℝ, ∀ X : Fin 4 → Fields I M, UnitFields X x →
      |R.eval X x - κ * roundEvaluation X x| ≤ a)
    (X : Fin 8 → Fields I M) (x : M) (hX : UnitFields X x) :
    |(alternatingTensor R).eval X x| ≤ 4 * a := by
  obtain ⟨κ, hκ⟩ := hR x
  let L : Fin 4 → Fields I M := fun i => X (Fin.castAdd 4 i)
  let Q : Fin 4 → Fields I M := fun i => X (Fin.natAdd 4 i)
  have hL : UnitFields L x := fun i => hX (Fin.castAdd 4 i)
  have hQ : UnitFields Q x := fun i => hX (Fin.natAdd 4 i)
  have he : Fin.append L Q = X := Fin.append_castAdd_natAdd
  rw [← he, alternatingTensor_eval]
  exact alternating_product_abs_le (hκ L hL) (hκ Q hQ)
    (abs_roundEvaluation_le_two L x hL) (abs_roundEvaluation_le_two Q x hQ)

/-- Only the curvature Hessian is needed to bound the alternating Hessian. -/
theorem alternatingTensorDD_bound
    (DD : SmoothTensor (I := I) (M := M) 6) {b : ℝ}
    (hDD : ∀ X : Fin 6 → Fields I M, ∀ x, UnitFields X x → |DD.eval X x| ≤ b)
    (X : Fin 10 → Fields I M) (x : M) (hX : UnitFields X x) :
    |(alternatingTensorDD DD).eval X x| ≤ 4 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans
    (hDD (fun i => X (Fin.castAdd 4 i)) x (fun i => hX (Fin.castAdd 4 i)))
  have hprod (Y : Fin 10 → Fields I M) (hY : UnitFields Y x) :
      |(DD.product roundTensor).eval Y x| ≤ 2 * b := by
    rw [SmoothTensor.product_eval]
    change |DD.eval (fun i => Y (Fin.castAdd 4 i)) x *
      roundEvaluation (fun i => Y (Fin.natAdd 6 i)) x| ≤ 2 * b
    rw [abs_mul]
    have h₁ := hDD (fun i => Y (Fin.castAdd 4 i)) x (fun i => hY (Fin.castAdd 4 i))
    have h₂ := abs_roundEvaluation_le_two (fun i => Y (Fin.natAdd 6 i)) x
      (fun i => hY (Fin.natAdd 6 i))
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) hb).trans (by linarith)
  let σ := tensorLiftPerm (tensorLiftPerm tensorBlockSwap)
  change |(DD.product roundTensor).eval X x -
    (DD.product roundTensor).eval (fun i => X (σ i)) x| ≤ 4 * b
  exact (abs_sub _ _).trans (by
    have h₁ := hprod X hX
    have h₂ := hprod (fun i => X (σ i)) (fun i => hX (σ i))
    linarith)


/-- The first tensor derivative of the curvature evaluation is the usual
covariant curvature derivative. -/
theorem curvature_tensor_derivative
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (R : SmoothTensor (I := I) (M := M) 4)
    (D : SmoothTensor (I := I) (M := M) 5) (hD : R.IsDerivative cov D)
    (hR : ∀ X : Fin 4 → Fields I M,
      R.eval X = rm cov (X 0) (X 1) (X 3) (X 2))
    (U : Fields I M) (X : Fin 4 → Fields I M) (x : M) :
    D.eval (Fin.cons U X) x = drm cov U (X 0) (X 1) (X 3) (X 2) x := by
  have hR0 (Y : Fin 4 → Fields I M) :
      R.eval Y = rm cov (Y 0) (Y 1) (Y 3) (Y 2) - (0 : Scalars I M) * roundEvaluation Y := by
    simpa only [zero_mul, sub_zero] using hR Y
  simpa only [map_zero, ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul, sub_zero] using
    tensor_defect_derivative cov hmet R D hD (0 : Scalars I M) hR0 U X x

variable [CompactSpace M]

/-- Quantitative Schur from pointwise curvature roundness and a curvature
Hessian bound. The roundness centers may be arbitrary pointwise choices. -/
theorem schur_gradient_of_curvature_jet_bounds
    (hn : 3 ≤ Module.finrank ℝ E) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (R : SmoothTensor (I := I) (M := M) 4)
    (D : SmoothTensor (I := I) (M := M) 5)
    (DD : SmoothTensor (I := I) (M := M) 6)
    (hD : R.IsDerivative cov D) (hDD : D.IsDerivative cov DD)
    (hR : ∀ X : Fin 4 → Fields I M,
      R.eval X = rm cov (X 0) (X 1) (X 3) (X 2))
    {a b : ℝ} (hb : 0 ≤ b)
    (hnear : ∀ x : M, ∃ κ : ℝ, ∀ X : Fin 4 → Fields I M, UnitFields X x →
      |R.eval X x - κ * roundEvaluation X x| ≤ a)
    (hDDbound : ∀ X : Fin 6 → Fields I M, ∀ x, UnitFields X x → |DD.eval X x| ≤ b)
    (κ : Scalars I M)
    (htrace : ∀ (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M),
      (∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) →
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ x =
        ∑ i, ∑ j, rm cov (e i) (e j) (e j) (e i) x)
    (x : M) (v : TangentSpace I x) (hv : ‖v‖ = 1) :
    |mvfderiv I κ x v| ≤ 56 * Real.sqrt (a * b) := by
  have hformula (U : Fields I M) (X Y : Fin 4 → Fields I M) (y : M) :
      (alternatingTensorD D).eval (Fin.cons U (Fin.append X Y) : Fin 9 → Fields I M) y =
        drm cov U (X 0) (X 1) (X 3) (X 2) y * roundEvaluation Y y -
          roundEvaluation X y * drm cov U (Y 0) (Y 1) (Y 3) (Y 2) y := by
    rw [alternatingTensorD_eval, curvature_tensor_derivative cov hmet R D hD hR,
      curvature_tensor_derivative cov hmet R D hD hR]
  have h := scalar_gradient_of_alternating_tensor cov hn htor hmet
    (alternatingTensor R) (alternatingTensorD D) (alternatingTensorDD DD)
    (alternatingTensor_isDerivative cov hmet R D hD)
    (alternatingTensorD_isDerivative cov hmet D DD hDD) hformula
    (show 0 ≤ 4 * b by positivity) (alternatingTensor_bound R hnear)
    (alternatingTensorDD_bound DD hDDbound) κ htrace x v hv
  have hsqrt : Real.sqrt ((4 * a) * (4 * b)) = 4 * Real.sqrt (a * b) := by
    rw [show (4 * a) * (4 * b) = 16 * (a * b) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num
  rw [hsqrt] at h
  linarith

end Submission.Obl.SphereFlow__pic2_rounding
