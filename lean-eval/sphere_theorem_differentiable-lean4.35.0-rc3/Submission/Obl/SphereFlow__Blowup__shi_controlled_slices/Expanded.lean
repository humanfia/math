import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.FieldTensor

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

noncomputable def rawR4 (g : RiemannianMetric (TangentSpace I : M → Type _))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y Z W : (x : M) → TangentSpace I x) (y : M) : ℝ :=
  g.inner y (LeanEval.Geometry.SphereTheorem.curv D X Y W y) (Z y)

noncomputable def rawR5 (g : RiemannianMetric (TangentSpace I : M → Type _))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (V X Y Z W : (x : M) → TangentSpace I x) (y : M) : ℝ :=
  mvfderiv I (rawR4 g D X Y Z W) y (V y) -
    rawR4 g D (fun z => D X z (V z)) Y Z W y -
    rawR4 g D X (fun z => D Y z (V z)) Z W y -
    rawR4 g D X Y (fun z => D Z z (V z)) W y -
    rawR4 g D X Y Z (fun z => D W z (V z)) y

noncomputable def rawR6 (g : RiemannianMetric (TangentSpace I : M → Type _))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V X Y Z W : (x : M) → TangentSpace I x) (y : M) : ℝ :=
  mvfderiv I (rawR5 g D V X Y Z W) y (U y) -
    rawR5 g D (fun z => D V z (U z)) X Y Z W y -
    rawR5 g D V (fun z => D X z (U z)) Y Z W y -
    rawR5 g D V X (fun z => D Y z (U z)) Z W y -
    rawR5 g D V X Y (fun z => D Z z (U z)) W y -
    rawR5 g D V X Y Z (fun z => D W z (U z)) y

variable (g : RiemannianMetric (TangentSpace I : M → Type _))
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  [D.ContMDiffCovariantDerivative ∞] (hg : SmoothPairings g) (htor : D.torsion = 0)

include htor

/-- Degree zero with the last two slots arranged as in the frozen statement. -/
theorem fieldTensor_zero_raw (X Y Z W : Fields I M) :
    ⇑(fieldTensor g D hg 0 ![X, Y, W, Z]) = rawR4 g D X Y Z W := by
  funext y
  change g.inner y (curvature D X Y W y) (Z y) = _
  rw [curvature_eq D htor]
  rfl

/-- Degree one expands to the four correction terms in the frozen statement. -/
theorem fieldTensor_one_raw (V X Y Z W : Fields I M) :
    ⇑(fieldTensor g D hg 1 ![V, X, Y, W, Z]) = rawR5 g D V X Y Z W := by
  have h0 : Function.update ![X, Y, W, Z] (0 : Fin 4) (nabla D V X) =
      ![nabla D V X, Y, W, Z] := by ext j; fin_cases j <;> simp
  have h1 : Function.update ![X, Y, W, Z] (1 : Fin 4) (nabla D V Y) =
      ![X, nabla D V Y, W, Z] := by ext j; fin_cases j <;> simp
  have h2 : Function.update ![X, Y, W, Z] (2 : Fin 4) (nabla D V W) =
      ![X, Y, nabla D V W, Z] := by ext j; fin_cases j <;> simp
  have h3 : Function.update ![X, Y, W, Z] (3 : Fin 4) (nabla D V Z) =
      ![X, Y, W, nabla D V Z] := by ext j; fin_cases j <;> simp
  funext y
  change mvfderiv I (fieldTensor g D hg 0 ![X, Y, W, Z]) y (V y) -
    (∑ l : Fin 4, fieldTensor g D hg 0 (Function.update ![X, Y, W, Z] l
      (nabla D V (![X, Y, W, Z] l)))) y = _
  rw [scalar_sum_apply, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    h0, h1, h2, h3, fieldTensor_zero_raw g D hg htor]
  change mvfderiv I (rawR4 g D X Y Z W) y (V y) -
    (rawR4 g D (nabla D V X) Y Z W y + rawR4 g D X (nabla D V Y) Z W y +
      rawR4 g D X Y Z (nabla D V W) y + rawR4 g D X Y (nabla D V Z) W y) = _
  unfold rawR5
  have hnabla (A B : Fields I M) : ⇑(nabla D A B) = fun z => D B z (A z) := rfl
  simp only [hnabla]
  ring

/-- Degree two expands to the exact six-field expression in the frozen statement. -/
theorem fieldTensor_two_raw (U V X Y Z W : Fields I M) :
    ⇑(fieldTensor g D hg 2 ![U, V, X, Y, W, Z]) = rawR6 g D U V X Y Z W := by
  have h0 : Function.update ![V, X, Y, W, Z] (0 : Fin 5) (nabla D U V) =
      ![nabla D U V, X, Y, W, Z] := by ext j; fin_cases j <;> simp
  have h1 : Function.update ![V, X, Y, W, Z] (1 : Fin 5) (nabla D U X) =
      ![V, nabla D U X, Y, W, Z] := by ext j; fin_cases j <;> simp
  have h2 : Function.update ![V, X, Y, W, Z] (2 : Fin 5) (nabla D U Y) =
      ![V, X, nabla D U Y, W, Z] := by ext j; fin_cases j <;> simp
  have h3 : Function.update ![V, X, Y, W, Z] (3 : Fin 5) (nabla D U W) =
      ![V, X, Y, nabla D U W, Z] := by ext j; fin_cases j <;> simp
  have h4 : Function.update ![V, X, Y, W, Z] (4 : Fin 5) (nabla D U Z) =
      ![V, X, Y, W, nabla D U Z] := by ext j; fin_cases j <;> simp
  funext y
  change mvfderiv I (fieldTensor g D hg 1 ![V, X, Y, W, Z]) y (U y) -
    (∑ l : Fin 5, fieldTensor g D hg 1 (Function.update ![V, X, Y, W, Z] l
      (nabla D U (![V, X, Y, W, Z] l)))) y = _
  rw [scalar_sum_apply, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    h0, h1, h2, h3, h4, fieldTensor_one_raw g D hg htor]
  change mvfderiv I (rawR5 g D V X Y Z W) y (U y) -
    (rawR5 g D (nabla D U V) X Y Z W y + rawR5 g D V (nabla D U X) Y Z W y +
      rawR5 g D V X (nabla D U Y) Z W y + rawR5 g D V X Y Z (nabla D U W) y +
      rawR5 g D V X Y (nabla D U Z) W y) = _
  unfold rawR6
  have hnabla (A B : Fields I M) : ⇑(nabla D A B) = fun z => D B z (A z) := rfl
  simp only [hnabla]
  ring

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
