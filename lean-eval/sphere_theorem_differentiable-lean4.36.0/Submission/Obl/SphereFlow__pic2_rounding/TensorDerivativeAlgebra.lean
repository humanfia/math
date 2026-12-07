import Submission.Obl.SphereFlow__pic2_rounding.TensorProducts

/-! Covariant tensor differentiation on smooth-field evaluations. -/

open Bundle Finset Function
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise tensoriality gives linearity over smooth functions. -/
theorem SmoothTensor.eval_fmul {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (X : Fin k → Fields I M) (i : Fin k) (f : Scalars I M) (U : Fields I M) :
    T.eval (update X i (fmul f U)) = f * T.eval (update X i U) := by
  classical
  ext x
  have h := T.tensorial x (update X i (fmul f U)) (update X i (f x • U)) (by
    intro j
    by_cases h : j = i
    · subst j; rw [update_self, update_self]; rfl
    · simp only [update_of_ne h])
  rw [h, T.eval.map_update_smul]
  rfl

/-- Differentiation of scalar functions is real-linear. -/
noncomputable def scalarDerivativeLinear (A : Fields I M) : Scalars I M →ₗ[ℝ] Scalars I M where
  toFun := dir A
  map_add' := (dir A).map_add
  map_smul' := by
    intro r f
    ext x
    change mvfderiv I (fun y => r • f y) x (A x) = r • mvfderiv I f x (A x)
    rw [mvfderiv_fun_smul mdifferentiableAt_const (f.contMDiff.mdifferentiable (by simp) x)]
    rw [mvfderiv_const]
    simp

theorem scalarDerivativeLinear_apply (A : Fields I M) (f : Scalars I M) :
    scalarDerivativeLinear A f = dir A f := rfl

theorem scalarDerivativeLinear_add (A B : Fields I M) :
    scalarDerivativeLinear (A + B) = scalarDerivativeLinear A + scalarDerivativeLinear B := by
  ext f x
  change mvfderiv I f x (A x + B x) = mvfderiv I f x (A x) + mvfderiv I f x (B x)
  exact map_add _ _ _

theorem scalarDerivativeLinear_smul (r : ℝ) (A : Fields I M) :
    scalarDerivativeLinear (r • A) = r • scalarDerivativeLinear A := by
  ext f x
  change mvfderiv I f x (r • A x) = r • mvfderiv I f x (A x)
  exact map_smul _ _ _

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

/-- Insert one connection term into a real-multilinear tensor evaluation. -/
noncomputable def tensorConnectionSlot {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (A : Fields I M) (i : Fin k) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Fields I M) (Scalars I M) :=
  T.eval.compLinearMap (update (fun _ => LinearMap.id) i (nabla cov A))

theorem tensorConnectionSlot_apply {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (A : Fields I M) (i : Fin k) (X : Fin k → Fields I M) :
    tensorConnectionSlot cov T A i X = T.eval (update X i (nabla cov A (X i))) := by
  classical
  change T.eval (fun j => update (fun _ => LinearMap.id) i (nabla cov A) j (X j)) = _
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

/-- The connection correction preserves real multilinearity. -/
noncomputable def tensorDerivativeAlong {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (A : Fields I M) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Fields I M) (Scalars I M) :=
  (scalarDerivativeLinear A).compMultilinearMap T.eval - ∑ i, tensorConnectionSlot cov T A i

theorem tensorDerivativeAlong_apply {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (A : Fields I M) (X : Fin k → Fields I M) :
    tensorDerivativeAlong cov T A X = dir A (T.eval X) - ∑ i, T.eval (update X i (nabla cov A (X i))) := by
  simp only [tensorDerivativeAlong, _root_.sub_apply, _root_.sum_apply,
    LinearMap.compMultilinearMap_apply, tensorConnectionSlot_apply]
  rfl

/-- The differentiation direction is also real-linear. -/
noncomputable def tensorDerivativeLinear {k : ℕ} (T : SmoothTensor (I := I) (M := M) k) :
    Fields I M →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Fields I M) (Scalars I M) where
  toFun := tensorDerivativeAlong cov T
  map_add' := by
    intro A B
    apply MultilinearMap.ext
    intro X
    simp only [tensorDerivativeAlong_apply, _root_.add_apply]
    change (scalarDerivativeLinear (A + B)) (T.eval X) - _ = _
    rw [scalarDerivativeLinear_add]
    simp only [map_add, LinearMap.add_apply, T.eval.map_update_add, Finset.sum_add_distrib]
    simp only [scalarDerivativeLinear_apply]
    abel
  map_smul' := by
    intro r A
    apply MultilinearMap.ext
    intro X
    simp only [tensorDerivativeAlong_apply, _root_.smul_apply]
    change (scalarDerivativeLinear (r • A)) (T.eval X) - _ = _
    rw [scalarDerivativeLinear_smul]
    simp only [map_smul, LinearMap.smul_apply, T.eval.map_update_smul, RingHom.id_apply]
    rw [← Finset.smul_sum, smul_sub]
    rfl

/-- The unbundled candidate covariant derivative, with direction in the first slot. -/
noncomputable def tensorDerivativeEval {k : ℕ} (T : SmoothTensor (I := I) (M := M) k) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (k + 1) => Fields I M) (Scalars I M) :=
  (tensorDerivativeLinear cov T).uncurryLeft

theorem tensorDerivativeEval_cons {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (A : Fields I M) (X : Fin k → Fields I M) :
    tensorDerivativeEval cov T (Fin.cons A X) =
      dir A (T.eval X) - ∑ i, T.eval (update X i (nabla cov A (X i))) := by
  exact tensorDerivativeAlong_apply cov T A X

theorem tensor_dir_fmul (f : Scalars I M) (A : Fields I M) (h : Scalars I M) :
    dir (fmul f A) h = f * dir A h := by
  ext x
  change mvfderiv I h x (f x • A x) = f x • mvfderiv I h x (A x)
  exact map_smul _ _ _

theorem tensor_nabla_fmul_left (f : Scalars I M) (A U : Fields I M) :
    nabla cov (fmul f A) U = fmul f (nabla cov A U) := by
  ext x
  exact map_smul (cov U x) (f x) (A x)

theorem tensor_nabla_fmul_right (f : Scalars I M) (A U : Fields I M) :
    nabla cov A (fmul f U) = fmul (dir A f) U + fmul f (nabla cov A U) := by
  ext x
  change cov (fun y => f y • U y) x (A x) =
    mvfderiv I f x (A x) • U x + f x • cov U x (A x)
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (A x))
    (cov.isCovariantDerivativeOnUniv.leibniz U.mdifferentiableAt
      (f.contMDiff.mdifferentiable (by simp) x))
  simpa only [Pi.smul_def', _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, add_comm] using h

/-- Smooth-function linearity in the differentiation direction. -/
theorem tensorDerivativeEval_fmul_first {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (A : Fields I M) (X : Fin k → Fields I M) (f : Scalars I M) :
    tensorDerivativeEval cov T (Fin.cons (fmul f A) X) =
      f * tensorDerivativeEval cov T (Fin.cons A X) := by
  simp only [tensorDerivativeEval_cons, tensor_dir_fmul, tensor_nabla_fmul_left,
    T.eval_fmul, ← Finset.mul_sum]
  ring

/-- Smooth-function linearity in every tensor slot follows from cancellation
of the scalar product rule against the connection correction. -/
theorem tensorDerivativeEval_fmul_tail {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (A : Fields I M) (X : Fin k → Fields I M) (i : Fin k)
    (f : Scalars I M) (U : Fields I M) :
    tensorDerivativeEval cov T (Fin.cons A (update X i (fmul f U))) =
      f * tensorDerivativeEval cov T (Fin.cons A (update X i U)) := by
  classical
  have hc (j : Fin k) :
      T.eval (update (update X i (fmul f U)) j (nabla cov A (update X i (fmul f U) j))) =
        (if j = i then dir A f * T.eval (update X i U) else 0) +
          f * T.eval (update (update X i U) j (nabla cov A (update X i U j))) := by
    by_cases h : j = i
    · subst j
      simp only [update_self, update_idem, tensor_nabla_fmul_right, T.eval.map_update_add,
        T.eval_fmul, ite_true]
    · simp only [update_of_ne h, ite_eq_right h, zero_add]
      rw [update_comm (Ne.symm h), update_comm (Ne.symm h), T.eval_fmul]
  simp only [tensorDerivativeEval_cons, T.eval_fmul, schur_dir_mul, hc,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  ring

/-- The derivative candidate is linear over smooth functions in every argument. -/
theorem tensorDerivativeEval_fmul {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (X : Fin (k + 1) → Fields I M) (i : Fin (k + 1))
    (f : Scalars I M) (U : Fields I M) :
    tensorDerivativeEval cov T (update X i (fmul f U)) =
      f * tensorDerivativeEval cov T (update X i U) := by
  classical
  have hX : Fin.cons (X 0) (Fin.tail X) = X := Fin.cons_self_tail X
  rw [← hX]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.update_cons_zero, Fin.update_cons_zero]
    exact tensorDerivativeEval_fmul_first cov T U (Fin.tail X) f
  · rw [← Fin.cons_update, ← Fin.cons_update]
    exact tensorDerivativeEval_fmul_tail cov T (X 0) (Fin.tail X) j f U

end Submission.Obl.SphereFlow__pic2_rounding
