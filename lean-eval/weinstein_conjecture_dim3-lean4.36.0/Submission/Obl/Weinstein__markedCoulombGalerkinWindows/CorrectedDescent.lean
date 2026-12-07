-- Adapted from this LOT tree, o070/x0171 at deb4397, CorrectedDescent.lean.
-- Adapted from this LOT tree, o063/935a6ef at 935a6ef, CorrectedDescent.lean.
-- Adapted from this LOT tree, o060/x0156 at 4daffe9, CorrectedDescent.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedRamps

/-! # Strict descent of the finite physical action on a confined segment -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Set
open scoped ContDiff RealInnerProductSpace Gradient NNReal

variable {P V G : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {a : P → V → V} {f : P → P → ℝ → V → V} {W : ℝ}

theorem gradient_zero_iff {A : V → ℝ} {x r : V} (df : HasGradientAt A r x) :
    fderiv ℝ A x = 0 ↔ r = 0 := by
  rw [df.hasFDerivAt.fderiv]
  exact (InnerProductSpace.toDual ℝ V).map_eq_zero_iff

/-- A segment in the unmodified region loses action. Equality returns the
initial point itself as a critical point, by Rolle's theorem and ODE uniqueness. -/
theorem strict_descent (u : RegularizedFlow.DrivenFamily a f W) (p : P)
    (A : V → ℝ) (r : V → V) (L : V → G →L[ℝ] V) (grad : ∀ x, HasGradientAt A (r x) x)
    (K : ℝ≥0) (lip : LipschitzWith K (a p)) (N : Set V)
    (agrees : ∀ y ∈ N, a p y = -tangent (L y) (r y)) {x : V} {t : ℝ}
    (ht : 0 < t) (inside : ∀ s ∈ Icc 0 t, u.flow p s x ∈ N) :
    A (u.flow p t x) ≤ A x ∧ (A (u.flow p t x) = A x → fderiv ℝ A x = 0) := by
  let y := fun s => u.flow p s x
  let value := fun s => A (y s)
  let slope := fun s => -(‖r (y s)‖^2+‖scalar (L (y s)) (r (y s))‖^2)
  have start : y 0 = x := (u.flow p).map_zero_apply x
  have der (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt value (slope s) s :=
    action_derivative _ (grad (y s)) ((u.auto_derivative p x s).congr_deriv (agrees _ (inside s hs)))
  have cont : ContinuousOn value (Icc 0 t) := fun s hs => (der s hs).continuousAt.continuousWithinAt
  have down := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) t) cont
    (f' := slope) (fun s hs => (der s (interior_subset hs)).hasDerivWithinAt)
    (fun _ _ => neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  change value t ≤ A x ∧ (value t = A x → fderiv ℝ A x = 0)
  have eq₀ : value 0 = A x := congrArg A start
  refine ⟨eq₀ ▸ down (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le, fun eqn => ?_⟩
  obtain ⟨s,hs,zero⟩ := exists_hasDerivAt_eq_zero ht cont (eq₀.trans eqn.symm)
    (fun s hs => der s (Ioo_subset_Icc_self hs))
  have rz : r (y s) = 0 := norm_eq_zero.mp (by
    dsimp only [slope] at zero
    nlinarith only [zero,norm_nonneg (r (y s)),sq_nonneg ‖scalar (L (y s)) (r (y s))‖])
  have az : a p (y s) = 0 := by
    rw [agrees _ (inside s (Ioo_subset_Icc_self hs)),rz]
    simp [tangent,scalar]
  have back := u.resting p K lip az (-s)
  change u.flow p (-s) (u.flow p s x) = y s at back
  rw [← (u.flow p).map_add,neg_add_cancel,(u.flow p).map_zero_apply] at back
  exact (gradient_zero_iff (grad x)).mpr (back.symm ▸ rz)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
