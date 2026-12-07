-- Adapted from: here:o008
import Submission.Lib.FramedDiracContinuation.DiracOperators

/-! # Commutators of framed first-order operators on spinors -/

noncomputable section

namespace Submission.Lib.FramedDiracContinuation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Set
open scoped Manifold ContDiff

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- Pointwise composition of two smooth fields of spin endomorphisms. -/
def compose (a b : Coefficient I M) : Coefficient I M :=
  ⟨fun x => (a x).comp (b x), by
    let L := ContinuousLinearMap.compL ℂ Spinor Spinor Spinor
    exact ((L.isBoundedBilinearMap.contDiff.restrict_scalars ℝ).contMDiff.comp
      (a.contMDiff.prodMk_space b.contMDiff))⟩

theorem mult_compose (a b : Coefficient I M) : mult a * mult b = mult (compose a b) := rfl

theorem mult_sub (a b : Coefficient I M) : mult (a-b) = mult a - mult b := rfl

def multiplier : Coefficient I M →ₗ[ℝ] Operator I M where
  toFun := mult
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mult_comm_scalar (b : Coefficient I M) (q : C^∞⟮I,M;ℝ⟯) :
    ⁅mult b, mult (scalarCoeff q)⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  apply LinearMap.ext
  intro u
  exact ContMDiffMap.ext (fun x => ((b x).restrictScalars ℝ).map_smul (q x) (u x))

private theorem comm_prod_left (A B C : Operator I M) : ⁅A*B,C⁆ = A*⁅B,C⁆ + ⁅A,C⁆*B := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

private theorem comm_prod_right (A B C : Operator I M) : ⁅A,B*C⁆ = ⁅A,B⁆*C + B*⁅A,C⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

variable [IsManifold I ∞ M] (f : Frame I M)

/-- The span of smooth multiplication operators and single frame derivatives
with smooth matrix coefficients. -/
def firstOrder : Submodule ℝ (Operator I M) :=
  Submodule.span ℝ (range mult ∪ {A | ∃ (b : Coefficient I M) (i : Fin 3), mult b * d f i = A})

theorem order_mult (a : Coefficient I M) : mult a ∈ firstOrder f :=
  Submodule.subset_span (.inl ⟨a,rfl⟩)

theorem order_mult_d (a : Coefficient I M) (i : Fin 3) : mult a * d f i ∈ firstOrder f :=
  Submodule.subset_span (.inr ⟨a,i,rfl⟩)

theorem order_left_mult (a : Coefficient I M) {A : Operator I M} (h : A ∈ firstOrder f) :
    mult a * A ∈ firstOrder f := by
  induction h using Submodule.span_induction with
  | mem B hB =>
    rcases hB with ⟨b,rfl⟩ | ⟨b,i,rfl⟩
    · rw [mult_compose]; exact order_mult f _
    · rw [← mul_assoc, mult_compose]; exact order_mult_d f _ _
  | zero => simp
  | add B C _ _ hB hC => simpa only [mul_add] using (firstOrder f).add_mem hB hC
  | smul t B _ hB => simpa only [mul_smul_comm] using (firstOrder f).smul_mem t hB

theorem comm_d_mult (i : Fin 3) (b : Coefficient I M) :
    ⁅d f i, mult b⁆ = mult (dCoeff f i b) := by rw [Ring.lie_def, d_mult]; abel

omit [IsManifold I ∞ M] in
private theorem comm_mult_mult (a b : Coefficient I M) :
    ⁅mult a,mult b⁆ = mult (compose a b - compose b a) := by rw [Ring.lie_def, mult_sub, mult_compose, mult_compose]

/-- Commutation with a scalar multiplier always has order zero. -/
theorem scalar_commutator {A : Operator I M} (h : A ∈ firstOrder f) (q : C^∞⟮I,M;ℝ⟯) :
    ⁅A, mult (scalarCoeff q)⁆ ∈ (multiplier (I := I) (M := M)).range := by
  induction h using Submodule.span_induction with
  | mem B hB =>
    rcases hB with ⟨b,rfl⟩ | ⟨b,i,rfl⟩
    · rw [mult_comm_scalar]; exact Submodule.zero_mem _
    · rw [comm_prod_left, mult_comm_scalar, zero_mul, add_zero, comm_d_mult, mult_compose]
      exact ⟨_,rfl⟩
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add B C _ _ hB hC => rw [add_lie]; exact Submodule.add_mem _ hB hC
  | smul t B _ hB => rw [smul_lie]; exact Submodule.smul_mem _ t hB

/-- Multiplication by an arbitrary matrix can leave first-order terms in the commutator. -/
theorem order_comm_mult {A : Operator I M} (h : A ∈ firstOrder f) (b : Coefficient I M) :
    ⁅A, mult b⁆ ∈ firstOrder f := by
  induction h using Submodule.span_induction with
  | mem B hB =>
    rcases hB with ⟨z,rfl⟩ | ⟨z,i,rfl⟩
    · rw [comm_mult_mult]; exact order_mult f _
    · rw [comm_prod_left, comm_d_mult, mult_compose, comm_mult_mult]
      exact (firstOrder f).add_mem (order_mult f _) (order_mult_d f _ _)
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add B C _ _ hB hC => rw [add_lie]; exact Submodule.add_mem _ hB hC
  | smul t B _ hB => rw [smul_lie]; exact Submodule.smul_mem _ t hB

variable [FiniteDimensional ℝ E] [I.Boundaryless]

private def bracketCoeff (i j k : Fin 3) : C^∞⟮I,M;ℝ⟯ :=
  let _ := FiniteDimensional.completeSpace ℝ E
  ⟨f.bracket i j k, frame_bracket_smooth f i j k⟩

theorem comm_d_d (i j : Fin 3) : ⁅d f i,d f j⁆ =
    ∑ k, mult (scalarCoeff (bracketCoeff f i j k)) * d f k := by
  apply LinearMap.ext
  intro u
  apply ContMDiffMap.ext
  intro x
  simp only [Ring.lie_def, Fin.sum_univ_three]
  have h := frame_deriv_commutator f u.contMDiff i j x
  rw [Fin.sum_univ_three] at h
  exact h

theorem order_comm_d {A : Operator I M} (h : A ∈ firstOrder f) (j : Fin 3) :
    ⁅A,d f j⁆ ∈ firstOrder f := by
  induction h using Submodule.span_induction with
  | mem B hB =>
    rcases hB with ⟨b,rfl⟩ | ⟨b,i,rfl⟩
    · rw [← lie_skew, comm_d_mult]; exact (firstOrder f).neg_mem (order_mult f _)
    · rw [comm_prod_left, comm_d_d, ← lie_skew (mult b) (d f j), comm_d_mult, neg_mul (mult (dCoeff f j b)) (d f i)]
      exact (firstOrder f).add_mem (order_left_mult _ _ ((firstOrder f).sum_mem fun k _ => order_mult_d f _ _))
        ((firstOrder f).neg_mem (order_mult_d f _ _))
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add B C _ _ hB hC => rw [add_lie]; exact Submodule.add_mem _ hB hC
  | smul t B _ hB => rw [smul_lie]; exact Submodule.smul_mem _ t hB

/-- The scalar principal symbol of the transport term prevents second
order derivatives of the test spinor from appearing. -/
theorem order_comm_transport {A : Operator I M} (h : A ∈ firstOrder f) (z : Fin 3 → C^∞⟮I,M;ℝ⟯)
    (b : Coefficient I M) : ⁅A,(∑ i, mult (scalarCoeff (z i)) * d f i) + mult b⁆ ∈ firstOrder f := by
  rw [lie_add, lie_sum]
  refine (firstOrder f).add_mem ((firstOrder f).sum_mem fun i _ => ?_) (order_comm_mult f h b)
  obtain ⟨w,hw⟩ := scalar_commutator f h (z i)
  change mult w = _ at hw
  rw [comm_prod_right, ← hw]
  exact (firstOrder f).add_mem (order_mult_d f _ _) (order_left_mult f _ (order_comm_d f h i))

end Submission.Lib.FramedDiracContinuation
