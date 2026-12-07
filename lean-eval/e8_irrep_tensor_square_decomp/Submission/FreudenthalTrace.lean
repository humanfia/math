import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Trace

namespace Submission.FreudenthalTrace

open LieAlgebra LieModule

noncomputable section

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
  [FiniteDimensional ℂ M]

variable (H : LieSubalgebra ℂ L) [LieRing.IsNilpotent H]

def raisingMap (alpha weight : Module.Dual ℂ H) (e : L)
    (he : e ∈ rootSpace H alpha) :
    genWeightSpace M weight →ₗ[ℂ] genWeightSpace M (alpha + weight) where
  toFun m := ⟨⁅e, (m : M)⁆,
    lie_mem_genWeightSpace_of_mem_genWeightSpace he m.property⟩
  map_add' u v := by ext; simp
  map_smul' c u := by ext; simp

def loweringMapAfterRaise (alpha weight : Module.Dual ℂ H) (f : L)
    (hf : f ∈ rootSpace H (-alpha)) :
    genWeightSpace M (alpha + weight) →ₗ[ℂ] genWeightSpace M weight where
  toFun m := ⟨⁅f, (m : M)⁆, by
    have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace hf m.property
    have hweight : (-⇑alpha + ⇑(alpha + weight) : H → ℂ) = ⇑weight := by
      funext x
      change -alpha x + (alpha x + weight x) = weight x
      ring
    rw [hweight] at hm
    exact hm⟩
  map_add' u v := by ext; simp
  map_smul' c u := by ext; simp

theorem trace_lowerRaise_step (alpha weight : Module.Dual ℂ H)
    (h₀ : H) (e f : L) (triple : IsSl2Triple (h₀ : L) e f)
    (he : e ∈ rootSpace H alpha) (hf : f ∈ rootSpace H (-alpha)) :
    LinearMap.trace ℂ (genWeightSpace M weight)
        ((loweringMapAfterRaise (M := M) H alpha weight f hf).comp
          (raisingMap (M := M) H alpha weight e he)) =
      LinearMap.trace ℂ (genWeightSpace M (alpha + weight))
          ((loweringMapAfterRaise (M := M) H alpha (alpha + weight) f hf).comp
            (raisingMap (M := M) H alpha (alpha + weight) e he)) +
        Module.finrank ℂ (genWeightSpace M (alpha + weight)) •
          (alpha + weight) h₀ := by
  let E := raisingMap (M := M) H alpha weight e he
  let F := loweringMapAfterRaise (M := M) H alpha weight f hf
  let E' := raisingMap (M := M) H alpha (alpha + weight) e he
  let F' := loweringMapAfterRaise (M := M) H alpha (alpha + weight) f hf
  have hcross :
      LinearMap.trace ℂ (genWeightSpace M weight) (F.comp E) =
        LinearMap.trace ℂ (genWeightSpace M (alpha + weight)) (E.comp F) :=
    LinearMap.trace_comp_comm' E F
  have hendo : E.comp F = F'.comp E' +
      LieModule.toEnd ℂ H (genWeightSpace M (alpha + weight)) h₀ := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    change ⁅e, ⁅f, (m : M)⁆⁆ =
      ⁅f, ⁅e, (m : M)⁆⁆ + ⁅(h₀ : L), (m : M)⁆
    rw [← triple.lie_e_f, lie_lie]
    abel
  rw [hcross, hendo, map_add, LieModule.trace_toEnd_genWeightSpace]

def shiftWeight (alpha weight : Module.Dual ℂ H) : ℕ → Module.Dual ℂ H
  | 0 => weight
  | Nat.succ n => alpha + shiftWeight alpha weight n

omit [LieRing.IsNilpotent H] in
@[simp]
theorem shiftWeight_zero (alpha weight : Module.Dual ℂ H) :
    shiftWeight H alpha weight 0 = weight := rfl

omit [LieRing.IsNilpotent H] in
@[simp]
theorem shiftWeight_succ (alpha weight : Module.Dual ℂ H) (n : ℕ) :
    shiftWeight H alpha weight (Nat.succ n) = alpha + shiftWeight H alpha weight n := rfl

omit [LieRing.IsNilpotent H] in
theorem shiftWeight_eq_nsmul_add (alpha weight : Module.Dual ℂ H) (n : ℕ) :
    shiftWeight H alpha weight n = n • alpha + weight := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [shiftWeight_succ, ih, add_nsmul]
      module

def lowerRaiseTrace (alpha weight : Module.Dual ℂ H)
    (e f : L) (he : e ∈ rootSpace H alpha) (hf : f ∈ rootSpace H (-alpha))
    (n : ℕ) : ℂ :=
  LinearMap.trace ℂ (genWeightSpace M (shiftWeight H alpha weight n))
    ((loweringMapAfterRaise (M := M) H alpha (shiftWeight H alpha weight n) f hf).comp
      (raisingMap (M := M) H alpha (shiftWeight H alpha weight n) e he))

theorem lowerRaiseTrace_step (alpha weight : Module.Dual ℂ H)
    (h₀ : H) (e f : L) (triple : IsSl2Triple (h₀ : L) e f)
    (he : e ∈ rootSpace H alpha) (hf : f ∈ rootSpace H (-alpha)) (n : ℕ) :
    lowerRaiseTrace (M := M) H alpha weight e f he hf n =
      lowerRaiseTrace (M := M) H alpha weight e f he hf (Nat.succ n) +
        Module.finrank ℂ (genWeightSpace M (shiftWeight H alpha weight (Nat.succ n))) •
          shiftWeight H alpha weight (Nat.succ n) h₀ := by
  unfold lowerRaiseTrace
  exact trace_lowerRaise_step (M := M) H alpha (shiftWeight H alpha weight n)
    h₀ e f triple he hf

private theorem telescope (T D : ℕ → ℂ)
    (step : ∀ n, T n = T (Nat.succ n) + D (Nat.succ n)) (n : ℕ) :
    T 0 = ∑ k ∈ Finset.range n, D (Nat.succ k) + T n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [ih, step n, Finset.sum_range_succ]
      ring

omit [FiniteDimensional ℂ M] in
theorem lowerRaiseTrace_eq_zero_of_weightSpace_eq_bot
    (alpha weight : Module.Dual ℂ H)
    (e f : L) (he : e ∈ rootSpace H alpha) (hf : f ∈ rootSpace H (-alpha))
    (n : ℕ) (hbot : genWeightSpace M (shiftWeight H alpha weight n) = ⊥) :
    lowerRaiseTrace (M := M) H alpha weight e f he hf n = 0 := by
  let W := genWeightSpace M (shiftWeight H alpha weight n)
  let T : Module.End ℂ W :=
    (loweringMapAfterRaise (M := M) H alpha (shiftWeight H alpha weight n) f hf).comp
      (raisingMap (M := M) H alpha (shiftWeight H alpha weight n) e he)
  haveI : Subsingleton W := by
    rw [← not_nontrivial_iff_subsingleton, LieSubmodule.nontrivial_iff_ne_bot]
    exact not_not.mpr hbot
  have hT : T = 0 := Subsingleton.elim _ _
  change LinearMap.trace ℂ W T = 0
  rw [hT, map_zero]

theorem lowerRaiseTrace_eq_sum (alpha weight : Module.Dual ℂ H)
    (h₀ : H) (e f : L) (triple : IsSl2Triple (h₀ : L) e f)
    (he : e ∈ rootSpace H alpha) (hf : f ∈ rootSpace H (-alpha))
    (n : ℕ) (hbot : genWeightSpace M (shiftWeight H alpha weight n) = ⊥) :
    lowerRaiseTrace (M := M) H alpha weight e f he hf 0 =
      ∑ k ∈ Finset.range n,
        Module.finrank ℂ (genWeightSpace M (shiftWeight H alpha weight (Nat.succ k))) •
          shiftWeight H alpha weight (Nat.succ k) h₀ := by
  let T := lowerRaiseTrace (M := M) H alpha weight e f he hf
  let D : ℕ → ℂ := fun k =>
    Module.finrank ℂ (genWeightSpace M (shiftWeight H alpha weight k)) •
      shiftWeight H alpha weight k h₀
  have htel := telescope T D
    (lowerRaiseTrace_step (M := M) H alpha weight h₀ e f triple he hf) n
  dsimp only [T, D] at htel
  rw [lowerRaiseTrace_eq_zero_of_weightSpace_eq_bot
    (M := M) H alpha weight e f he hf n hbot, add_zero] at htel
  exact htel

end

end Submission.FreudenthalTrace
