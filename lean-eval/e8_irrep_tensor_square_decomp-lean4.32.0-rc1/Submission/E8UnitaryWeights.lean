import Submission.E8CasimirAction
import Submission.IntegralWeights
import Submission.Probe

namespace Submission.E8UnitaryWeights

open LieAlgebra LieModule
open Submission.E8Complex Submission.E8HighestWeight Submission.Probe

noncomputable section

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [LieRingModule L M] [LieModule ℂ L M]

theorem simpleCartan_symmetric (hU : E8Unitary M)
    (i : E8Complex.simpleBase.support) (x y : M) :
    inner ℂ ⁅(E8HighestWeight.e8Basis.h' i : L), x⁆ y =
      inner ℂ x ⁅(E8HighestWeight.e8Basis.h' i : L), y⁆ := by
  have hh := E8HighestWeight.e8Basis.sl2 i |>.lie_e_f
  change ⁅E8HighestWeight.e8Basis.e i, E8HighestWeight.e8Basis.f i⁆ =
    (E8HighestWeight.e8Basis.h' i : L) at hh
  rw [← hh]
  have hx :
      ⁅⁅E8HighestWeight.e8Basis.e i, E8HighestWeight.e8Basis.f i⁆, x⁆ =
        ⁅E8HighestWeight.e8Basis.e i,
            ⁅E8HighestWeight.e8Basis.f i, x⁆⁆ -
            ⁅E8HighestWeight.e8Basis.f i,
            ⁅E8HighestWeight.e8Basis.e i, x⁆⁆ := by
    rw [leibniz_lie]
    module
  have hy :
      ⁅⁅E8HighestWeight.e8Basis.e i, E8HighestWeight.e8Basis.f i⁆, y⁆ =
        ⁅E8HighestWeight.e8Basis.e i,
            ⁅E8HighestWeight.e8Basis.f i, y⁆⁆ -
            ⁅E8HighestWeight.e8Basis.f i,
            ⁅E8HighestWeight.e8Basis.e i, y⁆⁆ := by
    rw [leibniz_lie]
    module
  rw [hx, hy, inner_sub_left, inner_sub_right]
  rw [hU.adjoint, hU.f_adjoint, hU.f_adjoint, hU.adjoint]

omit [LieRingModule L M] [LieModule ℂ L M] in
theorem symmetric_pow_apply_zero
    (T : Module.End ℂ M)
    (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (n : ℕ) {x : M} (hx : (T ^ n) x = 0) : T x = 0 := by
  induction n generalizing x with
  | zero =>
      simpa using congrArg T hx
  | succ n ih =>
      have hpow : (T ^ n) (T x) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ]
        exact hx
      have hsq : T (T x) = 0 := ih hpow
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      calc
        inner ℂ (T x) (T x) = inner ℂ x (T (T x)) := hT x (T x)
        _ = 0 := by rw [hsq, inner_zero_right]

theorem simpleCartan_lie_eq_smul_of_mem_genWeightSpace
    [FiniteDimensional ℂ M] (hU : E8Unitary M)
    (χ : Module.Dual ℂ H) {m : M} (hm : m ∈ genWeightSpace M χ)
    (i : E8Complex.simpleBase.support) :
    ⁅(E8HighestWeight.e8Basis.h' i : L), m⁆ = χ (E8HighestWeight.e8Basis.h' i) • m := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hspace : genWeightSpace M χ ≠ ⊥ := by
    intro hbot
    have : m ∈ (⊥ : LieSubmodule ℂ H M) := hbot ▸ hm
    exact hm0 (LieSubmodule.mem_bot m |>.mp this)
  let w : Weight ℂ H M := ⟨χ, hspace⟩
  obtain ⟨z, hz⟩ :=
    Submission.IntegralWeights.weight_apply_h'_eq_int
      (M := M) E8HighestWeight.e8Basis w i
  change χ (E8HighestWeight.e8Basis.h' i) = (z : ℂ) at hz
  let T : Module.End ℂ M :=
    LieModule.toEnd ℂ L M (E8HighestWeight.e8Basis.h' i : L)
  let S : Module.End ℂ M := T - χ (E8HighestWeight.e8Basis.h' i) • 1
  obtain ⟨n, hn⟩ :=
    (LieModule.mem_genWeightSpace M χ m).mp hm
      (E8HighestWeight.e8Basis.h' i)
  have hS : ∀ x y, inner ℂ (S x) y = inner ℂ x (S y) := by
    intro x y
    simp only [S, T, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, LieModule.toEnd_apply_apply]
    rw [simpleCartan_symmetric hU]
    have hzstar : (starRingEnd ℂ) (χ (E8HighestWeight.e8Basis.h' i)) =
        χ (E8HighestWeight.e8Basis.h' i) := by
      rw [hz]
      simp
    rw [hzstar]
  have hzero : S m = 0 := symmetric_pow_apply_zero S hS n hn
  change T m - χ (E8HighestWeight.e8Basis.h' i) • m = 0 at hzero
  exact sub_eq_zero.mp hzero

end

end Submission.E8UnitaryWeights
