-- Adapted from: here:o017
import Submission.Lib.CuspDiskDescent.CuspParameter
import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.RingTheory.PowerSeries.Evaluation
namespace Submission.Lib.CuspDiskDescent
open AlgebraicGeometry CategoryTheory IsLocalRing PowerSeries Submission.Lib.ModularCuspChart
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
/-- Inclusion of the rational localization at five in its completion. -/
noncomputable def toFiveAdic : BaseRing →+* ℤ_[5] :=
  ((Rat.castHom ℚ_[5]).comp (Rat.padicValuation 5).valuationSubring.subtype).codRestrict
    (PadicInt.subring 5) fun a => (Padic.norm_rat_le_one_iff_padicValuation_le_one 5).mpr a.2
theorem toFiveAdic_injective : Function.Injective toFiveAdic := by
  intro a b h
  apply Subtype.ext
  exact (Rat.cast_injective (α := ℚ_[5])) (congrArg ((↑) : ℤ_[5] → ℚ_[5]) h)
theorem padic_linearTopology (p : ℕ) [hp : Fact p.Prime] : IsLinearTopology ℤ_[p] ℤ_[p] := by
  have h (n : ℕ) : (↑(Ideal.span {(p : ℤ_[p]) ^ n}) : Set ℤ_[p]) =
      Metric.closedBall 0 ((p : ℝ)⁻¹ ^ n) := by
    ext x
    rw [SetLike.mem_coe, ← PadicInt.norm_le_pow_iff_mem_span_pow, Metric.mem_closedBall,
      dist_zero_right]
    simp
  apply IsLinearTopology.mk_of_hasBasis ℤ_[p] (s := fun n : ℕ => Ideal.span {(p : ℤ_[p]) ^ n})
    (p := fun _ => True)
  simp_rw [h]
  exact Metric.nhds_basis_closedBall_pow (inv_pos.mpr (by exact_mod_cast hp.out.pos))
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
local instance : IsLinearTopology ℤ_[5] ℤ_[5] := padic_linearTopology 5
end Submission.Lib.CuspDiskDescent
