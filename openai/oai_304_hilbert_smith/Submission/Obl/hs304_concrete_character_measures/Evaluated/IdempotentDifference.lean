import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated.Algebra

variable {R : Type*} [Ring R]

/-- Nilpotence of the two off-diagonal errors controls the difference of
idempotents, without any assumption about an involution. -/
theorem idempotents_sub_isNilpotent_of_cross (q r : R)
    (hq : q * q = q) (hr : r * r = r)
    (hx : IsNilpotent (q * r - r)) (hy : IsNilpotent (r * q - q)) :
    IsNilpotent (q - r) := by
  let x := q * r - r
  let y := r * q - q
  have hyq : y * q = y := by
    simp only [y, sub_mul, mul_assoc, hq]
  have hqx : (1 - q) * x = x := by
    dsimp only [x]
    rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, ← mul_assoc, hq]
    noncomm_ring
  have hyPow (n : ℕ) : (q * y)^(n + 1) = q * y^(n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpower : y^(n + 1) * q = y^(n + 1) := by
        rw [pow_succ, mul_assoc, hyq]
      calc
        _ = (q * y^(n + 1)) * (q * y) := by rw [pow_succ _ (n + 1), ih]
        _ = q * (y^(n + 1) * q) * y := by noncomm_ring
        _ = q * (y^(n + 1) * y) := by rw [hpower, mul_assoc]
        _ = _ := congrArg (fun z => q * z) (pow_succ y (n + 1)).symm
  have hxPow (n : ℕ) : (x * (1 - q))^(n + 1) = x^(n + 1) * (1 - q) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = (x^(n + 1) * (1 - q)) * (x * (1 - q)) := by rw [pow_succ _ (n + 1), ih]
        _ = x^(n + 1) * ((1 - q) * x) * (1 - q) := by noncomm_ring
        _ = (x^(n + 1) * x) * (1 - q) := by rw [hqx]
        _ = _ := congrArg (fun z => z * (1 - q)) (pow_succ x (n + 1)).symm
  have hyNil : IsNilpotent (q * y) := by
    obtain ⟨n, hn⟩ := hy
    refine ⟨n + 1, ?_⟩
    rw [hyPow, pow_succ, hn, zero_mul, mul_zero]
  have hxNil : IsNilpotent (x * (1 - q)) := by
    obtain ⟨n, hn⟩ := hx
    refine ⟨n + 1, ?_⟩
    rw [hxPow, pow_succ, hn, zero_mul, zero_mul]
  let a := -(q * y)
  let b := -(x * (1 - q))
  have hab : a * b = 0 := by
    dsimp only [a, b, x, y]
    simp only [neg_mul_neg, mul_sub, sub_mul]
    simp only [mul_assoc, ← mul_assoc q q, hq]
    noncomm_ring
  have hba : b * a = 0 := by
    dsimp only [a, b]
    rw [neg_mul_neg]
    calc
      _ = x * ((1 - q) * q) * y := by noncomm_ring
      _ = 0 := by
        have hz : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq, sub_self]
        rw [hz, mul_zero, zero_mul]
  have hs : (q - r)^2 = a + b := by
    dsimp only [a, b, x, y]
    simp only [pow_two, sub_mul, mul_sub, hq, hr, mul_one]
    noncomm_ring
  have hn : IsNilpotent ((q - r)^2) := by
    rw [hs]
    exact (show Commute a b from hab.trans hba.symm).isNilpotent_add hyNil.neg hxNil.neg
  obtain ⟨n, hn⟩ := hn
  exact ⟨2 * n, by rw [pow_mul, hn]⟩

end Submission.Obl.hs304_concrete_character_measures.Evaluated.Algebra
