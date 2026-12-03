import Submission.Obl.Quartic__forrelation_easy.QuantumCompiler

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace Submission.Obl.Quartic__forrelation_easy

open scoped BigOperators Matrix

noncomputable section

/-- The binary coordinates of a bounded natural number. -/
def finBits (d : ℕ) (p : Fin (2 ^ d)) : Fin d → Bool := fun b => p.val.testBit b.val

theorem finBits_injective (d : ℕ) : Function.Injective (finBits d) := by
  intro p q h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < d
  · exact congrFun h ⟨b, hb⟩
  · have hd : d ≤ b := by omega
    have hp : p.val < 2 ^ b := lt_of_lt_of_le p.isLt
      (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd)
    have hq : q.val < 2 ^ b := lt_of_lt_of_le q.isLt
      (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd)
    rw [Nat.testBit_lt_two_pow hp, Nat.testBit_lt_two_pow hq]

/-- Binary coordinates give exactly all bit strings of the prescribed length. -/
def finBitsEquiv (d : ℕ) : Fin (2 ^ d) ≃ (Fin d → Bool) :=
  Equiv.ofBijective (finBits d)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨finBits_injective d, by simp⟩)

@[simp] theorem finBitsEquiv_apply (d : ℕ) (p : Fin (2 ^ d)) (b : Fin d) :
    finBitsEquiv d p b = p.val.testBit b.val := rfl

/-- A tensor product over an arbitrary finite family of registers. -/
def piUnitary {K : Type*} [Fintype K] [DecidableEq K]
    {D : K → Type*} [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)]
    (U : ∀ k, Matrix.unitaryGroup (D k) ℂ) : Matrix.unitaryGroup (∀ k, D k) ℂ :=
  ⟨Matrix.of (fun a b => ∏ k, U k (a k) (b k)), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext a b
    change (∑ c : ∀ k, D k, (∏ k, U k (a k) (c k)) * star (∏ k, U k (b k) (c k))) = _
    simp_rw [star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun k (c : D k) =>
      U k (a k) c * star (U k (b k) c))]
    have hu (k : K) : (∑ c, U k (a k) c * star (U k (b k) c)) =
        if a k = b k then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] using
        congrArg (fun M : Matrix (D k) (D k) ℂ => M (a k) (b k)) (U k).property.2
    simp_rw [hu]
    by_cases hab : a = b
    · subst b
      simp
    · rw [Matrix.one_apply_ne hab]
      obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
        simpa only [not_forall, funext_iff] using hab
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)⟩

/-- Walsh on a register represented as individual bits. -/
def walshBits (d : ℕ) : Matrix.unitaryGroup (Fin d → Bool) ℂ :=
  piUnitary (fun _ => bitHadamard)

@[simp] theorem walshBits_apply (d : ℕ) (a b : Fin d → Bool) :
    walshBits d a b = (Real.sqrt 2 : ℂ)⁻¹ ^ d * ∏ j, bitSign (a j && b j) := by
  simp [walshBits, piUnitary, bitHadamard, Finset.prod_mul_distrib]

private theorem four_pow_eq_two_pow (t : ℕ) : 4 ^ t = 2 ^ (2 * t) := by
  rw [pow_mul]
  norm_num

/-- The prescribed integer addresses and their `2t` binary coordinates. -/
def forrelationBits (t : ℕ) : Fin (4 ^ t) ≃ (Fin (2 * t) → Bool) :=
  (finCongr (four_pow_eq_two_pow t)).trans (finBitsEquiv (2 * t))

@[simp] theorem forrelationBits_apply (t : ℕ) (p : Fin (4 ^ t)) (b : Fin (2 * t)) :
    forrelationBits t p b = p.val.testBit b.val := rfl

/-- The normalized Walsh matrix, with the exact address convention in the frozen statement. -/
def walsh (t : ℕ) : Matrix.unitaryGroup (Fin (4 ^ t)) ℂ :=
  relabelUnitary (forrelationBits t).symm (walshBits (2 * t))

@[simp] theorem walsh_apply (t : ℕ) (p q : Fin (4 ^ t)) :
    walsh t p q = (∏ b : Fin (2 * t),
      bitSign (p.val.testBit b.val && q.val.testBit b.val)) / (2 : ℂ) ^ t := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [walsh, relabelUnitary_apply, Equiv.symm_symm, walshBits_apply,
    forrelationBits_apply]
  rw [inv_pow, pow_mul, hs]
  ring

@[simp] theorem walsh_symmetric (t : ℕ) (p q : Fin (4 ^ t)) :
    walsh t p q = walsh t q p := by
  simp [walsh_apply, Bool.and_comm]

/-- Preparing the all-zero address gives the normalized uniform state. -/
@[simp] theorem walsh_prepare (t : ℕ) :
    Matrix.mulVec (walsh t : Matrix (Fin (4 ^ t)) (Fin (4 ^ t)) ℂ)
      (Pi.single ⟨0, by positivity⟩ 1) = fun _ => (2 : ℂ)⁻¹ ^ t := by
  ext p
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, walsh_apply]

end

end Submission.Obl.Quartic__forrelation_easy
