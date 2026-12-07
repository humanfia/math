import Submission.Escalator.DeterminantFiveClassification
import Submission.Escalator.SevenAdicLeaves

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

def determinantSevenFForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 7]

def determinantSevenNForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -1, -1; -1, 2, 0; -1, 0, 3]

theorem evalQ_determinantSevenFForm (x : Fin 3 → ℤ) :
    evalQ determinantSevenFForm x = x 0 ^ 2 + x 1 ^ 2 + 7 * x 2 ^ 2 := by
  simp [determinantSevenFForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

theorem evalQ_determinantSevenNForm (x : Fin 3 → ℤ) :
    evalQ determinantSevenNForm x =
      2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 -
        2 * x 0 * x 1 - 2 * x 0 * x 2 := by
  simp [determinantSevenNForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

def DeterminantSevenClassification : Prop :=
  ∀ Q : Matrix (Fin 3) (Fin 3) ℤ, Q.PosDef → Q.det = 7 →
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        (gram Q change = sevenAdicTernaryForm ∨
          gram Q change = determinantSevenFForm ∨
          gram Q change = determinantSevenNForm)

set_option maxHeartbeats 2000000 in
private theorem zmod_eight_determinantSevenN_ne_one :
    ∀ x y z : ZMod 8,
      2 * x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 - 2 * x * y - 2 * x * z ≠ 1 := by
  intro x y z h
  have hcast : (((2 * (x.val : ℤ) ^ 2 + 2 * (y.val : ℤ) ^ 2 +
      3 * (z.val : ℤ) ^ 2 - 2 * x.val * y.val - 2 * x.val * z.val : ℤ)) :
      ZMod 8) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val x, ZMod.natCast_zmod_val y,
      ZMod.natCast_zmod_val z]
    exact h
  change (((2 * (x.val : ℤ) ^ 2 + 2 * (y.val : ℤ) ^ 2 +
      3 * (z.val : ℤ) ^ 2 - 2 * x.val * y.val - 2 * x.val * z.val : ℤ)) :
      ZMod 8) = ((1 : ℤ) : ZMod 8) at hcast
  rw [ZMod.intCast_eq_intCast_iff'] at hcast
  have hx := x.val_lt
  have hy := y.val_lt
  have hz := z.val_lt
  interval_cases x.val <;> interval_cases y.val <;> interval_cases z.val <;>
    norm_num at hcast

theorem determinantSevenNForm_not_represents_mod_eight_one (m : ℕ)
    (hm : m % 8 = 1) : ¬ Represents determinantSevenNForm (m : ℤ) := by
  rintro ⟨x, hx⟩
  rw [evalQ_determinantSevenNForm] at hx
  have hcast := congrArg (fun value : ℤ => (value : ZMod 8)) hx
  push_cast at hcast
  have hmcast : (m : ZMod 8) = 1 :=
    (ZMod.natCast_eq_natCast_iff' m 1 8).mpr (by simpa using hm)
  rw [hmcast] at hcast
  exact zmod_eight_determinantSevenN_ne_one _ _ _ hcast

theorem dicksonDeterminantSevenForm_posDef {a b r s c : ℤ}
    (ha : 0 < a) (hb : 0 < b)
    (hdet : a * (b * c - r ^ 2) - b * s ^ 2 = 7) :
    (dicksonDeterminantTenForm a b r s c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dicksonDeterminantTenForm]
  · intro x hx
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    simp [dicksonDeterminantTenForm]
    have hdot :
        x 0 * (a * x 0 + s * x 2) +
            x 1 * (b * x 1 + r * x 2) +
            x 2 * (s * x 0 + r * x 1 + c * x 2) =
          a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 +
            2 * r * x 1 * x 2 + 2 * s * x 0 * x 2 := by
      ring
    rw [hdot]
    have hidentity :
        a * b *
            (a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 +
              2 * r * x 1 * x 2 + 2 * s * x 0 * x 2) =
          b * (a * x 0 + s * x 2) ^ 2 +
            a * (b * x 1 + r * x 2) ^ 2 + 7 * x 2 ^ 2 := by
      rw [← hdet]
      ring
    by_cases hz : x 2 = 0
    · have hxy : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_cases hx0 : x 0 = 0
        · right
          intro hx1
          apply hx
          funext i
          fin_cases i <;> simp_all
        · exact Or.inl hx0
      rcases hxy with hx0 | hx1
      · have hx0sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        have hfirst : 0 < a * x 0 ^ 2 := mul_pos ha hx0sq
        have hsecond : 0 ≤ b * x 1 ^ 2 := mul_nonneg hb.le (sq_nonneg (x 1))
        simp [hz]
        nlinarith
      · have hx1sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        have hfirst : 0 ≤ a * x 0 ^ 2 := mul_nonneg ha.le (sq_nonneg (x 0))
        have hsecond : 0 < b * x 1 ^ 2 := mul_pos hb hx1sq
        simp [hz]
        nlinarith
    · have hzsq : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hz
      have hab : 0 < a * b := mul_pos ha hb
      have hrhs :
          0 < b * (a * x 0 + s * x 2) ^ 2 +
            a * (b * x 1 + r * x 2) ^ 2 + 7 * x 2 ^ 2 := by
        nlinarith [sq_nonneg (a * x 0 + s * x 2),
          sq_nonneg (b * x 1 + r * x 2)]
      have hproduct :
          0 < a * b *
            (a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 +
              2 * r * x 1 * x 2 + 2 * s * x 0 * x 2) := by
        rw [hidentity]
        exact hrhs
      nlinarith

structure DeterminantSevenWitness (n : ℕ) where
  beta : ℕ
  r : ℕ
  s : ℕ
  c : ℕ
  beta_prime : Nat.Prime beta
  beta_mod_eight : beta % 8 = 1
  determinant :
    (n : ℤ) * ((beta : ℤ) * c - (r : ℤ) ^ 2) - beta * (s : ℤ) ^ 2 = 7

def DeterminantSevenWitness.form {n : ℕ}
    (witness : DeterminantSevenWitness n) : Matrix (Fin 3) (Fin 3) ℤ :=
  dicksonDeterminantTenForm n witness.beta witness.r witness.s witness.c

theorem DeterminantSevenWitness.form_posDef {n : ℕ}
    (witness : DeterminantSevenWitness n) (hn : 0 < n) :
    witness.form.PosDef := by
  apply dicksonDeterminantSevenForm_posDef
  · exact_mod_cast hn
  · exact_mod_cast witness.beta_prime.pos
  · simpa using witness.determinant

theorem DeterminantSevenWitness.form_det {n : ℕ}
    (witness : DeterminantSevenWitness n) : witness.form.det = 7 := by
  rw [DeterminantSevenWitness.form, det_dicksonDeterminantTenForm]
  simpa using witness.determinant

theorem determinantSeven_genus_represents_of_witness
    (hclassification : DeterminantSevenClassification) {n : ℕ} (hn : 0 < n)
    (witness : DeterminantSevenWitness n) :
    Represents sevenAdicTernaryForm (n : ℤ) ∨
      Represents determinantSevenFForm (n : ℤ) := by
  obtain ⟨change, hchange, hcanonical | hcanonical | hcanonical⟩ :=
    hclassification witness.form (witness.form_posDef hn) witness.form_det
  · left
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_first
        n witness.beta witness.r witness.s witness.c)
  · right
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_first
        n witness.beta witness.r witness.s witness.c)
  · exfalso
    apply determinantSevenNForm_not_represents_mod_eight_one
      witness.beta witness.beta_mod_eight
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_second
        n witness.beta witness.r witness.s witness.c)

end Submission.Escalator
