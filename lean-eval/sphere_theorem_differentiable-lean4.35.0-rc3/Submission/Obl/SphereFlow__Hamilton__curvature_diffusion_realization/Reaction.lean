import Mathlib

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

open Finset

variable {ι : Type*} [Fintype ι]

abbrev CurvatureArray (ι : Type*) := ι → ι → ι → ι → ℝ

/-- The Hamilton quadratic reaction, in the sign convention of the frozen theorem. -/
def reaction (R : CurvatureArray ι) : CurvatureArray ι :=
  fun i j k l => ∑ p, ∑ q,
    (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)

/-- Contraction in the first and third slots. -/
def ricciArray (R : CurvatureArray ι) (i j : ι) : ℝ := ∑ p, R p i p j

variable (R : CurvatureArray ι)
  (hfirst : ∀ i j k l, R i j k l = -R j i k l)
  (hpair : ∀ i j k l, R i j k l = R k l i j)
  (hcyc : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)

include hfirst hpair in
lemma array_last_skew (i j k l : ι) : R i j k l = -R i j l k := by
  rw [hpair i j k l, hfirst k l i j, hpair l k i j]

include hfirst hpair hcyc in
/-- The Bianchi difference that produces the square of the curvature operator. -/
lemma array_bianchi_difference (p i q j : ι) :
    R p i q j - R p j q i = R i j p q := by
  have h := hcyc p i q j
  rw [hpair i q p j, array_last_skew R hfirst hpair p j i q,
    hfirst q p i j, hpair p q i j] at h
  linarith

include hfirst hpair hcyc in
/-- The six non-Ricci terms from commuting two covariant derivatives are exactly
Hamilton's reaction. This fixes both the sign and the factors of two. -/
theorem reaction_eq_commutator (i j k l : ι) :
    reaction R i j k l = ∑ p, ∑ q,
      (R p i q j * R p q k l + R p i q k * R p j q l + R p i q l * R p j k q
       - R p j q i * R p q k l - R p j q k * R p i q l - R p j q l * R p i k q) := by
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  have hd := array_bianchi_difference R hfirst hpair hcyc p i q j
  have h₁ : R p i q k = R i p k q := by
    rw [hfirst p i q k, array_last_skew R hfirst hpair i p q k, neg_neg]
  have h₂ : R p j q l = R j p l q := by
    rw [hfirst p j q l, array_last_skew R hfirst hpair j p q l, neg_neg]
  have h₃ : R p i q l = R i p l q := by
    rw [hfirst p i q l, array_last_skew R hfirst hpair i p q l, neg_neg]
  have h₄ : R p j q k = R j p k q := by
    rw [hfirst p j q k, array_last_skew R hfirst hpair j p q k, neg_neg]
  rw [h₁, h₂, h₃, h₄, hfirst p j k q, hfirst p i k q, hpair p q k l]
  linear_combination -(R k l p q) * hd

include hfirst hpair hcyc in
/-- Adding the trace terms in the commutator supplies the two remaining Ricci
endomorphisms. The other two come from differentiating the metric. -/
theorem contracted_commutator (i j k l : ι) :
    (∑ p, ∑ q,
      (R p i q p * R q j k l + R p i q j * R p q k l +
       R p i q k * R p j q l + R p i q l * R p j k q -
       R p j q p * R q i k l - R p j q i * R p q k l -
       R p j q k * R p i q l - R p j q l * R p i k q)) =
    reaction R i j k l - ∑ q, ricciArray R i q * R q j k l
      - ∑ q, ricciArray R j q * R i q k l := by
  have hsplit : (∑ p, ∑ q,
      (R p i q p * R q j k l + R p i q j * R p q k l +
       R p i q k * R p j q l + R p i q l * R p j k q -
       R p j q p * R q i k l - R p j q i * R p q k l -
       R p j q k * R p i q l - R p j q l * R p i k q)) =
      (∑ p, ∑ q, (R p i q p * R q j k l - R p j q p * R q i k l)) +
      reaction R i j k l := by
    rw [reaction_eq_commutator R hfirst hpair hcyc]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    ring
  rw [hsplit, sum_comm]
  have htrace : ∀ q, (∑ p, (R p i q p * R q j k l - R p j q p * R q i k l)) =
      -ricciArray R i q * R q j k l - ricciArray R j q * R i q k l := by
    intro q
    simp only [ricciArray, sum_sub_distrib, ← sum_mul]
    have hi : ∑ p, R p i q p = -∑ p, R p i p q := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun p _ => array_last_skew R hfirst hpair p i q p
    have hj : ∑ p, R p j q p = -∑ p, R p j p q := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun p _ => array_last_skew R hfirst hpair p j q p
    rw [hi, hj, hfirst q i k l]
    ring
  simp_rw [htrace]
  simp only [sum_sub_distrib, neg_mul, sum_neg_distrib]
  ring

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
