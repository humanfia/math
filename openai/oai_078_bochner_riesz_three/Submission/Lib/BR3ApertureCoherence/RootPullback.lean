/-
Adapted from: here:o063
Stochastic root pullbacks through fixed doubled-rectangle covers.
Written in this workspace by x0237 using accepted root/finite entropy APIs.
-/

import Submission.Lib.BR3RootSupremum

namespace Submission.Lib.BR3ApertureCoherence

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum

/-- A stochastic root test may be pulled back through any transformation
whose column rectangles have a doubled old cover and a fixed weight gain.
The actual finite refinement costs only log16, independently of alphabets. -/
theorem rootObservation_score_le_of_doubled_pullback {n : ℕ} {ρ γ L L' h gain : ℝ}
    {μ : Fin n → ℝ} {V A₀ V' A₀' : Fin n → ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hμsum : (∑ i, μ i) = 1)
    (Hroot : RootBound ρ γ L μ V A₀ h) (O : RootObservation ρ γ L' μ V' A₀')
    (B A : Fin O.k → ℝ) (frame z₀ w₀ : Fin O.k → ℂ)
    (hshape : ∀ j, 0 ≤ B j ∧ B j ≤ A j ∧ A j ≤ L ∧ ‖frame j‖ = 1)
    (hweight_gain : ∀ j, apertureWeight γ (O.b j) (O.a j) + gain ≤ apertureWeight γ (B j) (A j))
    (hcompat : ∀ i j, 0 < O.q i j →
      InRectangle (V i) (z₀ j) (frame j) (2 * ρ ^ B j) (2 * ρ ^ A j) ∧
      InRectangle (A₀ i) (w₀ j) (frame j) (2 * ρ ^ B j) (2 * ρ ^ A j)) :
    O.score ≤ h - gain + Real.log 16 / Real.log (1 / ρ) := by
  classical
  have hframe (j) : ‖frame j‖ = 1 := (hshape j).2.2.2
  let shift (j : Fin O.k) (s : Bool × Bool) : ℂ :=
    Complex.mk (if s.1 then ρ ^ B j else -(ρ ^ B j))
      (if s.2 then ρ ^ A j else -(ρ ^ A j)) / frame j
  have hcover (i : Fin n) (j : Fin O.k) : ∃ s : (Bool × Bool) × (Bool × Bool),
      0 < O.q i j →
      InRectangle (V i) (z₀ j + shift j s.1) (frame j) (ρ ^ B j) (ρ ^ A j) ∧
      InRectangle (A₀ i) (w₀ j + shift j s.2) (frame j) (ρ ^ B j) (ρ ^ A j) := by
    by_cases hij : 0 < O.q i j
    · have hr0 : frame j ≠ 0 := by intro hz; have hh := hframe j; simp [hz] at hh
      obtain ⟨s, hs⟩ := rectangle_four_cover hr0 (hcompat i j hij).1
      obtain ⟨t, ht⟩ := rectangle_four_cover hr0 (hcompat i j hij).2
      exact ⟨(s, t), fun _ => ⟨hs, ht⟩⟩
    · exact ⟨((false, false), (false, false)), fun hh => (hij hh).elim⟩
  choose tag htag using hcover
  let q := refineTable O.q tag
  have hq := refineTable_nonneg O.q tag O.nonneg
  have hqrow (i : Fin n) : (∑ jk, q i jk) = μ i := by
    rw [sum_refineTable_row]
    exact O.row i
  have hqshape (jk : Fin O.k × ((Bool × Bool) × (Bool × Bool))) :
      0 ≤ B jk.1 ∧ B jk.1 ≤ A jk.1 ∧ A jk.1 ≤ L ∧ ‖frame jk.1‖ = 1 := hshape jk.1
  have hqcompat (i : Fin n) (jk : Fin O.k × ((Bool × Bool) × (Bool × Bool)))
      (hij : 0 < q i jk) :
      InRectangle (V i) (z₀ jk.1 + shift jk.1 jk.2.1) (frame jk.1) (ρ ^ B jk.1) (ρ ^ A jk.1) ∧
      InRectangle (A₀ i) (w₀ jk.1 + shift jk.1 jk.2.2) (frame jk.1) (ρ ^ B jk.1) (ρ ^ A jk.1) := by
    have heq : tag i jk.1 = jk.2 := by
      by_contra hn
      simp [q, refineTable, hn] at hij
    have hpij : 0 < O.q i jk.1 := by simpa [q, refineTable, heq] using hij
    simpa only [heq] using htag i jk.1 hpij
  have htest := Hroot.test q (fun jk => B jk.1) (fun jk => A jk.1)
    (fun jk => frame jk.1) (fun jk => z₀ jk.1 + shift jk.1 jk.2.1)
    (fun jk => w₀ jk.1 + shift jk.1 jk.2.2) hq hqrow hqshape hqcompat
  have hweight : (∑ i, ∑ jk, q i jk * apertureWeight γ (B jk.1) (A jk.1)) =
      ∑ i, ∑ j, O.q i j * apertureWeight γ (B j) (A j) := by
    simp [q, refineTable, Fintype.sum_prod_type, ite_mul]
  rw [hweight] at htest
  have hprob : (∑ i, ∑ j, O.q i j) = 1 := by simp_rw [O.row]; exact hμsum
  have hweights : (∑ i, ∑ j, O.q i j * apertureWeight γ (O.b j) (O.a j)) + gain ≤
      ∑ i, ∑ j, O.q i j * apertureWeight γ (B j) (A j) := by
    have hh := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hweight_gain j) (O.nonneg i j)))
    simpa only [mul_add, sum_add_distrib, ← sum_mul, hprob, one_mul] using hh
  have hinfo := tableInformation_refineTable_le O.q tag O.nonneg
  rw [hprob] at hinfo
  norm_num only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
    one_mul] at hinfo
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hdiv := div_le_div_of_nonneg_right hinfo hell.le
  rw [add_div] at hdiv
  rw [O.score_eq]
  change tableInformation q / Real.log (1 / ρ) ≤ _ at hdiv
  linarith only [htest, hweights, hdiv]

end Submission.Lib.BR3ApertureCoherence
