import Submission.Obl.br3_ren_wang.WeightedTreeSelection
import Submission.Obl.br3_rw_regularize.Grid
import Submission.Obl.br3_rw_regularize.Scales
import Submission.Obl.br3_discrete_high_low.Packing
import Submission.Obl.br3_weighted_coefficients_of_unit_populations.CoefficientScales
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.WeightedTreeSelection

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open scoped Classical

/-- Weighted point regularization with a prescribed small power
domination bound. The block length and cutoff precede the scale and
the entire weighted point set. No point lower law is assumed. -/
theorem exists_weighted_point_regularization {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧
      ∀ δ : ℝ, 0 < δ → δ < D → ∃ n : ℕ,
        1 / (2 : ℝ) ^ (J * n) ≤ δ / 4 ∧
        δ / 4 < 1 / (2 : ℝ) ^ (J * (n - 1)) ∧
        ∀ (P : Finset Plane) (w : Plane → ℝ), P.Nonempty →
          (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
          (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y) →
          (∀ x ∈ P, 0 ≤ w x) → (∑ x ∈ P, w x) = 1 →
          ∃ Q : Finset Plane, Q ⊆ P ∧ Q.Nonempty ∧
            (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
              (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
                (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card) ∧
            (∀ x ∈ Q, 1 / (Q.card : ℝ) ≤ δ ^ (-ε) * w x) := by
  obtain ⟨J, hJ, D₀, hD₀, hscale⟩ :=
    Submission.Obl.br3_rw_regularize.exists_regularization_scales (ε / 2) (by positivity)
  obtain ⟨C, hC, hcutoff⟩ :=
    Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients.exists_dyadic_cutoff_constant
      4 (ε / 4) (by norm_num) (by positivity)
  obtain ⟨D₁, hD₁, hsmall⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (t := ε / 4) (C := 4 * C) (by positivity) (by positivity)
  refine ⟨J, hJ, min (1 / 100) (min D₀ D₁), by positivity, ?_⟩
  intro δ hδ hδD
  have hδ100 : δ ≤ 1 / 100 := (hδD.trans_le (min_le_left _ _)).le
  have hδ1 : δ ≤ 1 := by linarith
  have hδD₀ : δ < D₀ := hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδD₁ : δ < D₁ := hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨n, hlo, hhi, htreeBudget⟩ := hscale δ hδ hδD₀
  have hinvpow (t : ℝ) : (1 / δ) ^ t = δ ^ (-t) := by
    rw [one_div, ← Real.rpow_neg_one δ, ← Real.rpow_mul hδ.le]
    congr 1
    ring
  obtain ⟨L, _, hLcut, hLsize⟩ := hcutoff (1 / δ)
    ((le_div_iff₀ hδ).mpr (by linarith : 2 * δ ≤ 1))
  rw [hinvpow, neg_neg] at hLcut
  norm_num only [Real.rpow_ofNat] at hLcut
  rw [hinvpow] at hLsize
  have hcancel (t : ℝ) : δ ^ t * δ ^ (-t) = 1 := by
    rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
  have hCbound : 4 * C ≤ δ ^ (-(ε / 4)) := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hδ (ε / 4))
    rw [hcancel]
    simpa only [mul_comm] using hsmall δ hδ hδD₁
  have hLbound : 4 * ((L + 1 : ℕ) : ℝ) ≤ δ ^ (-(ε / 2)) := by
    have hLsquare : ((L + 1 : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by
      push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) L]
    calc
      _ ≤ 4 * (((L : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left hLsquare (by norm_num)
      _ ≤ (4 * C) * δ ^ (-(ε / 4)) := by linarith only [hLsize]
      _ ≤ δ ^ (-(ε / 4)) * δ ^ (-(ε / 4)) :=
        mul_le_mul_of_nonneg_right hCbound (by positivity)
      _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring
  have hbase : (2 * (2 * J + 1) : ℝ) ≤ 2 * (2 * J + 1 : ℝ) ^ 2 := by
    have hJ0 := Nat.cast_nonneg (α := ℝ) J
    nlinarith only [hJ0, sq_nonneg (2 * (J : ℝ) + 1)]
  have htreeSmall : δ ^ (ε / 2) * (9 * (2 * (2 * J + 1)) ^ n : ℕ) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbase n)
      (show 0 ≤ δ ^ (ε / 2) * 9 by positivity)
    push_cast at htreeBudget ⊢
    nlinarith only [hh, htreeBudget]
  have htreeBound : ((9 * (2 * (2 * J + 1)) ^ n : ℕ) : ℝ) ≤ δ ^ (-(ε / 2)) := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hδ (ε / 2))
    rw [hcancel]
    exact htreeSmall
  have hcoef : 4 * ((L + 1 : ℕ) : ℝ) * (9 * (2 * (2 * J + 1)) ^ n : ℕ) ≤ δ ^ (-ε) := by
    calc
      _ ≤ δ ^ (-(ε / 2)) * δ ^ (-(ε / 2)) :=
        mul_le_mul hLbound htreeBound (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring
  refine ⟨n, hlo, hhi, ?_⟩
  intro P w hP hbox hsep hw hmass
  have hpacking : (P.card : ℝ) * δ ^ 2 ≤ 100 := by
    have hr := Submission.Obl.br3_discrete_high_low.separated_rectangle_card hδ
      (a := -1) (b := 1) (c := -1) (d := 1) (by norm_num) (by norm_num) P hsep
      (fun x hx => ⟨(abs_le.mp (hbox x hx).1).1, (abs_le.mp (hbox x hx).1).2,
        (abs_le.mp (hbox x hx).2).1, (abs_le.mp (hbox x hx).2).2⟩)
    have hh := mul_le_mul_of_nonneg_right hr (sq_nonneg δ)
    have heq : (4 * (1 - -1) / δ + 2) * (4 * (1 - -1) / δ + 2) * δ ^ 2 =
        (8 + 2 * δ) ^ 2 := by field_simp; ring
    have hp := sq_nonneg (1 - δ)
    nlinarith only [hh, heq, hδ.le, hδ1]
  have hcut : (P.card : ℝ) / (2 : ℝ) ^ L ≤ 1 / 2 := by
    calc
      _ = (P.card : ℝ) * (1 / (2 : ℝ) ^ L) := by ring
      _ ≤ (P.card : ℝ) * δ ^ 4 := mul_le_mul_of_nonneg_left hLcut (Nat.cast_nonneg _)
      _ = ((P.card : ℝ) * δ ^ 2) * δ ^ 2 := by ring
      _ ≤ 100 * δ ^ 2 := mul_le_mul_of_nonneg_right hpacking (sq_nonneg δ)
      _ ≤ 1 / 2 := by nlinarith only [hδ.le, hδ100, sq_nonneg δ]
  obtain ⟨Q, hQP, hQ, hreg, hdom⟩ := exists_regular_uniform_law P w (blockGrid J)
    (2 * J) n 9 L hP hw hmass
    (Submission.Obl.br3_rw_regularize.blockGrid_tree_conditions J n δ hδ hlo P hbox hsep) hcut
  refine ⟨Q, hQP, hQ, hreg, ?_⟩
  intro x hx
  exact (hdom x hx).trans (mul_le_mul_of_nonneg_right hcoef (hw x (hQP hx)))

end Submission.Obl.br3_ren_wang.WeightedTreeSelection
