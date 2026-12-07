import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Dyadic

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open scoped BigOperators
open Submission.Lib.BR3TwoSided (Configuration Lower Upper)

/-- Both centered populations bound the total incidence count by a fixed polynomial,
so the same cutoff bounds every dyadic bush class. -/
theorem incidence_card_lt_power {ρ ε s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hρ : 0 < ρ) (hρsmall : ρ < 1 / 100)
    (hs2 : s ≤ 2) (hd2 : d ≤ 2) (hε : ε ≤ 1 / 2)
    (hC : Configuration ρ ε s d P m T) (hLP : Lower ρ ε d P)
    (hLT : ∀ x ∈ P, Lower ρ ε s (T x)) :
    ((P.card * m : ℕ) : ℝ) < ρ ^ (-8 : ℝ) := by
  have hρ1 : ρ ≤ 1 := by linarith
  have hPbound := (Submission.Lib.BR3TwoSided.population_bounds hρ hρ1 hC.1
    hC.2.2.1 hC.2.2.2.1 hLP).2
  obtain ⟨x, hx⟩ := hC.1
  have hrow := hC.2.2.2.2.2 x hx
  have hTne : (T x).Nonempty := Finset.card_pos.mp (by
    rw [hrow.1]
    exact hC.2.2.2.2.1)
  have hmBound := (Submission.Lib.BR3TwoSided.population_bounds hρ hρ1 hTne
    hrow.2.2.1 hrow.2.2.2.1 (hLT x hx)).2
  rw [hrow.1] at hmBound
  have hproduct : (P.card : ℝ) * m ≤ 10000 * ρ ^ (-5 : ℝ) := by
    calc
      _ ≤ (100 * ρ ^ (-d - ε)) * (100 * ρ ^ (-s - ε)) :=
        mul_le_mul hPbound hmBound (Nat.cast_nonneg _) (by positivity)
      _ = 10000 * ρ ^ (-(d + s + 2 * ε)) := by
        rw [show -(d + s + 2 * ε) = (-d - ε) + (-s - ε) by ring, Real.rpow_add hρ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (by norm_num)
  have hsmall : 10000 * ρ ^ (3 : ℕ) < 1 := by
    have hh : ρ ^ (3 : ℕ) < (1 / 100 : ℝ) ^ (3 : ℕ) := by gcongr
    nlinarith
  have hstrict : 10000 * ρ ^ (-5 : ℝ) < ρ ^ (-8 : ℝ) := by
    have hp : 0 < ρ ^ (8 : ℝ) := Real.rpow_pos_of_pos hρ _
    have hh := mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hρ (-8 : ℝ))
    have hpower : ρ ^ (3 : ℕ) * ρ ^ (-8 : ℝ) = ρ ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hρ]
      norm_num
    simpa only [mul_assoc, hpower, one_mul] using hh
  simpa only [Nat.cast_mul] using hproduct.trans_lt hstrict

/-- The occupied-cell bound uses source lower balls, with no lower bound imposed
on the population of an individual floor cell. -/
theorem occupied_cells_bound {ρ ε d a : ℝ} {P : Finset Plane}
    (hρ : 0 < ρ) (hρa : ρ ≤ a) (ha1 : a ≤ 1)
    (hP : P.Nonempty) (hL : Lower ρ ε d P) :
    ((P.image (Submission.Lib.BR3TwoSided.cells a)).card : ℝ) ≤
      9 * ρ ^ (-ε) * a ^ (-d) := by
  have ha : 0 < a := hρ.trans_le hρa
  have hh := hL.occupied_cells hP hρ hρa ha1
  have hp : 0 < ρ ^ ε * a ^ d := by positivity
  have hcancel : (ρ ^ (-ε) * a ^ (-d)) * (ρ ^ ε * a ^ d) = 1 := by
    calc
      _ = (ρ ^ (-ε) * ρ ^ ε) * (a ^ (-d) * a ^ d) := by ring
      _ = 1 := by rw [← Real.rpow_add hρ, ← Real.rpow_add ha]; simp
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ ≤ 9 := hh
    _ = (9 * ρ ^ (-ε) * a ^ (-d)) * (ρ ^ ε * a ^ d) := by
      rw [show (9 * ρ ^ (-ε) * a ^ (-d)) * (ρ ^ ε * a ^ d) =
        9 * ((ρ ^ (-ε) * a ^ (-d)) * (ρ ^ ε * a ^ d)) by ring, hcancel]
      ring

/-- Source lower balls control the total point mass of sparse original cells,
without asserting a lower population for any individual original cell. -/
theorem small_cells_population_le {ρ ε d a θ : ℝ} {P : Finset Plane}
    (hρ : 0 < ρ) (hρa : ρ ≤ a) (ha1 : a ≤ 1) (hθ : 0 ≤ θ)
    (hP : P.Nonempty) (hL : Lower ρ ε d P) :
    (∑ c ∈ (P.image (Submission.Lib.BR3TwoSided.cells a)).filter
        (fun c => ((P.filter (fun x => Submission.Lib.BR3TwoSided.cells a x = c)).card : ℝ) < θ),
      ((P.filter (fun x => Submission.Lib.BR3TwoSided.cells a x = c)).card : ℝ)) ≤
        (9 * ρ ^ (-ε) * a ^ (-d)) * θ := by
  classical
  let cells := P.image (Submission.Lib.BR3TwoSided.cells a)
  let pop := fun c => ((P.filter (fun x => Submission.Lib.BR3TwoSided.cells a x = c)).card : ℝ)
  calc
    _ ≤ ∑ _c ∈ cells.filter (fun c => pop c < θ), θ :=
      Finset.sum_le_sum (fun c hc => (Finset.mem_filter.mp hc).2.le)
    _ = ((cells.filter (fun c => pop c < θ)).card : ℝ) * θ := by simp
    _ ≤ (cells.card : ℝ) * θ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hθ
    _ ≤ _ := mul_le_mul_of_nonneg_right (occupied_cells_bound hρ hρa ha1 hP hL) hθ

/-- The concrete sparse-cell budget needed by the spread-bush selection. -/
theorem small_cells_population_sixth {ρ ε d a : ℝ} {P : Finset Plane}
    (hρ : 0 < ρ) (hρa : ρ ≤ a) (ha1 : a ≤ 1)
    (hP : P.Nonempty) (hL : Lower ρ ε d P) :
    (∑ c ∈ (P.image (Submission.Lib.BR3TwoSided.cells a)).filter
        (fun c => ((P.filter (fun x => Submission.Lib.BR3TwoSided.cells a x = c)).card : ℝ) <
          ρ ^ ε * a ^ d * P.card / 54),
      ((P.filter (fun x => Submission.Lib.BR3TwoSided.cells a x = c)).card : ℝ)) ≤
        (P.card : ℝ) / 6 := by
  have ha : 0 < a := hρ.trans_le hρa
  refine (small_cells_population_le hρ hρa ha1 (by positivity) hP hL).trans_eq ?_
  calc
    (9 * ρ ^ (-ε) * a ^ (-d)) * (ρ ^ ε * a ^ d * P.card / 54) =
        (1 / 6 : ℝ) * (ρ ^ (-ε) * ρ ^ ε) * (a ^ (-d) * a ^ d) * P.card := by ring
    _ = (P.card : ℝ) / 6 := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add ha]
      simp only [neg_add_cancel, Real.rpow_zero, mul_one]
      ring

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
