import Submission.Obl.Quartic__randomized_totalization.Inputs

set_option autoImplicit false

namespace Submission.Obl.Quartic__randomized_totalization

open Finset

variable {m r b N S : ℕ}

theorem sum_flag_visits_le (xs : List (BitIndex m r b N S)) :
    (∑ i : Fin m, ∑ j : Fin m, indicator (flag i j ∈ xs)) ≤ xs.length := by
  classical
  have he : (Finset.univ.filter fun q : BitIndex m r b N S => q ∈ xs) = xs.toFinset := by
    ext q
    simp
  have ha : (∑ q : BitIndex m r b N S, indicator (q ∈ xs)) ≤ xs.length := by
    simp only [indicator, Finset.sum_boole, he]
    exact_mod_cast xs.toFinset_card_le
  rw [Fintype.sum_sum_type] at ha
  have hb : 0 ≤ ∑ q : (Fin m × Fin r × Fin N) ⊕
      (Fin m × (Fin r → Bool) × ((Fin m × Fin b) ⊕ (Fin r × Fin S))),
      indicator (Sum.inr q ∈ xs) := Finset.sum_nonneg fun _ _ => indicator_nonneg _
  have hc := (le_add_of_nonneg_right hb).trans ha
  simpa only [Fintype.sum_prod_type] using hc

/-- A hidden zero in a uniformly chosen column is hit with probability at most 2G/m². -/
theorem zero_hit_bound [Nonempty (Fin m)]
    (T : Tree (BitIndex m r b N S) Bool) (A : Fin m → Fin r → Fin N → Bool) :
    (Law.pi (fun _ : Fin m => Law.uniform (Fin m))).expect
      (fun Z => (Law.uniform (Fin m)).expect
        (fun i => indicator (flag i (Z i) ∈ T.trace (dummy Z A)))) ≤
      2 * (T.depth : ℝ) / (m : ℝ) ^ 2 := by
  classical
  let ν := Law.uniform (Fin m)
  let ρ := Law.pi (fun _ : Fin m => ν)
  have hm : (0 : ℝ) < m := by
    have hn : 0 < m := by simpa using (Fintype.card_pos (α := Fin m))
    exact_mod_cast hn
  have hi (i : Fin m) :
      ρ.expect (fun Z => indicator (flag i (Z i) ∈ T.trace (dummy Z A))) ≤
      2 * ρ.expect (fun Z => ν.expect (fun j => indicator (flag i j ∈ T.trace (dummy Z A)))) := by
    have hp (Z : Fin m → Fin m) (j : Fin m) :
        indicator (flag i (Z i) ∈ T.trace (dummy Z A)) ≤
          indicator (flag i j ∈ T.trace (dummy Z A)) +
            indicator (flag i (Z i) ∈ T.trace (dummy (Function.update Z i j) A)) := by
      calc
        _ ≤ indicator (flag i j ∈ T.trace (dummy Z A) ∨
              flag i (Z i) ∈ T.trace (dummy (Function.update Z i j) A)) :=
          indicator_mono (fun h => T.mem_trace_or _ _ _ _ h
            (fun q h1 h2 => dummy_resample_agree Z A i j q h1 h2))
        _ ≤ _ := indicator_or_le _ _
    have hx := ρ.expect_mono (fun Z => ν.expect_mono (hp Z))
    simp only [Law.expect_const, Law.expect_add] at hx
    have he := Law.expect_exchange (fun _ : Fin m => ν) i
      (fun Z j => indicator (flag i j ∈ T.trace (dummy Z A)))
    change ρ.expect (fun Z => ν.expect (fun j => indicator (flag i j ∈ T.trace (dummy Z A)))) =
      ρ.expect (fun Z => ν.expect
        (fun j => indicator (flag i (Z i) ∈ T.trace (dummy (Function.update Z i j) A)))) at he
    rw [← he] at hx
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  have hv : ρ.expect (fun Z => ∑ i : Fin m, ∑ j : Fin m,
      indicator (flag i j ∈ T.trace (dummy Z A))) ≤ T.depth := by
    apply ρ.expect_le_const
    intro Z
    exact (sum_flag_visits_le (T.trace (dummy Z A))).trans
      (by exact_mod_cast T.trace_length_le (dummy Z A))
  have he1 : ρ.expect (fun Z => ν.expect
      (fun i => indicator (flag i (Z i) ∈ T.trace (dummy Z A)))) =
      (∑ i : Fin m, ρ.expect (fun Z => indicator (flag i (Z i) ∈ T.trace (dummy Z A)))) / m := by
    simp only [ν, Law.expect_uniform, Fintype.card_fin, div_eq_mul_inv]
    simp_rw [mul_comm _ (m : ℝ)⁻¹]
    rw [Law.expect_mul, Law.expect_sum]
  have he2 : (∑ i : Fin m, ρ.expect (fun Z => ν.expect
      (fun j => indicator (flag i j ∈ T.trace (dummy Z A))))) =
      ρ.expect (fun Z => ∑ i : Fin m, ∑ j : Fin m,
        indicator (flag i j ∈ T.trace (dummy Z A))) / m := by
    simp only [ν, Law.expect_uniform, Fintype.card_fin, div_eq_mul_inv]
    simp_rw [mul_comm _ (m : ℝ)⁻¹, Law.expect_mul, Law.expect_sum]
    rw [← Finset.mul_sum]
  change ρ.expect (fun Z => ν.expect
    (fun i => indicator (flag i (Z i) ∈ T.trace (dummy Z A)))) ≤ _
  rw [he1]
  rw [← Finset.mul_sum, he2] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hm.le
  have hv' := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hv hm.le) (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ (2 * (ρ.expect (fun Z => ∑ i : Fin m, ∑ j : Fin m,
      indicator (flag i j ∈ T.trace (dummy Z A))) / m)) / m := hdiv
    _ ≤ (2 * ((T.depth : ℝ) / m)) / m := div_le_div_of_nonneg_right hv' hm.le
    _ = _ := by ring

end Submission.Obl.Quartic__randomized_totalization
