import Submission.Obl.br3_finite_gevrey_packet_frame.Interface
import Submission.Obl.br3_reference_modulation_exterior_square_tail.TailPacking

open Finset Set
open scoped BigOperators

namespace Submission.Obl.br3_finite_gevrey_packet_frame

open Submission.Obl.br3_restricted_root_packet_bounds

theorem norm_scaled_sub {s : ℝ} (hs : 0 < s) (v w : E2) :
    ‖s⁻¹ • v - s⁻¹ • w‖ = ‖v - w‖ / s := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  ring

/-- Bounded positions contain only finitely many sites of a colored separated family. -/
theorem finite_bounded_positions {ι : Type*} {J : ℕ} (V X : ι → E2) (col : ι → Fin J)
    {s S : ℝ} (hs : 0 < s) (hV : ∀ i, ‖V i‖ ≤ S)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) (D : ℝ) :
    Set.Finite {i | ‖X i‖ ≤ D} := by
  let tag (i : ι) := (col i, planeCell (s⁻¹ • V i), planeCell (s⁻¹ • X i))
  let target : Set (Fin J × (ℤ × ℤ) × (ℤ × ℤ)) :=
    Set.univ ×ˢ ((planeCells 0 (S / s) : Set (ℤ × ℤ)) ×ˢ
      (planeCells 0 (D / s) : Set (ℤ × ℤ)))
  have hfinite : target.Finite :=
    Set.finite_univ.prod ((planeCells 0 (S / s)).finite_toSet.prod
      (planeCells 0 (D / s)).finite_toSet)
  apply Set.Finite.of_injOn (f := tag) (t := target) ?_ ?_ hfinite
  · intro i hi
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · apply planeCell_mem
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      simpa only [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_right (hV i) (inv_nonneg.mpr hs.le)
    · apply planeCell_mem
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      simpa only [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr hs.le)
  · intro i hi j hj heq
    by_contra hij
    have hcol : col i = col j := congrArg Prod.fst heq
    have hcv : planeCell (s⁻¹ • V i) = planeCell (s⁻¹ • V j) :=
      congrArg (fun t => t.2.1) heq
    have hcx : planeCell (s⁻¹ • X i) = planeCell (s⁻¹ • X j) :=
      congrArg (fun t => t.2.2) heq
    have hcell {v w : E2} (h : planeCell v = planeCell w) : ‖v - w‖ < 1 := by
      apply norm_sub_lt_one_of_floor_eq
      intro k
      fin_cases k
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    have hv := hcell hcv
    have hx := hcell hcx
    rw [norm_scaled_sub hs, div_lt_one hs] at hv hx
    rcases hsep i j hij hcol with h | h <;> linarith

noncomputable def countConstant (S D : ℝ) (J : ℕ) : ℝ :=
  (1 + D) ^ 3 * (800 * (J : ℝ) * (8 * S + 2) ^ 2)

theorem countConstant_nonneg {S D : ℝ} (hD : 0 ≤ D) (J : ℕ) :
    0 ≤ countConstant S D J := by unfold countConstant; positivity

/-- The number of bounded sites is polynomial in the frequency, with exponent two. -/
theorem bounded_count {ι : Type*} (p : Finset ι) (V X : ι → E2)
    {J : ℕ} (col : ι → Fin J) {s S D lam : ℝ}
    (hlam : 2 ≤ lam) (hscale : s = lam ^ (-(1 : ℝ) / 2))
    (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hsep : ∀ i ∈ p, ∀ j ∈ p, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖)
    (hV : ∀ i ∈ p, ‖V i‖ ≤ S) (hX : ∀ i ∈ p, ‖X i‖ ≤ D) :
    (p.card : ℝ) ≤ countConstant S D J * lam ^ (2 : ℕ) := by
  obtain ⟨hs, hs1⟩ :=
    Submission.Obl.br3_reference_modulation_exterior_square_tail.window_scale_bounds hlam hscale
  have hsum := Submission.Obl.br3_reference_modulation_exterior_square_tail.colored_decay_sum
    p V X hs hs1 hS col hsep hV 0
  have hpow : s⁻¹ ^ 4 = lam ^ (2 : ℕ) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, inv_pow,
      Submission.Obl.br3_reference_modulation_exterior_square_tail.window_scale_sq hlam hscale,
      inv_inv]
  calc
    (p.card : ℝ) = ∑ i ∈ p, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ p, (1 + D) ^ 3 * (1 / (1 + ‖X i‖) ^ 3) := by
      apply sum_le_sum
      intro i hi
      have hp : (1 + ‖X i‖) ^ 3 ≤ (1 + D) ^ 3 := by
        gcongr
        exact hX i hi
      have hdiv : (1 : ℝ) ≤ (1 + D) ^ 3 / (1 + ‖X i‖) ^ 3 :=
        (one_le_div (by positivity)).mpr hp
      simpa only [div_eq_mul_inv, one_mul] using hdiv
    _ = (1 + D) ^ 3 * ∑ i ∈ p, 1 / (1 + ‖X i‖) ^ 3 := by rw [mul_sum]
    _ ≤ (1 + D) ^ 3 * ((800 * (J : ℝ) * (8 * S + 2) ^ 2) * s⁻¹ ^ 4) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = countConstant S D J * lam ^ (2 : ℕ) := by rw [hpow]; unfold countConstant; ring

end Submission.Obl.br3_finite_gevrey_packet_frame
