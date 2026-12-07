import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Coordinate

open Complex Filter Topology Set

namespace Submission.Obl.marked_parabolic_fatou_reflection

open normalized_fatou_coordinates_five

/-- An eventually valid even-return orbit escaping to infinity enters every good petal. -/
theorem eventually_mem_good_petal {G : ℂ → ℂ} {e : ℂ} {R1 R K : ℝ}
    (h : Good G e R1 R K) {s : ℕ → ℂ}
    (hs : ∀ᶠ n in atTop, s (n + 1) = G (G (s n)))
    (ht : Tendsto s atTop (cocompact ℂ)) :
    ∀ᶠ n in atTop, s n ∈ petal R := by
  have hlarge := (tendsto_norm_of_cocompact ht).eventually
    (eventually_ge_atTop (R / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.and hlarge)
  have hmono : Monotone (fun j : ℕ => (s (N + j)).re - 3 / 4 * (j : ℝ)) := by
    apply monotone_nat_of_le_succ
    intro j
    obtain ⟨hstep, hnorm⟩ := hN (N + j) (Nat.le_add_right _ _)
    have hgrowth := h.stepF_re _ hnorm
    rw [← hstep] at hgrowth
    push_cast
    simpa only [Nat.add_assoc] using (by linarith :
      (s (N + j)).re - 3 / 4 * (j : ℝ) ≤
        (s (N + j + 1)).re - 3 / 4 * ((j : ℝ) + 1))
  obtain ⟨M, hM⟩ := exists_nat_gt ((R - (s N).re) * (4 / 3))
  filter_upwards [eventually_ge_atTop (N + M)] with n hn
  have hbound := hmono (Nat.zero_le (n - N))
  simp only [Nat.add_zero, Nat.cast_zero, mul_zero, sub_zero,
    Nat.add_sub_cancel' (show N ≤ n by omega)] at hbound
  have hmn : (M : ℝ) ≤ ((n - N : ℕ) : ℝ) := by exact_mod_cast (show M ≤ n - N by omega)
  change R < rho (s n)
  have hrho := re_le_rho (s n)
  linarith

/-- A forward tail in a good petal eventually lies above any real Fatou-coordinate threshold. -/
theorem eventually_mem_good_halfplane {G : ℂ → ℂ} {e : ℂ} {R1 R K : ℝ}
    (h : Good G e R1 R K) {s : ℕ → ℂ}
    (hs : ∀ᶠ n in atTop, s (n + 1) = G (G (s n)))
    (ht : Tendsto s atTop (cocompact ℂ)) (H : ℝ) :
    ∀ᶠ n in atTop, s n ∈ petal R ∧ H < (phi G e (s n)).re := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.and (eventually_mem_good_petal h hs ht))
  have horbit : ∀ j : ℕ, s (N + j) = (Fmap G)^[j] (s N) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show N + (j + 1) = (N + j) + 1 by omega,
        (hN (N + j) (Nat.le_add_right _ _)).1, ih, Function.iterate_succ_apply']
      rfl
  have hstart := (hN N le_rfl).2
  obtain ⟨M, hM⟩ := exists_nat_gt (H - (phi G e (s N)).re)
  filter_upwards [eventually_ge_atTop (N + M)] with n hn
  have hNn : N ≤ n := by omega
  refine ⟨(hN n hNn).2, ?_⟩
  have heq := horbit (n - N)
  rw [Nat.add_sub_cancel' hNn] at heq
  rw [heq, h.phi_iterate hstart, Complex.add_re, Complex.natCast_re]
  have hmn : (M : ℝ) ≤ ((n - N : ℕ) : ℝ) := by exact_mod_cast (show M ≤ n - N by omega)
  linarith

end Submission.Obl.marked_parabolic_fatou_reflection
