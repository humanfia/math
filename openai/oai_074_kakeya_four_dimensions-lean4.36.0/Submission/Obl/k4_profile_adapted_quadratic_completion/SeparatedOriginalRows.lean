import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeLongRows
import Submission.Lib.K4FinitePlankAtlases.TimeBounds

/-! Ordinary separated times on the very same original trajectory.
The witnesses lie in the retained physical source, not merely at block
endpoints or in its closure. The original law is not restricted again. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set

noncomputable section

/-- Long rows supply three separated ordinary source points in their
original clock. They retain all earlier source cuts and reference floors. -/
theorem NativeLongRowSource.separated_original_times
    {W : ℕ} {p : OriginalPath W} {omega : Fin W → ℝ}
    {nu : Fin W → Measure Trajectory} {b : Fin p.C}
    {rho : Measure Incidence} {K : Set Incidence} {ell : ℝ}
    (q : NativeLongRowSource p omega nu b rho K (ENNReal.ofReal ell))
    (hell : 0 < ell) :
    ∀ᵐ z ∂q.law, ∃ t : Fin 3 → ℝ,
      (∀ i, t i ∈ Icc (originalClockStart p b)
        (originalClockStart p b + originalClockLength p b) ∧ (z.1, t i) ∈ K) ∧
      ∀ i j, i ≠ j → originalClockLength p b * ell / 6 ≤ |t i - t j| := by
  filter_upwards [q.supported] with z hz
  obtain ⟨u0, hu0, u1, hu1, u2, hu2, h01, h02, h12⟩ :=
    Submission.Lib.K4FinitePlankAtlases.exists_separated_time_triple
      (q.times z.1) hell hz.2
  let u : Fin 3 → ℝ := ![u0, u1, u2]
  have hu (i : Fin 3) : u i ∈ q.times z.1 := by
    fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
  have hsep (i j : Fin 3) (hij : i ≠ j) : ell / 6 ≤ |u i - u j| := by
    fin_cases i <;> fin_cases j <;> simp_all [u, abs_sub_comm]
  let t (i : Fin 3) := originalClockStart p b + originalClockLength p b * u i
  have hlen := originalClockLength_pos p b
  refine ⟨t, ?_, ?_⟩
  · intro i
    have hui := q.times_unit z.1 (hu i)
    refine ⟨⟨?_, ?_⟩, q.rows z.1 (u i) (hu i)⟩
    · dsimp only [t]
      exact le_add_of_nonneg_right (mul_nonneg hlen.le hui.1)
    · dsimp only [t]
      nlinarith only [mul_le_mul_of_nonneg_left hui.2 hlen.le]
  · intro i j hij
    have hid : t i - t j = originalClockLength p b * (u i - u j) := by
      dsimp only [t]
      ring
    rw [hid, abs_mul, abs_of_pos hlen]
    have hh := mul_le_mul_of_nonneg_left (hsep i j hij) hlen.le
    nlinarith only [hh]

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
