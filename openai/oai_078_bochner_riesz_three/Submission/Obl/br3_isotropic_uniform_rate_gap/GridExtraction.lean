import Submission.Obl.br3_isotropic_uniform_rate_gap.GridStrip

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- A positive penalized deficit in one sufficiently fine block gives the
fixed strip mass used by the last-block test. -/
theorem grid_strip_positive_mass {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq T]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (particle : Ω → T) (c : Ω → ℝ) (w : Ω → Fin 2 → ℝ)
    (V : T → ℂ) (A : T → Fin 2 → ℝ) (hV : ∀ t, ‖V t‖ ≤ 2)
    {M : ℕ} (hM : 2 ≤ M) (k : ℕ) (e C : ℝ) (he : 0 ≤ e) (hC : 0 ≤ C)
    (herror : ∀ ω, 0 < P ω → ∀ j,
      |w ω j - (A (particle ω) j + c ω * complexVector (V (particle ω)) j)| ≤ e)
    (hbudget : e * (M : ℝ) ^ (k + 1) ≤ C)
    {β : ℝ} (hβ : 0 < β)
    (hlarge : 6 * Real.log (18 + 4 * C) + 6 * Real.log 84 + 3 * Real.log 441 ≤
      (β / 24) * Real.log M)
    (hdeficit :
      (β / 3) * Real.log M ≤
        3 * Obs.condEnt P (fun ω => vectorPrefix M (k + 1) (anchoredPoint c w ω))
            (fun ω => (particle ω, vectorPrefix M k (anchoredPoint c w ω))) -
          Obs.condEnt P (fun ω => vectorPrefix M (k + 1) (anchoredPoint c w ω))
            (fun ω => vectorPrefix M k (anchoredPoint c w ω)) -
          6 * Obs.condMutInf P (fun ω => vectorPrefix M (k + 1) (anchoredPoint c w ω))
            (fun ω => vectorPrefix M 1 (complexVector (V (particle ω))))
            (fun ω => vectorPrefix M k (anchoredPoint c w ω))) :
    ∃ R Z : (Fin 3 → ℤ) → ℂ, (∀ x, ‖R x‖ = 1) ∧ (∀ x, ‖Z x‖ ≤ 2) ∧
      β ^ 2 / 12800 ≤ ∑ ω,
        if |((V (particle ω) - Z (vectorPrefix M (k + 1) (anchoredPoint c w ω))) *
          R (vectorPrefix M (k + 1) (anchoredPoint c w ω))).im| ≤
            16 * (M : ℝ) ^ (-(β / 100)) + 2 / (M : ℝ) then P ω else 0 := by
  classical
  have hMpos : 0 < M := by omega
  have hMr : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hlog : 0 < Real.log M := Real.log_pos hMr
  let δ : ℝ := (M : ℝ) ^ (-(β / 100))
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hMr.le (by linarith)
  obtain ⟨R, Z, hR, hZ, hmass⟩ := grid_strip_mass P hP hP1 particle c w V A hV hMpos k e C he hC
    herror hbudget hδ hδ1 (show 0 ≤ β / 100 by positivity)
  refine ⟨R, Z, hR, hZ, ?_⟩
  have hδlog : Real.log δ = -(β / 100) * Real.log M := Real.log_rpow (by positivity) _
  have hdet : 6 * Real.log (84 / δ ^ 2) + 3 * Real.log 441 =
      6 * Real.log 84 + 3 * Real.log 441 + (3 * β / 25) * Real.log M := by
    rw [Real.log_div (by norm_num) (pow_pos hδ 2).ne', Real.log_pow, hδlog]
    ring
  dsimp only at hmass
  rw [hdet] at hmass
  have hdef := mul_le_mul_of_nonneg_left hdeficit (show 0 ≤ β / 100 by positivity)
  have herr := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ β / 100 by positivity)
  have hnonneg : 0 ≤ β ^ 2 * Real.log M := mul_nonneg (sq_nonneg β) hlog.le
  apply (mul_le_mul_iff_right₀ (show 0 < 6 * Real.log M by positivity)).mp
  dsimp only [δ] at hmass
  nlinarith only [hmass, hdef, herr, hnonneg]

end Submission.Obl.br3_isotropic_uniform_rate_gap
