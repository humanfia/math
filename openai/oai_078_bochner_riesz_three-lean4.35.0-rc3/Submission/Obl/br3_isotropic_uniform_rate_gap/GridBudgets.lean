import Submission.Obl.br3_isotropic_uniform_rate_gap.GridStrip
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsDeficits

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- A bounded real box has a uniform entropy bound after integer quantization. -/
theorem vectorPrefix_ent_le {Ω : Type*} [Fintype Ω] {d : ℕ}
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (M k : ℕ) (X : Ω → Fin d → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hX : ∀ ω, 0 < P ω → ∀ j, |X ω j| ≤ R) :
    Obs.ent P (fun ω => vectorPrefix M k (X ω)) ≤
      d * Real.log (2 * (M : ℝ) ^ k * R + 4) := by
  classical
  have hS : 0 ≤ (M : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg _) _
  have hcard : (((univ.filter (fun ω => 0 < P ω)).image
      (fun ω => vectorPrefix M k (X ω))).card : ℝ) ≤
      (2 * ((M : ℝ) ^ k * R + 1) + 2) ^ d := by
    apply integer_box_card _ (fun _ => 0) (by positivity)
    intro x hx j
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hx
    have hωpos := (mem_filter.mp hω).2
    have hbound : |(M : ℝ) ^ k * X ω j| ≤ (M : ℝ) ^ k * R := by
      rw [abs_mul, abs_of_nonneg hS]
      exact mul_le_mul_of_nonneg_left (hX ω hωpos j) hS
    have hf := Int.floor_le ((M : ℝ) ^ k * X ω j)
    have hf' := Int.lt_floor_add_one ((M : ℝ) ^ k * X ω j)
    change |(⌊(M : ℝ) ^ k * X ω j⌋ : ℝ) - 0| ≤ (M : ℝ) ^ k * R + 1
    rw [sub_zero]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hbound).1], by linarith [(abs_le.mp hbound).2]⟩
  have hh := Obs.ent_le_log_of_card hP hP1 (fun ω => vectorPrefix M k (X ω)) hcard
  rw [Real.log_pow] at hh
  convert hh using 1 <;> congr 2 <;> ring

/-- A bounded complex velocity has only two logarithmic units of first-grid entropy. -/
theorem velocity_grid_ent_le {Ω T : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (particle : Ω → T) (V : T → ℂ) (hV : ∀ t, ‖V t‖ ≤ 2)
    {M : ℕ} (hM : 0 < M) :
    Obs.ent P (fun ω => vectorPrefix M 1 (complexVector (V (particle ω)))) ≤
      2 * Real.log M + 2 * Real.log 8 := by
  have hcoord (ω : Ω) (_hω : 0 < P ω) (j : Fin 2) : |complexVector (V (particle ω)) j| ≤ 2 := by
    fin_cases j
    · exact (Complex.abs_re_le_norm _).trans (hV _)
    · exact (Complex.abs_im_le_norm _).trans (hV _)
  have hh := vectorPrefix_ent_le P hP hP1 M 1
    (fun ω => complexVector (V (particle ω))) 2 (by norm_num) hcoord
  norm_num only [pow_one, Nat.cast_ofNat] at hh
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog : Real.log (2 * (M : ℝ) * 2 + 4) ≤ Real.log (8 * (M : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity : (M : ℝ) ≠ 0)] at hlog
  linarith only [hh, hlog]

/-- Every point-grid block has at most six logarithmic units of deficit. -/
theorem grid_deficit_le {Ω T : Type*} [Fintype Ω] [DecidableEq T]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (particle : Ω → T) (X : Ω → Fin 3 → ℝ) {M : ℕ} (hM : 0 < M) (k : ℕ) :
    3 * Obs.condEnt P (fun ω => vectorPrefix M (k + 1) (X ω))
        (fun ω => (particle ω, vectorPrefix M k (X ω))) -
      Obs.condEnt P (fun ω => vectorPrefix M (k + 1) (X ω))
        (fun ω => vectorPrefix M k (X ω)) ≤ 6 * Real.log M := by
  have hh := vectorPrefix_condEnt_le hM k P hP hP1 X
  have hc := Obs.condEnt_pair_le hP hP1
    (fun ω => vectorPrefix M (k + 1) (X ω)) particle
    (fun ω => vectorPrefix M k (X ω))
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh, hc]

end Submission.Obl.br3_isotropic_uniform_rate_gap
