import Submission.Obl.br3_isotropic_uniform_rate_gap.ZeroTableBounds
import Submission.Obl.br3_isotropic_uniform_rate_gap.GridScales

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- The large block count leaves a positive penalized deficit before the final
two blocks.  The estimate uses the actual time profile through point entropy. -/
theorem zero_table_selected_block {ε γ h β D : ℝ} {n m M N : ℕ}
    {p : Fin n → Fin m → ℝ} {V A : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (hβ : 0 < β) (hβ2 : β ≤ 2) (hN : 1000 / β ^ 2 ≤ N)
    (hε : 0 < ε) (hε1 : ε < 1) (hD : D ≤ β / 8)
    (H : ZeroTable ε γ h p V A c r z w)
    (hsat : (h + β - D) * Real.log (1 / ε) ≤ tabScore p c)
    (hM : 2 ≤ M) (hscale : 1 ≤ ε * (M : ℝ) ^ N)
    (hlogscale : (N : ℝ) * Real.log M ≤ Real.log (1 / ε) + N * Real.log 2)
    (hlarge : (7 * β / 8) * N * Real.log 2 + 7 * Real.log 16 + 12 * Real.log 8 ≤ Real.log M) :
    let F := fun k ij => vectorPrefix M k
      (anchoredPoint (fun ij => c ij.2) (fun ij => complexVector (w ij.2)) ij)
    let bin := fun ij : Fin n × Fin m => vectorPrefix M 1 (complexVector (V ij.1))
    ∃ k : ℕ, k + 3 ≤ N ∧
      (β / 3) * Real.log M ≤
        3 * Obs.condEnt (lawOf p) (F (k + 1)) (fun ij => (ij.1, F k ij)) -
          Obs.condEnt (lawOf p) (F (k + 1)) (F k) -
            6 * Obs.condMutInf (lawOf p) (F (k + 1)) bin (F k) := by
  intro F bin
  have hβsq : 0 < β ^ 2 := sq_pos_of_pos hβ
  have hNmul : (1000 : ℝ) ≤ N * β ^ 2 := (div_le_iff₀ hβsq).mp hN
  have hβN : (500 : ℝ) ≤ β * N := by
    have hh := mul_le_mul_of_nonneg_left hβ2
      (mul_nonneg (Nat.cast_nonneg N) hβ.le)
    nlinarith only [hNmul, hh]
  have hN3 : 3 ≤ N := by
    have hh := mul_le_mul_of_nonneg_right hβ2 (Nat.cast_nonneg N)
    have hr : (3 : ℝ) ≤ N := by nlinarith only [hh, hβN]
    exact_mod_cast hr
  have hMpos : 0 < M := by omega
  have hMr : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hlog : 0 ≤ Real.log M := (Real.log_pos hMr).le
  have hell : 0 ≤ Real.log (1 / ε) := (Real.log_pos ((one_lt_div hε).mpr hε1)).le
  have hp (ij : Fin n × Fin m) : 0 ≤ lawOf p ij := H.1 ij.1 ij.2
  have hp1 : (∑ ij, lawOf p ij) = 1 := by rw [Fintype.sum_prod_type]; exact H.2.1
  let e := fun k => 3 * Obs.condEnt (lawOf p) (F (k + 1)) (fun ij => (ij.1, F k ij)) -
    Obs.condEnt (lawOf p) (F (k + 1)) (F k)
  let b := fun k => Obs.condMutInf (lawOf p) (F (k + 1)) bin (F k)
  have hb (k : ℕ) (_hk : k ∈ range N) : 0 ≤ b k :=
    Obs.condMutInf_nonneg hp hp1 _ _ _
  have he (k : ℕ) (_hk : k ∈ range N) : e k ≤ 6 * Real.log M :=
    grid_deficit_le (lawOf p) hp hp1 Prod.fst _ hMpos k
  have hbsum : (∑ k ∈ range N, b k) ≤ 2 * Real.log M + 2 * Real.log 8 := by
    have hh := obs_information_window_sum_le (lawOf p) hp hp1 bin F
      (fun i j hij ω ω' h => vectorPrefix_nested hMpos hij h) N 1
    simp only [Nat.cast_one, one_mul] at hh
    calc
      _ = ∑ k ∈ range N, Obs.condMutInf (lawOf p) bin (F (k + 1)) (F k) :=
        sum_congr rfl fun k _ => Obs.condMutInf_comm (lawOf p) _ _ _
      _ ≤ Obs.ent (lawOf p) bin := hh
      _ ≤ _ := velocity_grid_ent_le (lawOf p) hp hp1 Prod.fst V (fun i => (H.2.2.1 i).1) hMpos
  have htotal := zero_table_total_deficit hε hε1.le H hMpos hscale hsat
  have hweak : (7 * β / 8) * Real.log (1 / ε) - 7 * Real.log 16 ≤ ∑ k ∈ range N, e k := by
    have hh := mul_le_mul_of_nonneg_right (show 7 * β / 8 ≤ β - D by linarith only [hD]) hell
    exact le_trans (sub_le_sub_right hh _) htotal
  have hremain := penalized_deficit_before_last_two e b (show 2 ≤ N by omega)
    6 (6 * Real.log M) (2 * Real.log M + 2 * Real.log 8) (by norm_num) hb he hbsum
  have hN2 : 2 ≤ N := by omega
  have hcoef : 0 ≤ (7 * β / 8) * N - 25 - ((N : ℝ) - 2) * (β / 3) := by
    nlinarith only [hβN, hβ]
  have hcoeflog := mul_nonneg hcoef hlog
  have hclock := mul_le_mul_of_nonneg_left hlogscale (show 0 ≤ 7 * β / 8 by positivity)
  have havg : ((N - 2 : ℕ) : ℝ) * ((β / 3) * Real.log M) ≤
      ∑ k ∈ range (N - 2), (e k - 6 * b k) := by
    rw [Nat.cast_sub hN2]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hremain, hweak, hclock, hlarge, hcoeflog]
  obtain ⟨k, hk, hsel⟩ := exists_penalized_deficit e b (show 0 < N - 2 by omega)
    6 ((β / 3) * Real.log M) havg
  exact ⟨k, by have := mem_range.mp hk; omega, hsel⟩

end Submission.Obl.br3_isotropic_uniform_rate_gap
