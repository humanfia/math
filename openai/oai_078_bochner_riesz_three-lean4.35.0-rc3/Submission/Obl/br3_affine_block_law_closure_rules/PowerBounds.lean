import Submission.Obl.br3_affine_block_law_closure_rules.DirectionSelection

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Filter
open scoped Topology

/-- An eventual power estimate with arbitrarily small additional loss. -/
def PowerBound (ρ K : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, K n ≤ (ρ n) ^ (-c - ε)

theorem powerBound_of_log_cost {ρ K : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hK : ∀ n, 0 < K n) {c : ℝ}
    (hcost : Tendsto (fun n => Real.log (K n) / Real.log (1 / ρ n)) atTop (𝓝 c)) :
    PowerBound ρ K c := by
  intro ε hε
  filter_upwards [hcost.eventually (gt_mem_nhds (show c < c + ε by linarith))] with n hn
  have hlog : 0 < Real.log (1 / ρ n) := Real.log_pos ((one_lt_div (hρ n)).mpr (hρ1 n))
  have hle := (div_lt_iff₀ hlog).mp hn
  apply (Real.log_le_log_iff (hK n) (Real.rpow_pos_of_pos (hρ n) _)).mp
  rw [one_div, Real.log_inv] at hle
  rw [Real.log_rpow (hρ n)]
  nlinarith

theorem PowerBound.mono {ρ K L : ℕ → ℝ} {c : ℝ} (h : PowerBound ρ K c)
    (hKL : ∀ᶠ n in atTop, L n ≤ K n) : PowerBound ρ L c := by
  intro ε hε
  filter_upwards [h ε hε, hKL] with n hn hkn
  exact hkn.trans hn

theorem PowerBound.mul {ρ K L : ℕ → ℝ} {c d : ℝ}
    (hρ : ∀ n, 0 < ρ n) (hK : ∀ n, 0 ≤ K n) (hL : ∀ n, 0 ≤ L n)
    (h : PowerBound ρ K c) (h' : PowerBound ρ L d) :
    PowerBound ρ (fun n => K n * L n) (c + d) := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with n hn hn'
  calc
    _ ≤ (ρ n) ^ (-c - ε / 2) * (ρ n) ^ (-d - ε / 2) :=
      mul_le_mul hn hn' (hL n) (Real.rpow_nonneg (hρ n).le _)
    _ = _ := by rw [← Real.rpow_add (hρ n)]; congr 1; ring

theorem powerBound_constant {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hρlim : Tendsto ρ atTop (𝓝 0)) (C : ℝ) : PowerBound ρ (fun _ => C) 0 := by
  intro ε hε
  have hlim : Tendsto (fun n => (ρ n) ^ ε) atTop (𝓝 0) := by
    exact hρlim.rpow_const_nhds_zero hε
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < (max C 1)⁻¹ by positivity))]
    with n hn
  simp only [neg_zero, zero_sub, Real.rpow_neg (hρ n).le]
  apply (le_max_left C 1).trans
  exact (le_inv_comm₀ (lt_max_of_lt_right one_pos) (Real.rpow_pos_of_pos (hρ n) _)).mpr hn.le

theorem powerBound_vanishing_loss {ρ κ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hρ1 : ∀ n, ρ n ≤ 1) (hκ : Tendsto κ atTop (𝓝 0)) :
    PowerBound ρ (fun n => (ρ n) ^ (-κ n)) 0 := by
  intro ε hε
  filter_upwards [hκ.eventually (gt_mem_nhds hε)] with n hn
  apply Real.rpow_le_rpow_of_exponent_ge (hρ n) (hρ1 n)
  linarith

/-- A strict gap absorbs the residual subpower loss. -/
theorem PowerBound.eventually_le {ρ K : ℕ → ℝ} {c d : ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n ≤ 1) (h : PowerBound ρ K c)
    (hcd : c < d) : ∀ᶠ n in atTop, K n ≤ (ρ n) ^ (-d) := by
  filter_upwards [h (d - c) (sub_pos.mpr hcd)] with n hn
  convert hn using 1 <;> congr 1 <;> ring

theorem powerBound_rpow {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hρ1 : ∀ n, ρ n ≤ 1) (c : ℝ) :
    PowerBound ρ (fun n => (ρ n) ^ (-c)) c := by
  intro ε hε
  exact Eventually.of_forall (fun n => Real.rpow_le_rpow_of_exponent_ge
    (hρ n) (hρ1 n) (by linarith))

theorem PowerBound.const_mul {ρ K : ℕ → ℝ} {c : ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hK : ∀ n, 0 ≤ K n) (h : PowerBound ρ K c) {C : ℝ} (hC : 0 ≤ C) :
    PowerBound ρ (fun n => C * K n) c := by
  simpa only [zero_add] using (powerBound_constant hρ hρlim C).mul hρ (fun _ => hC) hK h

theorem PowerBound.mul_rpow {ρ K : ℕ → ℝ} {c : ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n ≤ 1)
    (hK : ∀ n, 0 ≤ K n) (h : PowerBound ρ K c) (d : ℝ) :
    PowerBound ρ (fun n => K n * (ρ n) ^ (-d)) (c + d) :=
  h.mul hρ hK (fun n => Real.rpow_nonneg (hρ n).le _) (powerBound_rpow hρ hρ1 d)

theorem PowerBound.mul_rpow_tendsto_zero {ρ K : ℕ → ℝ} {c d : ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hK : ∀ n, 0 ≤ K n) (h : PowerBound ρ K c) (hcd : c < d) :
    Tendsto (fun n => K n * (ρ n) ^ d) atTop (𝓝 0) := by
  let ε := (d - c) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have he : 0 < -c - ε + d := by dsimp [ε]; linarith
  have hbound : ∀ᶠ n in atTop, K n * (ρ n) ^ d ≤ (ρ n) ^ (-c - ε + d) := by
    filter_upwards [h ε hε] with n hn
    calc
      _ ≤ (ρ n) ^ (-c - ε) * (ρ n) ^ d :=
        mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (hρ n).le _)
      _ = _ := (Real.rpow_add (hρ n) _ _).symm
  exact squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg (hK n)
    (Real.rpow_nonneg (hρ n).le _))) hbound (hρlim.rpow_const_nhds_zero he)

theorem PowerBound.reindex {ρ K : ℕ → ℝ} {c : ℝ} (h : PowerBound ρ K c)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : PowerBound (ρ ∘ φ) (K ∘ φ) c := by
  intro ε hε
  exact hφ.tendsto_atTop.eventually (h ε hε)

/-- The absolute dyadic mesh at a fixed normalized depth is within two
of the corresponding power of the original precision. -/
theorem direction_mesh_bounds {ρ d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hd : 0 ≤ d) :
    ρ ^ d ≤ 1 / (2 : ℝ) ^ (directionDepth (directionPrecision ρ) d) ∧
      1 / (2 : ℝ) ^ (directionDepth (directionPrecision ρ) d) ≤ 2 * ρ ^ d := by
  let L := directionPrecision ρ
  let b := directionDepth L d
  have hL : 0 ≤ L := (show 1 ≤ L from directionPrecision_ge_one hρ hρ1).trans' zero_le_one
  have hb : (b : ℝ) ≤ d * L := by
    simpa only [b, directionDepth, max_eq_left hd] using Nat.floor_le (mul_nonneg hd hL)
  have hb' : d * L < (b : ℝ) + 1 := by
    simpa only [b, directionDepth, max_eq_left hd] using Nat.lt_floor_add_one (d * L)
  have heq : (2 : ℝ) ^ (-(d * L)) = ρ ^ d := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hρ]
    congr 1
    have hnorm := directionPrecision_normalization ρ
    rw [one_div, Real.log_inv] at hnorm
    dsimp [L]
    nlinarith
  have hmesh : 1 / (2 : ℝ) ^ b = (2 : ℝ) ^ (-(b : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    exact one_div _
  rw [hmesh]
  constructor
  · rw [← heq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · calc
      _ ≤ (2 : ℝ) ^ (1 - d * L) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * ρ ^ d := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one, heq]

end Submission.Obl.br3_affine_block_law_closure_rules
