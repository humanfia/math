import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.Green
import Submission.Obl.root_parabolic_basin_boettcher.Reciprocal

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The Böttcher coordinate near infinity, with parameters

In the reciprocal coordinate `u = 1 / w` the Böttcher coordinate of `f_c` near infinity is
`rbot c u = u * exp (- ∑ₖ log (1 + cj (k+1) c * rorb c k u ^ 2) / 2 ^ (k+1))`, where
`rorb c k u = 1 / cj k (f_c^k (1/u))` (`cj k` is complex conjugation applied `k` times).
On the disc `‖u‖ < rrad c = (escR c)⁻¹` it is holomorphic in `u`, jointly continuous in
`(c, u)`, satisfies `rbot c (reciprocalMap c u) = conj (rbot c u) ^ 2`, and
`green c w = - log ‖rbot c w⁻¹‖` outside the escape radius.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.root_parabolic_basin_boettcher (reciprocalMap)

namespace Submission.Obl.attachment_periodic_access_height

/-- Complex conjugation applied `k` times. -/
noncomputable def cj (k : ℕ) (z : ℂ) : ℂ := if Even k then z else conj z

lemma cj_succ (k : ℕ) (z : ℂ) : cj (k + 1) z = conj (cj k z) := by
  unfold cj
  rcases Nat.even_or_odd k with h | h
  · have : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr h.add_one
    simp [h, this]
  · have : Even (k + 1) := h.add_one
    have h' : ¬ Even k := Nat.not_even_iff_odd.mpr h
    simp [h', this]

lemma conj_cj (k : ℕ) (z : ℂ) : conj (cj k z) = cj (k + 1) z := (cj_succ k z).symm

lemma cj_add_two (k : ℕ) (z : ℂ) : cj (k + 2) z = cj k z := by
  rw [cj_succ, cj_succ, Complex.conj_conj]

lemma cj_succ_succ (k : ℕ) (z : ℂ) : cj (k + 1 + 1) z = cj k z := cj_add_two k z

@[local simp] lemma cj_zero (z : ℂ) : cj 0 z = z := by simp [cj]

@[local simp] lemma cj_one (z : ℂ) : cj 1 z = conj z := by simp [cj]

@[local simp] lemma norm_cj (k : ℕ) (z : ℂ) : ‖cj k z‖ = ‖z‖ := by
  unfold cj; split_ifs <;> simp

lemma cj_cj_succ (k : ℕ) (z : ℂ) : cj (k + 1) (conj z) = cj k z := by
  unfold cj
  rcases Nat.even_or_odd k with h | h
  · have : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr h.add_one
    simp [h, this]
  · have : Even (k + 1) := h.add_one
    have h' : ¬ Even k := Nat.not_even_iff_odd.mpr h
    simp [h', this]

lemma cj_add (k : ℕ) (a b : ℂ) : cj k (a + b) = cj k a + cj k b := by
  unfold cj; split_ifs <;> simp

lemma cj_mul (k : ℕ) (a b : ℂ) : cj k (a * b) = cj k a * cj k b := by
  unfold cj; split_ifs <;> simp

lemma cj_pow (k : ℕ) (a : ℂ) (n : ℕ) : cj k (a ^ n) = cj k a ^ n := by
  unfold cj; split_ifs <;> simp

lemma continuous_cj (k : ℕ) : Continuous (cj k) := by
  unfold cj; split_ifs
  · exact continuous_id
  · exact Complex.continuous_conj

/-- Radius of the reciprocal disc at infinity. -/
noncomputable def rrad (c : ℂ) : ℝ := (escR c)⁻¹

lemma rrad_pos (c : ℂ) : 0 < rrad c := inv_pos.mpr (escR_pos c)

lemma rrad_le_half (c : ℂ) : rrad c ≤ 1 / 2 := by
  unfold rrad
  rw [one_div]
  exact inv_anti₀ (by norm_num) (two_le_escR c)

lemma norm_param_mul_rrad_sq (c : ℂ) : ‖c‖ * rrad c ^ 2 ≤ 1 / 4 := by
  unfold rrad
  have hR := escR_pos c
  have h2 := two_le_escR c
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  unfold escR at *
  nlinarith [norm_nonneg c]

/-- The reciprocal orbit: `rorb c k u = 1 / cj k (f_c^k (1/u))`. -/
noncomputable def rorb (c : ℂ) : ℕ → ℂ → ℂ
  | 0, u => u
  | k + 1, u => rorb c k u ^ 2 / (1 + cj (k + 1) c * rorb c k u ^ 2)

@[local simp] lemma rorb_zero (c u : ℂ) : rorb c 0 u = u := rfl

lemma rorb_succ (c : ℂ) (k : ℕ) (u : ℂ) :
    rorb c (k + 1) u = rorb c k u ^ 2 / (1 + cj (k + 1) c * rorb c k u ^ 2) := rfl

@[local simp] lemma rorb_at_zero (c : ℂ) (k : ℕ) : rorb c k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rorb_succ, ih]

/-- On the closed reciprocal disc the reciprocal orbit does not grow. -/
lemma norm_rorb_le {c u : ℂ} (hu : ‖u‖ ≤ rrad c) (k : ℕ) : ‖rorb c k u‖ ≤ ‖u‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hq : ‖cj (k + 1) c * rorb c k u ^ 2‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_cj, norm_pow]
      have h1 : ‖rorb c k u‖ ^ 2 ≤ rrad c ^ 2 := by
        have := norm_nonneg (rorb c k u)
        nlinarith
      nlinarith [norm_param_mul_rrad_sq c, norm_nonneg c]
    have hd : 3 / 4 ≤ ‖1 + cj (k + 1) c * rorb c k u ^ 2‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(cj (k + 1) c * rorb c k u ^ 2))
      simp only [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    rw [rorb_succ, norm_div, norm_pow, div_le_iff₀ (by linarith)]
    have hu2 : ‖u‖ ≤ 1 / 2 := hu.trans (rrad_le_half c)
    have hr := norm_nonneg (rorb c k u)
    nlinarith

lemma norm_rorb_term_le {c u : ℂ} (hu : ‖u‖ ≤ rrad c) (k : ℕ) :
    ‖cj (k + 1) c * rorb c k u ^ 2‖ ≤ ‖c‖ * ‖u‖ ^ 2 := by
  rw [norm_mul, norm_cj, norm_pow]
  have := norm_rorb_le hu k
  have := norm_nonneg (rorb c k u)
  gcongr

lemma norm_param_mul_sq_le {c u : ℂ} (hu : ‖u‖ ≤ rrad c) : ‖c‖ * ‖u‖ ^ 2 ≤ 1 / 4 := by
  have h1 : ‖u‖ ^ 2 ≤ rrad c ^ 2 := by
    have := norm_nonneg u
    nlinarith
  nlinarith [norm_param_mul_rrad_sq c, norm_nonneg c]

lemma one_add_rorb_term_ne_zero {c u : ℂ} (hu : ‖u‖ ≤ rrad c) (k : ℕ) :
    1 + cj (k + 1) c * rorb c k u ^ 2 ≠ 0 := by
  intro h
  have h1 := norm_rorb_term_le hu k
  have h2 := norm_param_mul_sq_le hu
  have : cj (k + 1) c * rorb c k u ^ 2 = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at h1
  linarith

lemma one_add_mem_slitPlane {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : 1 + z ∈ slitPlane :=
  mem_slitPlane_of_norm_lt_one (by linarith)

lemma norm_log_one_add_le_two_mul {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := by
  have h := norm_log_one_add_le (show ‖z‖ < 1 by linarith)
  have hz0 := norm_nonneg z
  have hinv : (1 - ‖z‖)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ := by
    have h1 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ ‖z‖ ^ 2 * (4 / 3) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    nlinarith
  linarith

/-- The terms of the reciprocal Böttcher series. -/
noncomputable def rterm (c : ℂ) (k : ℕ) (u : ℂ) : ℂ :=
  Complex.log (1 + cj (k + 1) c * rorb c k u ^ 2) / 2 ^ (k + 1)

lemma norm_rterm_le {c u : ℂ} (hu : ‖u‖ ≤ rrad c) (k : ℕ) :
    ‖rterm c k u‖ ≤ 2 * (‖c‖ * ‖u‖ ^ 2) / 2 ^ (k + 1) := by
  unfold rterm
  rw [norm_div, norm_pow, Complex.norm_two]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 := norm_rorb_term_le hu k
  have h2 := norm_param_mul_sq_le hu
  exact (norm_log_one_add_le_two_mul (h1.trans h2)).trans (by linarith)

lemma norm_rterm_le' {c u : ℂ} (hu : ‖u‖ ≤ rrad c) (k : ℕ) :
    ‖rterm c k u‖ ≤ (1 / 2) * (1 / 2) ^ (k + 1) := by
  refine (norm_rterm_le hu k).trans ?_
  have h2 := norm_param_mul_sq_le hu
  rw [div_eq_mul_one_div, one_div_pow]
  apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma summable_geom_half : Summable (fun k : ℕ => (1 / 2 : ℝ) * (1 / 2) ^ (k + 1)) :=
  (summable_geometric_two.mul_left (1 / 2)).comp_injective (add_left_injective 1) |>.congr
    (fun k => by simp [pow_succ]; ring)

lemma summable_rterm {c u : ℂ} (hu : ‖u‖ ≤ rrad c) : Summable (fun k => rterm c k u) :=
  Summable.of_norm_bounded summable_geom_half (fun k => norm_rterm_le' hu k)

/-- The reciprocal Böttcher series. -/
noncomputable def rsum (c u : ℂ) : ℂ := ∑' k, rterm c k u

/-- The Böttcher coordinate near infinity, in the reciprocal coordinate. -/
noncomputable def rbot (c u : ℂ) : ℂ := u * Complex.exp (- rsum c u)

lemma div_two_pow_succ (a : ℝ) (k : ℕ) : a / 2 ^ (k + 1) = a / 2 / 2 ^ k := by
  rw [pow_succ, div_div, mul_comm]

lemma norm_rsum_le {c u : ℂ} (hu : ‖u‖ ≤ rrad c) : ‖rsum c u‖ ≤ 2 * (‖c‖ * ‖u‖ ^ 2) := by
  set a : ℝ := 2 * (‖c‖ * ‖u‖ ^ 2)
  have hs : Summable (fun k : ℕ => a / 2 ^ (k + 1)) := by
    simp_rw [div_two_pow_succ a]
    exact (summable_geometric_two.mul_left (a / 2)).congr fun k => by
      rw [one_div_pow, mul_one_div]
  refine (norm_tsum_le_tsum_norm (summable_rterm hu).norm).trans
    ((Summable.tsum_le_tsum (fun k => norm_rterm_le hu k) (summable_rterm hu).norm hs).trans ?_)
  rw [show (∑' k : ℕ, a / 2 ^ (k + 1)) = a by
    simp_rw [div_two_pow_succ a]; exact tsum_geometric_two' a]

@[local simp] lemma rsum_at_zero (c : ℂ) : rsum c 0 = 0 := by
  simp [rsum, rterm]

@[local simp] lemma rbot_at_zero (c : ℂ) : rbot c 0 = 0 := by simp [rbot]

/-! ### Functional equation -/

lemma rorb_reciprocalMap {c u : ℂ} (k : ℕ) :
    rorb c k (reciprocalMap c u) = conj (rorb c (k + 1) u) := by
  induction k with
  | zero =>
    simp only [rorb_zero, rorb_succ, cj_one, reciprocalMap, map_div₀, map_pow, map_add,
      map_one, map_mul, Complex.conj_conj, zero_add]
  | succ k ih =>
    rw [rorb_succ, ih, rorb_succ c (k + 1)]
    simp only [map_div₀, map_pow, map_add, map_one, map_mul, conj_cj, cj_succ_succ]

lemma reciprocalMap_norm_le {c u : ℂ} (hu : ‖u‖ ≤ rrad c) :
    ‖reciprocalMap c u‖ ≤ ‖u‖ := by
  have h := norm_rorb_le hu 1
  have : reciprocalMap c u = conj (rorb c 1 u) := by
    rw [← rorb_reciprocalMap 0]; rfl
  rw [this, Complex.norm_conj]
  exact h

lemma log_conj_one_add {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    Complex.log (conj (1 + z)) = conj (Complex.log (1 + z)) := by
  apply Complex.log_conj
  have hre : 0 < (1 + z).re := by
    have := Complex.abs_re_le_norm z
    simp only [add_re, one_re]
    have := abs_le.mp (this.trans hz)
    linarith [this.1]
  have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  intro h
  rw [h, abs_of_pos Real.pi_pos] at this
  linarith [Real.pi_pos]

lemma rterm_reciprocalMap {c u : ℂ} (hu : ‖u‖ ≤ rrad c) (k : ℕ) :
    rterm c k (reciprocalMap c u) = 2 * conj (rterm c (k + 1) u) := by
  unfold rterm
  rw [rorb_reciprocalMap]
  have hz := (norm_rorb_term_le hu (k + 1)).trans (norm_param_mul_sq_le hu)
  have he : 1 + cj (k + 1) c * conj (rorb c (k + 1) u) ^ 2 =
      conj (1 + cj (k + 1 + 1) c * rorb c (k + 1) u ^ 2) := by
    simp only [map_add, map_one, map_mul, map_pow, conj_cj, cj_succ_succ]
  rw [he, log_conj_one_add hz, map_div₀, map_pow]
  simp only [map_ofNat]
  rw [pow_succ 2 (k + 1)]
  field_simp

lemma rsum_reciprocalMap {c u : ℂ} (hu : ‖u‖ ≤ rrad c) :
    rsum c (reciprocalMap c u) = 2 * conj (rsum c u) - 2 * conj (rterm c 0 u) := by
  have hu' : ‖reciprocalMap c u‖ ≤ rrad c := (reciprocalMap_norm_le hu).trans hu
  unfold rsum
  rw [(summable_rterm hu).tsum_eq_zero_add]
  simp_rw [rterm_reciprocalMap hu]
  rw [tsum_mul_left, ← Complex.conj_tsum, map_add]
  ring

/-- The Böttcher functional equation near infinity, in reciprocal form. -/
theorem rbot_reciprocalMap {c u : ℂ} (hu : ‖u‖ ≤ rrad c) :
    rbot c (reciprocalMap c u) = conj (rbot c u) ^ 2 := by
  unfold rbot
  rw [rsum_reciprocalMap hu]
  have hz : ‖conj c * u ^ 2‖ ≤ 1 / 4 := by
    have := (norm_rorb_term_le hu 0).trans (norm_param_mul_sq_le hu)
    simpa using this
  have h0 : 2 * conj (rterm c 0 u) = Complex.log (1 + c * conj u ^ 2) := by
    unfold rterm
    simp only [zero_add, cj_one, rorb_zero, pow_one, map_div₀, map_ofNat]
    rw [← log_conj_one_add hz]
    simp only [map_add, map_one, map_mul, Complex.conj_conj, map_pow]
    ring
  have hne : 1 + c * conj u ^ 2 ≠ 0 := by
    intro h
    have : ‖c * conj u ^ 2‖ = 1 := by
      rw [show c * conj u ^ 2 = -1 by linear_combination h]; simp
    rw [norm_mul, norm_pow, Complex.norm_conj] at this
    rw [norm_mul, norm_pow, Complex.norm_conj] at hz
    linarith
  rw [h0, show -(2 * conj (rsum c u) - Complex.log (1 + c * conj u ^ 2)) =
      -(2 * conj (rsum c u)) + Complex.log (1 + c * conj u ^ 2) by ring,
    Complex.exp_add, Complex.exp_log hne]
  have hne' : 1 + conj u ^ 2 * c ≠ 0 := by rwa [mul_comm]
  unfold reciprocalMap
  rw [map_mul, mul_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul, map_neg]
  field_simp
  ring

/-! ### Relation with the forward orbit and the Green function -/

lemma rorb_inv {c w : ℂ} (hw : escR c ≤ ‖w‖) (k : ℕ) :
    rorb c k w⁻¹ = (cj k ((Tantibar c)^[k] w))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : escR c ≤ ‖(Tantibar c)^[k] w‖ := escR_le_iterate hw k
    have hH : cj k ((Tantibar c)^[k] w) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_cj]
      linarith [escR_pos c]
    rw [rorb_succ, ih, iterate_succ_apply', Tantibar, cj_add, cj_pow, cj_cj_succ]
    field_simp

lemma norm_rorb_inv {c w : ℂ} (hw : escR c ≤ ‖w‖) (k : ℕ) :
    ‖rorb c k w⁻¹‖ = ‖(Tantibar c)^[k] w‖⁻¹ := by
  rw [rorb_inv hw, norm_inv, norm_cj]

lemma inv_norm_le_rrad {c w : ℂ} (hw : escR c ≤ ‖w‖) : ‖w⁻¹‖ ≤ rrad c := by
  rw [norm_inv]
  exact inv_anti₀ (escR_pos c) hw

lemma re_rterm_inv {c w : ℂ} (hw : escR c ≤ ‖w‖) (k : ℕ) :
    (rterm c k w⁻¹).re = (Real.log ‖(Tantibar c)^[k + 1] w‖ -
      2 * Real.log ‖(Tantibar c)^[k] w‖) / 2 ^ (k + 1) := by
  have hk : escR c ≤ ‖(Tantibar c)^[k] w‖ := escR_le_iterate hw k
  have hH : cj k ((Tantibar c)^[k] w) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_cj]
    linarith [escR_pos c]
  have hval : 1 + cj (k + 1) c * rorb c k w⁻¹ ^ 2 =
      cj (k + 1) ((Tantibar c)^[k + 1] w) / cj k ((Tantibar c)^[k] w) ^ 2 := by
    rw [rorb_inv hw, iterate_succ_apply', Tantibar, cj_add, cj_pow, cj_cj_succ]
    field_simp
  unfold rterm
  rw [hval]
  have h2 : ((2 : ℂ) ^ (k + 1)) = ((2 ^ (k + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [h2, Complex.div_ofReal_re, Complex.log_re, norm_div, norm_pow, norm_cj, norm_cj]
  have hpos1 : 0 < ‖(Tantibar c)^[k + 1] w‖ := by
    have := escR_le_iterate hw (k + 1); linarith [escR_pos c]
  have hpos0 : 0 < ‖(Tantibar c)^[k] w‖ := by linarith [escR_pos c]
  rw [Real.log_div hpos1.ne' (by positivity), Real.log_pow]
  push_cast
  ring

lemma greenApprox_eq_sum {c w : ℂ} (hw : escR c ≤ ‖w‖) (n : ℕ) :
    greenApprox c w n = Real.log ‖w‖ + ∑ k ∈ Finset.range n, (rterm c k w⁻¹).re := by
  induction n with
  | zero => simp [greenApprox_of_escR_le (n := 0) (by simpa using hw)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, re_rterm_inv hw,
      greenApprox_of_escR_le (escR_le_iterate hw (n + 1)),
      greenApprox_of_escR_le (escR_le_iterate hw n), pow_succ]
    field_simp
    ring

/-- The Green function is `- log ‖rbot‖` near infinity. -/
theorem green_eq_neg_log_norm_rbot {c w : ℂ} (hw : escR c ≤ ‖w‖) :
    green c w = - Real.log ‖rbot c w⁻¹‖ := by
  have hu := inv_norm_le_rrad hw
  have hs := summable_rterm hu
  have hsum : HasSum (fun k => (rterm c k w⁻¹).re) (rsum c w⁻¹).re :=
    Complex.hasSum_re hs.hasSum
  have hlim : Tendsto (fun n => greenApprox c w n) atTop
      (𝓝 (Real.log ‖w‖ + (rsum c w⁻¹).re)) := by
    simp_rw [greenApprox_eq_sum hw]
    exact hsum.tendsto_sum_nat.const_add _
  have he := tendsto_nhds_unique (tendsto_greenApprox c w) hlim
  have hw0 : w ≠ 0 := by
    rw [← norm_ne_zero_iff]; linarith [escR_pos c]
  rw [he, rbot, norm_mul, Complex.norm_exp, Real.log_mul (by simpa using hw0)
    (Real.exp_pos _).ne', Real.log_exp, norm_inv, Real.log_inv, neg_re]
  ring

/-! ### Regularity -/

lemma differentiableOn_rorb (c : ℂ) (k : ℕ) :
    DifferentiableOn ℂ (rorb c k) (ball 0 (rrad c)) := by
  induction k with
  | zero => exact differentiableOn_id
  | succ k ih =>
    refine (ih.pow 2).div ((differentiableOn_const _).add
      ((differentiableOn_const _).mul (ih.pow 2))) ?_
    intro u hu
    exact one_add_rorb_term_ne_zero (le_of_lt (mem_ball_zero_iff.mp hu)) k

lemma differentiableOn_rterm (c : ℂ) (k : ℕ) :
    DifferentiableOn ℂ (rterm c k) (ball 0 (rrad c)) := by
  unfold rterm
  refine DifferentiableOn.div_const ?_ _
  refine ((differentiableOn_const _).add
    ((differentiableOn_const _).mul ((differentiableOn_rorb c k).pow 2))).clog ?_
  intro u hu
  have hu' := le_of_lt (mem_ball_zero_iff.mp hu)
  exact one_add_mem_slitPlane ((norm_rorb_term_le hu' k).trans (norm_param_mul_sq_le hu'))

theorem differentiableOn_rsum (c : ℂ) : DifferentiableOn ℂ (rsum c) (ball 0 (rrad c)) :=
  differentiableOn_tsum_of_summable_norm summable_geom_half (differentiableOn_rterm c)
    isOpen_ball (fun k u hu => norm_rterm_le' (le_of_lt (mem_ball_zero_iff.mp hu)) k)

theorem differentiableOn_rbot (c : ℂ) : DifferentiableOn ℂ (rbot c) (ball 0 (rrad c)) :=
  differentiableOn_id.mul ((differentiableOn_rsum c).neg.cexp)

/-- The domain of the joint near-infinity coordinate. -/
def nearInf : Set (ℂ × ℂ) := {p | ‖p.2‖ < rrad p.1}

lemma continuous_rrad : Continuous rrad := by
  unfold rrad escR
  exact ((continuous_const.mul continuous_norm).add continuous_const).inv₀
    (fun c => (escR_pos c).ne')

lemma isOpen_nearInf : IsOpen nearInf :=
  isOpen_lt (continuous_snd.norm) (continuous_rrad.comp continuous_fst)

lemma continuousOn_rorb (k : ℕ) :
    ContinuousOn (fun p : ℂ × ℂ => rorb p.1 k p.2) nearInf := by
  induction k with
  | zero => exact continuous_snd.continuousOn
  | succ k ih =>
    simp only [rorb_succ]
    refine (ih.pow 2).div (continuousOn_const.add
      (((continuous_cj (k + 1)).comp continuous_fst).continuousOn.mul (ih.pow 2))) ?_
    intro p hp
    exact one_add_rorb_term_ne_zero (le_of_lt hp) k

lemma continuousOn_rterm (k : ℕ) :
    ContinuousOn (fun p : ℂ × ℂ => rterm p.1 k p.2) nearInf := by
  unfold rterm
  refine ContinuousOn.div_const ?_ _
  refine ContinuousOn.clog (continuousOn_const.add
    (((continuous_cj (k + 1)).comp continuous_fst).continuousOn.mul
      ((continuousOn_rorb k).pow 2))) ?_
  intro p hp
  exact one_add_mem_slitPlane ((norm_rorb_term_le (le_of_lt hp) k).trans
    (norm_param_mul_sq_le (le_of_lt hp)))

theorem continuousOn_rsum : ContinuousOn (fun p : ℂ × ℂ => rsum p.1 p.2) nearInf :=
  continuousOn_tsum continuousOn_rterm summable_geom_half
    (fun k p hp => norm_rterm_le' (le_of_lt hp) k)

theorem continuousOn_rbot : ContinuousOn (fun p : ℂ × ℂ => rbot p.1 p.2) nearInf :=
  continuous_snd.continuousOn.mul (continuousOn_rsum.neg.cexp)

end Submission.Obl.attachment_periodic_access_height
