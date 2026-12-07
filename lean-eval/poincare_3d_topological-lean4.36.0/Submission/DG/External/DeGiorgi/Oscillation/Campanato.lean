-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/DeGiorgi/Oscillation/BMO.lean, DifferentialGeometry/External/DeGiorgi/Oscillation/Campanato.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.DeGiorgi.Common

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/DeGiorgi/Oscillation/BMO.lean ======
section


/-!
# Chapter 02: Oscillation BMO Prelude

This module packages the BMO definitions, basic John-Nirenberg geometry, and
preliminary iteration and covering lemmas.
-/

noncomputable section

open MeasureTheory Metric
open scoped NNReal

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Constants -/

/-- The John-Nirenberg constant. -/
noncomputable def CJN (d : ℕ) : ℝ :=
  16 * 36 ^ d

theorem C_JN_pos (d : ℕ) : 0 < CJN d := by
  unfold CJN
  positivity

lemma five_pow_half_factor (d : ℕ) :
    (5 : ℝ) ^ d * (1 / (2 * 5 ^ d)) = (1 / 2 : ℝ) := by
  have h5d_ne : (5 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [h5d_ne]

/-- The constant in the simple iteration lemma with exponent ξ = 2.
  Using δ = 1/4 gives CIter = 4 · 144 = 576; we round up to 1024 for margin. -/
noncomputable def CIter : ℝ := 1024

theorem C_iter_pos : 0 < CIter := by
  unfold CIter; positivity

/-! ## BMO -/

/-- The BMO seminorm on a set `U`. -/
noncomputable def bmoNorm (u : E → ℝ) (U : Set E) : ℝ :=
  sSup {t : ℝ | ∃ (x₀ : E) (r : ℝ), 0 < r ∧
    Metric.closedBall x₀ r ⊆ U ∧
    t = (⨍ x in Metric.ball x₀ r, ‖u x - ⨍ y in Metric.ball x₀ r, u y ∂volume‖ ∂volume)}

/-! ## John-Nirenberg Geometry -/

/-- Balls inside a fixed ambient ball, used in the Calderón-Zygmund selection behind the
John-Nirenberg argument. -/
structure JNBall (x₀ : E) (R : ℝ) where
  center : E
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ R
  center_mem : center ∈ Metric.ball x₀ R

namespace JNBall

def carrier {x₀ : E} {R : ℝ} (b : JNBall x₀ R) : Set E :=
  Metric.ball b.center b.radius

def fivefold {x₀ : E} {R : ℝ} (b : JNBall x₀ R) : Set E :=
  Metric.ball b.center (5 * b.radius)

lemma measurableSet_carrier {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    MeasurableSet b.carrier := measurableSet_ball

lemma measurableSet_fivefold {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    MeasurableSet b.fivefold := measurableSet_ball

lemma carrier_nonempty {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    b.carrier.Nonempty := nonempty_ball.2 b.radius_pos

end JNBall

lemma ball_subset_fivefold_of_inter_nonempty
    {a c d : E} {ρ r s : ℝ}
    (hsub : Metric.ball a ρ ⊆ Metric.ball c r)
    (hint : (Metric.ball c r ∩ Metric.ball d s).Nonempty)
    (hrad : r ≤ 2 * s) :
    Metric.ball a ρ ⊆ Metric.ball d (5 * s) := by
  intro y hy
  rcases hint with ⟨z, hzcr, hzds⟩
  have hycr : y ∈ Metric.ball c r := hsub hy
  have hzc : dist c z < r := by simpa [dist_comm] using hzcr
  have hyd : dist y d < 5 * s := by
    calc
      dist y d ≤ dist y c + dist c z + dist z d := by
        exact dist_triangle4 y c z d
      _ < r + r + s := by
        have hyc : dist y c < r := by simpa [Metric.mem_ball] using hycr
        have hzd : dist z d < s := by simpa [Metric.mem_ball] using hzds
        linarith
      _ ≤ 5 * s := by linarith
  exact hyd

/-- Iterating one-step level-set decay gives a geometric bound. -/
lemma john_nirenberg_iteration_decay_iterate
    {E_lam : ℝ → Set E} {A : ℝ} (hA : 0 < A) {θ : ℝ}
    (h_decay : ∀ lam : ℝ, 0 < lam → volume (E_lam (lam + A)) ≤ ENNReal.ofReal θ * volume
      (E_lam lam))
    (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    volume (E_lam (lam + n * A)) ≤ ENNReal.ofReal θ ^ n * volume (E_lam lam) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hlam_n_pos : 0 < lam + n * A := by positivity
      have h_step : volume (E_lam (lam + ↑(n + 1) * A)) ≤
          ENNReal.ofReal θ * volume (E_lam (lam + n * A)) := by
        have : lam + ↑(n + 1) * A = (lam + ↑n * A) + A := by
          push_cast
          ring
        rw [this]
        exact h_decay _ hlam_n_pos
      calc
        volume (E_lam (lam + ↑(n + 1) * A))
            ≤ ENNReal.ofReal θ * volume (E_lam (lam + ↑n * A)) := h_step
        _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal θ ^ n * volume (E_lam lam)) := by
            gcongr
        _ = ENNReal.ofReal θ ^ (n + 1) * volume (E_lam lam) := by
            ring

/-- `ENNReal.ofReal θ ^ n = ENNReal.ofReal (θ ^ n)` for `θ ≥ 0`. -/
lemma john_nirenberg_iteration_ofReal_pow (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    ENNReal.ofReal θ ^ n = ENNReal.ofReal (θ ^ n) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ, ih, pow_succ, ← ENNReal.ofReal_mul (pow_nonneg hθ n)]

/-- Exponential domination for the discrete John-Nirenberg iteration. -/
lemma john_nirenberg_iteration_rpow_bound (θ lam A : ℝ) (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (k : ℕ) (hk : (↑k : ℝ) ≥ lam / A - 1) :
    ENNReal.ofReal (θ ^ k) ≤
      ENNReal.ofReal (1 / θ) * ENNReal.ofReal (Real.exp (-lam * (-Real.log θ / A))) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (θ ^ k : ℝ) = θ ^ (k : ℝ) from by rw [Real.rpow_natCast]]
  have h1 : θ ^ (k : ℝ) ≤ θ ^ (lam / A - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hθ_pos (le_of_lt hθ_lt) hk
  have h2 : θ ^ (lam / A - 1) = 1 / θ * Real.exp (-lam * (-Real.log θ / A)) := by
    rw [Real.rpow_def_of_pos hθ_pos]
    have h_inv : (1 : ℝ) / θ = Real.exp (-Real.log θ) := by
      rw [Real.exp_neg, Real.exp_log hθ_pos, one_div]
    rw [h_inv, ← Real.exp_add]
    congr 1
    ring
  linarith

/-- Iteration of level-set decay to exponential decay. -/
theorem john_nirenberg_iteration
    {B : Set E} {E_lam : ℝ → Set E}
    (_hB : MeasurableSet B) (_hB_fin : volume B ≠ ⊤)
    (hE_sub : ∀ lam, E_lam lam ⊆ B)
    (_hE_meas : ∀ lam, MeasurableSet (E_lam lam))
    (_hE_anti : ∀ lam₁ lam₂, lam₁ ≤ lam₂ → E_lam lam₂ ⊆ E_lam lam₁)
    {A : ℝ} (hA : 0 < A)
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (h_decay : ∀ lam : ℝ, 0 < lam → volume (E_lam (lam + A)) ≤ ENNReal.ofReal θ * volume
      (E_lam lam)) :
    ∀ lam : ℝ, 0 < lam →
      volume (E_lam lam) ≤ ENNReal.ofReal (1 / θ) * volume B *
        ENNReal.ofReal (Real.exp (-lam * (-Real.log θ / A))) := by
  let _ := _hB
  let _ := _hB_fin
  let _ := _hE_meas
  let _ := _hE_anti
  intro lam hlam
  have hlamA_pos : 0 < lam / A := div_pos hlam hA
  have hceil_ge1 : 1 ≤ ⌈lam / A⌉₊ := Nat.ceil_pos.mpr hlamA_pos
  set n := ⌈lam / A⌉₊ - 1 with hn_def
  set lam₀ := lam - ↑n * A with hlam0_def
  have hlam0_pos : 0 < lam₀ := by
    have hn_lt : (↑n : ℝ) < lam / A := by
      rw [hn_def, Nat.cast_sub hceil_ge1]
      push_cast
      linarith [Nat.ceil_lt_add_one (le_of_lt hlamA_pos)]
    have := mul_lt_mul_of_pos_right hn_lt hA
    rw [div_mul_cancel₀] at this
    · linarith
    · exact ne_of_gt hA
  have hlam_eq : lam₀ + ↑n * A = lam := by
    ring
  have h_iter := john_nirenberg_iteration_decay_iterate hA h_decay lam₀ hlam0_pos n
  rw [hlam_eq] at h_iter
  have h_sub : volume (E_lam lam₀) ≤ volume B := measure_mono (hE_sub lam₀)
  have hn_ge : (↑n : ℝ) ≥ lam / A - 1 := by
    rw [hn_def, Nat.cast_sub hceil_ge1]
    push_cast
    linarith [Nat.le_ceil (lam / A)]
  calc
    volume (E_lam lam)
        ≤ ENNReal.ofReal θ ^ n * volume (E_lam lam₀) := h_iter
    _ ≤ ENNReal.ofReal θ ^ n * volume B := by
        gcongr
    _ = ENNReal.ofReal (θ ^ n) * volume B := by
        rw [john_nirenberg_iteration_ofReal_pow θ (le_of_lt hθ_pos) n]
    _ ≤ (ENNReal.ofReal (1 / θ) * ENNReal.ofReal (Real.exp (-lam * (-Real.log θ / A)))) * volume
      B := by
        gcongr
        exact john_nirenberg_iteration_rpow_bound θ lam A hθ_pos hθ_lt n hn_ge
    _ = ENNReal.ofReal (1 / θ) * volume B * ENNReal.ofReal
      (Real.exp (-lam * (-Real.log θ / A))) := by
        ring

/-- John-Nirenberg exponential decay from a one-step decay hypothesis on pointwise level sets. -/
theorem john_nirenberg
    {u : E → ℝ} {x₀ : E} {r t A θ : ℝ}
    (_hr : 0 < r) (ht : 0 < t) (hu_meas : Measurable u)
    (hA : 0 < A) (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (h_decay : ∀ lam : ℝ, 0 < lam →
      volume ({x ∈ Metric.ball x₀ r |
        ‖u x - ⨍ y in Metric.ball x₀ r, u y ∂volume‖ > lam + A}) ≤
        ENNReal.ofReal θ *
          volume ({x ∈ Metric.ball x₀ r |
            ‖u x - ⨍ y in Metric.ball x₀ r, u y ∂volume‖ > lam})) :
    volume ({x ∈ Metric.ball x₀ r |
      ‖u x - ⨍ y in Metric.ball x₀ r, u y ∂volume‖ > t}) ≤
    ENNReal.ofReal (1 / θ) * volume (Metric.ball x₀ r) *
      ENNReal.ofReal (Real.exp (-t * (-Real.log θ / A))) := by
  let _ := _hr
  set avg := ⨍ y in Metric.ball x₀ r, u y ∂volume
  set E_lam : ℝ → Set E := fun lam => {x ∈ Metric.ball x₀ r | ‖u x - avg‖ > lam}
  have hball_meas : MeasurableSet (Metric.ball x₀ r) := measurableSet_ball
  have hE_sub : ∀ lam, E_lam lam ⊆ Metric.ball x₀ r := fun lam x hx => hx.1
  have hE_meas : ∀ lam, MeasurableSet (E_lam lam) := by
    intro lam
    exact hball_meas.inter (measurableSet_lt measurable_const ((hu_meas.sub_const avg).norm))
  have hE_anti : ∀ lam₁ lam₂, lam₁ ≤ lam₂ → E_lam lam₂ ⊆ E_lam lam₁ := by
    intro lam₁ lam₂ hle x hx
    exact ⟨hx.1, lt_of_le_of_lt hle hx.2⟩
  simpa [E_lam, avg] using
    john_nirenberg_iteration hball_meas (measure_ball_lt_top (μ := volume) (x := x₀) (r := r)).ne
      hE_sub hE_meas hE_anti hA hθ_pos hθ_lt h_decay t ht

/-- On balls staying inside `Metric.ball x₀ r`, the zero extension agrees with `u`. -/
theorem indicator_bmo_bound
    {u : E → ℝ} {x₀ : E} {r M : ℝ}
    (hu_bmo : ∀ (z : E) (s : ℝ), 0 < s → Metric.closedBall z s ⊆ Metric.ball x₀ r →
      (⨍ x in Metric.ball z s, ‖u x - ⨍ y in Metric.ball z s, u y ∂volume‖ ∂volume) ≤ M)
    (z : E) (s : ℝ) (hs : 0 < s) (hzs : Metric.closedBall z s ⊆ Metric.ball x₀ r) :
    (⨍ x in Metric.ball z s,
      ‖(Metric.ball x₀ r).indicator u x -
        ⨍ y in Metric.ball z s, (Metric.ball x₀ r).indicator u y ∂volume‖ ∂volume) ≤
      M := by
  have hball : Metric.ball z s ⊆ Metric.ball x₀ r := by
    exact Set.Subset.trans ball_subset_closedBall hzs
  have havg :
      (⨍ y in Metric.ball z s, (Metric.ball x₀ r).indicator u y ∂volume) =
        ⨍ y in Metric.ball z s, u y ∂volume := by
    apply MeasureTheory.setAverage_congr_fun isOpen_ball.measurableSet
    filter_upwards with y
    intro hy
    simp [hball hy]
  have hosc :
      (⨍ x in Metric.ball z s,
        ‖(Metric.ball x₀ r).indicator u x -
          ⨍ y in Metric.ball z s, (Metric.ball x₀ r).indicator u y ∂volume‖ ∂volume) =
        (⨍ x in Metric.ball z s, ‖u x - ⨍ y in Metric.ball z s, u y ∂volume‖ ∂volume) := by
    apply MeasureTheory.setAverage_congr_fun isOpen_ball.measurableSet
    filter_upwards with x
    intro hx
    simp [hball hx, havg]
  rw [hosc]
  exact hu_bmo z s hs hzs

/-! ## Simple Iteration Lemma (AKM, Lemma C.6) -/

/-- **Simple Iteration Lemma** (AKM, Appendix C, Lemma C.6, specialized to ξ = 2).

Suppose `ρ : ℝ → ℝ` satisfies:
1. `ρ ≥ 0` on `[1/2, 1)`,
2. `sup_{t ∈ [1/2,1)} (1-t)² ρ(t) < ∞` (finiteness of weighted supremum),
3. For all `1/2 ≤ s < t < 1`: `ρ(s) ≤ (1/2) ρ(t) + A_iter · (t - s)⁻²`

Then `ρ(1/2) ≤ CIter · A_iter`.

**Proof sketch** (following AKM):
- Let `M = sup_{t ∈ [1/2,1)} (1-t)² ρ(t)`.
- Choose `δ = 1 - (2/3)^{1/2}` and set `t = 1 - (1-δ)(1-s)` in hypothesis (3).
- Multiply by `(1-s)²` to get: `(1-s)² ρ(s) ≤ (3/4) · (1-t)² ρ(t) + δ⁻² · A_iter`.
- Take supremum: `M ≤ (3/4) M + δ⁻² · A_iter`, hence `M ≤ 4 δ⁻² A_iter`.
- Evaluate at `s = 1/2`: `ρ(1/2) ≤ 2² · M ≤ 4 · 4 · δ⁻² · A_iter ≤ CIter · A_iter`.
-/
theorem simple_iteration_lemma
    {ρ : ℝ → ℝ} {A_iter : ℝ}
    (hA_iter : 0 ≤ A_iter)
    (hρ_nonneg : ∀ t : ℝ, 1 / 2 ≤ t → t < 1 → 0 ≤ ρ t)
    (hρ_bdd : ∃ M : ℝ, ∀ t : ℝ, 1 / 2 ≤ t → t < 1 → (1 - t) ^ 2 * ρ t ≤ M)
    (hρ_contract : ∀ s t : ℝ, 1 / 2 ≤ s → s < t → t < 1 →
      ρ s ≤ 1 / 2 * ρ t + A_iter * (t - s) ⁻¹ ^ 2) :
    ρ (1 / 2) ≤ CIter * A_iter := by
  /- Proof using δ = 1/4: for s ∈ [1/2,1), set t = s + (1-s)/4 = (3s+1)/4.
     Then t-s = (1-s)/4, 1-t = 3(1-s)/4, (1-s)/(1-t) = 4/3.
     Multiplying the contraction by (1-s)² gives
       (1-s)² ρ(s) ≤ (8/9)(1-t)² ρ(t) + 16 A_iter.
     Iterating: if M bounds (1-t)² ρ(t), then (8/9)M + 16 A_iter also does.
     After n iterations the bound is (8/9)^n M + 144(1-(8/9)^n) A_iter.
     As n → ∞ this tends to 144 A_iter. So (1/2)² ρ(1/2) ≤ 144 A_iter,
     hence ρ(1/2) ≤ 576 A_iter ≤ 1024 A_iter = CIter A_iter. -/
  -- Extract M from hρ_bdd and make it nonneg
  obtain ⟨M₀, hM₀⟩ := hρ_bdd
  set M : ℝ := max M₀ 0 with hM_def
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ t : ℝ, 1 / 2 ≤ t → t < 1 → (1 - t) ^ 2 * ρ t ≤ M := by
    intro t ht1 ht2
    exact le_trans (hM₀ t ht1 ht2) (le_max_left _ _)
  -- Key one-step improvement: for any upper bound B ≥ 0 on (1-t)²ρ(t),
  -- (8/9)B + 16 A_iter is also an upper bound.
  have improvement : ∀ B : ℝ, 0 ≤ B →
      (∀ t : ℝ, 1 / 2 ≤ t → t < 1 → (1 - t) ^ 2 * ρ t ≤ B) →
      (∀ s : ℝ, 1 / 2 ≤ s → s < 1 → (1 - s) ^ 2 * ρ s ≤ 8 / 9 * B + 16 * A_iter) := by
    intro B hB_nn hB_bound s hs1 hs2
    -- Set t = (3s + 1) / 4
    set t := (3 * s + 1) / 4 with ht_def
    have ht_gt_s : s < t := by linarith
    have ht_lt_1 : t < 1 := by linarith
    have ht_ge : 1 / 2 ≤ t := by linarith
    have h1ms_pos : 0 < 1 - s := by linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    have hts_pos : 0 < t - s := by linarith
    -- Compute key ratios
    have h1mt : 1 - t = 3 / 4 * (1 - s) := by rw [ht_def]; ring
    have hts : t - s = 1 / 4 * (1 - s) := by rw [ht_def]; ring
    -- Apply the contraction hypothesis
    have hcontr := hρ_contract s t hs1 ht_gt_s ht_lt_1
    -- Multiply both sides by (1-s)²
    have hρ_s_nn : 0 ≤ ρ s := hρ_nonneg s hs1 hs2
    have hρ_t_nn : 0 ≤ ρ t := hρ_nonneg t ht_ge ht_lt_1
    -- (1-s)² ρ(s) ≤ (1-s)² ((1/2) ρ(t) + A_iter (t-s)⁻²)
    have step1 : (1 - s) ^ 2 * ρ s ≤
        (1 - s) ^ 2 * (1 / 2 * ρ t + A_iter * (t - s)⁻¹ ^ 2) := by
      exact mul_le_mul_of_nonneg_left hcontr (sq_nonneg _)
    -- (1-s)² · (t-s)⁻¹² = 16
    have hprod1 : (1 - s) ^ 2 * ((t - s)⁻¹ ^ 2) = 16 := by
      rw [hts]
      have : 1 / 4 * (1 - s) ≠ 0 := by positivity
      field_simp
      ring
    -- Also (1-s)² · (1/2) ρ(t) = (1/2) ((1-s)/(1-t))² (1-t)² ρ(t)
    -- = (1/2)(4/3)²(1-t)² ρ(t) = (8/9)(1-t)² ρ(t)
    have hratio : (1 - s) ^ 2 * (1 / 2 * ρ t) = 8 / 9 * ((1 - t) ^ 2 * ρ t) := by
      rw [h1mt]; ring
    -- Combine
    calc (1 - s) ^ 2 * ρ s
        ≤ (1 - s) ^ 2 * (1 / 2 * ρ t + A_iter * (t - s)⁻¹ ^ 2) := step1
      _ = (1 - s) ^ 2 * (1 / 2 * ρ t) + A_iter * ((1 - s) ^ 2 * (t - s)⁻¹ ^ 2) := by ring
      _ = 8 / 9 * ((1 - t) ^ 2 * ρ t) + A_iter * 16 := by rw [hratio, hprod1]
      _ ≤ 8 / 9 * B + 16 * A_iter := by
          have := hB_bound t ht_ge ht_lt_1
          nlinarith
  -- Iterate the improvement n times: after n steps the bound is
  -- (8/9)^n M + 144(1 - (8/9)^n) A_iter
  -- Define the iterated bound
  let bound : ℕ → ℝ := fun n => (8 / 9) ^ n * M + (1 - (8 / 9) ^ n) * (144 * A_iter)
  have hbound_nn : ∀ n, 0 ≤ bound n := by
    intro n
    have h89 : (0 : ℝ) ≤ (8 / 9) ^ n := by positivity
    have h89_le1 : (8 / 9 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith [mul_nonneg h89 hM_nn]
  -- Show that bound n is an upper bound for all n
  have hbound_is_bound : ∀ n, ∀ t : ℝ, 1 / 2 ≤ t → t < 1 →
      (1 - t) ^ 2 * ρ t ≤ bound n := by
    intro n
    induction n with
    | zero =>
      intro t ht1 ht2
      simp only [bound, pow_zero, one_mul, sub_self, zero_mul, add_zero]
      exact hM_bound t ht1 ht2
    | succ n ih =>
      intro s hs1 hs2
      have him := improvement (bound n) (hbound_nn n) ih s hs1 hs2
      -- Need: 8/9 * bound n + 16 * A_iter ≤ bound (n+1)
      -- bound (n+1) = (8/9)^(n+1) M + (1 - (8/9)^(n+1)) * 144 * A_iter
      -- 8/9 * bound n + 16 * A_iter
      --   = 8/9 * ((8/9)^n M + (1-(8/9)^n) * 144 A_iter) + 16 A_iter
      --   = (8/9)^(n+1) M + (8/9)(1-(8/9)^n) * 144 A_iter + 16 A_iter
      --   = (8/9)^(n+1) M + (8/9 - (8/9)^(n+1)) * 144 A_iter + 16 A_iter
      --   = (8/9)^(n+1) M + (8/9)*144 A_iter - (8/9)^(n+1)*144 A_iter + 16 A_iter
      --   = (8/9)^(n+1) M + 128 A_iter + 16 A_iter - (8/9)^(n+1) * 144 A_iter
      --   = (8/9)^(n+1) M + 144 A_iter - (8/9)^(n+1) * 144 A_iter
      --   = (8/9)^(n+1) M + (1 - (8/9)^(n+1)) * 144 A_iter = bound (n+1) ✓
      suffices 8 / 9 * bound n + 16 * A_iter = bound (n + 1) by linarith
      change 8 / 9 * ((8 / 9) ^ n * M + (1 - (8 / 9) ^ n) * (144 * A_iter)) + 16 * A_iter =
        (8 / 9) ^ (n + 1) * M + (1 - (8 / 9) ^ (n + 1)) * (144 * A_iter)
      rw [pow_succ]
      ring
  -- ρ(1/2) ≤ 4 * bound n for all n
  have hρ_le_4bound : ∀ n, ρ (1 / 2) ≤ 4 * bound n := by
    intro n
    have h12 : (1 : ℝ) / 2 ≤ 1 / 2 := le_refl _
    have h12_lt : (1 : ℝ) / 2 < 1 := by norm_num
    have := hbound_is_bound n (1 / 2) h12 h12_lt
    -- (1 - 1/2)² ρ(1/2) ≤ bound n, i.e., (1/4) ρ(1/2) ≤ bound n
    have h14 : (1 - 1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [h14] at this
    -- ρ(1/2) ≤ 4 * bound n
    have hρ12_nn : 0 ≤ ρ (1 / 2) := hρ_nonneg (1 / 2) h12 h12_lt
    linarith
  -- Now: bound n → 144 * A_iter as n → ∞ (since (8/9)^n → 0)
  -- We need: ρ(1/2) ≤ 576 * A_iter
  -- Use: for all ε > 0, exists n such that bound n ≤ 144 * A_iter + ε
  -- Then ρ(1/2) ≤ 4 * (144 * A_iter + ε) = 576 * A_iter + 4ε
  -- Since ε arbitrary, ρ(1/2) ≤ 576 * A_iter
  suffices h576 : ρ (1 / 2) ≤ 576 * A_iter by
    calc ρ (1 / 2) ≤ 576 * A_iter := h576
      _ ≤ CIter * A_iter := by unfold CIter; nlinarith [hA_iter]
  -- Prove via le_of_forall_pos_lt_add
  rw [show (576 : ℝ) * A_iter = 4 * (144 * A_iter) from by ring]
  apply le_of_forall_pos_lt_add
  intro ε hε
  -- Find n such that (8/9)^n * M < ε / 4
  have h89_lt : (8 : ℝ) / 9 < 1 := by norm_num
  have h89_nn : (0 : ℝ) ≤ 8 / 9 := by norm_num
  have hε4 : (0 : ℝ) < ε / 4 := by linarith
  have htend : Filter.Tendsto (fun n => (8 / 9 : ℝ) ^ n * M) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one h89_nn h89_lt).mul_const M
    rwa [zero_mul] at this
  rw [tendsto_atTop_nhds] at htend
  obtain ⟨N, hN⟩ := htend (Set.Iio (ε / 4)) (show (0 : ℝ) ∈ Set.Iio (ε / 4) from hε4)
    isOpen_Iio
  have hN' : (8 / 9) ^ N * M < ε / 4 := hN N (le_refl _)
  -- bound N ≤ (8/9)^N * M + 144 * A_iter
  have hboundN : bound N ≤ (8 / 9) ^ N * M + 144 * A_iter := by
    change (8 / 9) ^ N * M + (1 - (8 / 9) ^ N) * (144 * A_iter) ≤
      (8 / 9) ^ N * M + 144 * A_iter
    nlinarith [pow_nonneg h89_nn N, hA_iter]
  calc ρ (1 / 2)
      ≤ 4 * bound N := hρ_le_4bound N
    _ ≤ 4 * ((8 / 9) ^ N * M + 144 * A_iter) := by nlinarith
    _ < 4 * (ε / 4 + 144 * A_iter) := by nlinarith
    _ = 4 * (144 * A_iter) + ε := by ring

/-! ## Vitali Covering Lemma -/

/-- Vitali covering lemma (5r-covering): from any family of balls, one can extract a
disjoint subfamily such that the 5× enlargements cover the union, and every original
ball meets a selected ball of at least half its radius. -/
theorem vitali_covering_lemma
    {ι : Type*} {x : ι → E} {r : ι → ℝ}
    (hr_pos : ∀ i, 0 < r i)
    (hr_bdd : BddAbove (Set.range r))
    (hfin : (⋃ i, Metric.ball (x i) (r i)).Nonempty) :
    ∃ S : Set ι, S.Countable ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        Disjoint (Metric.ball (x i) (r i)) (Metric.ball (x j) (r j))) ∧
      (∀ i, ∃ j ∈ S,
        (Metric.ball (x i) (r i) ∩ Metric.ball (x j) (r j)).Nonempty ∧ r i ≤ 2 * r j) ∧
      (⋃ i, Metric.ball (x i) (r i)) ⊆ ⋃ i ∈ S, Metric.ball (x i) (5 * r i) := by
  classical
  let _ := hfin
  let t : Set ι := Set.univ
  obtain ⟨R, hR⟩ := hr_bdd
  rcases
      Vitali.exists_disjoint_subfamily_covering_enlargement
        (fun i => Metric.ball (x i) (r i)) t r 2 (by norm_num)
        (fun i _ => (hr_pos i).le) R (by
          intro i hi
          exact hR (Set.mem_range_self i)) (fun i _ =>
            nonempty_ball.2 (hr_pos i))
    with ⟨S, _, hS_disj, hS_hit⟩
  have hS_ball_disj : S.PairwiseDisjoint (fun i => Metric.ball (x i) (r i)) := by
    exact hS_disj
  have hS_count : S.Countable := by
    exact hS_ball_disj.countable_of_isOpen
      (fun i _ => isOpen_ball)
      (fun i _ => nonempty_ball.2 (hr_pos i))
  refine ⟨S, hS_count, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    exact hS_ball_disj hi hj hij
  · intro i
    rcases hS_hit i (by simp [t]) with ⟨j, hjS, hij, hrad⟩
    exact ⟨j, hjS, hij, hrad⟩
  · intro y hy
    rcases Set.mem_iUnion.1 hy with ⟨i, hyi⟩
    rcases hS_hit i (by simp [t]) with ⟨j, hjS, hij, hrad⟩
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hjS, ?_⟩⟩
    rcases hij with ⟨z, hzi, hzj⟩
    have hyj : dist y (x j) < 5 * r j := by
      calc
        dist y (x j) ≤ dist y (x i) + dist (x i) z + dist z (x j) :=
          dist_triangle4 y (x i) z (x j)
        _ < r i + r i + r j := by
          have h1 : dist y (x i) < r i := by simpa [Metric.mem_ball] using hyi
          have h2 : dist (x i) z < r i := by rw [dist_comm]; simpa [Metric.mem_ball] using hzi
          have h3 : dist z (x j) < r j := by simpa [Metric.mem_ball] using hzj
          linarith
        _ ≤ 5 * r j := by linarith
    exact hyj


lemma volumeReal_ball_eq (x : E) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) = r ^ d * volume.real (Metric.ball (0 : E) 1) := by
  by_cases hd : d = 0
  · subst hd
    have hballx : Metric.ball x r = Set.univ := by
      ext y
      have hyx : y = x := Subsingleton.elim _ _
      simp [Metric.mem_ball, hyx, hr]
    have hball0 : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
      ext y
      have hy0 : y = (0 : EuclideanSpace ℝ (Fin 0)) := Subsingleton.elim _ _
      simp [Metric.mem_ball, hy0]
    rw [hballx, hball0]
    simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) <| by
      simpa [finrank_euclideanSpace] using hdpos
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball (μ := volume) x r,
      Measure.addHaar_real_closedBall (μ := volume) x hr.le]
    simp [finrank_euclideanSpace]

lemma volumeReal_ball_halves (x : E) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) = (2 : ℝ) ^ d * volume.real (Metric.ball x (r / 2)) := by
  rw [volumeReal_ball_eq x hr, volumeReal_ball_eq x (by positivity)]
  have hr_eq : r ^ d = ((2 : ℝ) * (r / 2)) ^ d := by
    congr 1
    ring
  rw [hr_eq, mul_pow]
  ring

lemma JNBall.volumeReal_fivefold {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    volume.real b.fivefold = (5 : ℝ) ^ d * volume.real b.carrier := by
  rw [JNBall.carrier, JNBall.fivefold,
    volumeReal_ball_eq b.center (mul_pos (by norm_num : (0:ℝ) < 5) b.radius_pos),
    volumeReal_ball_eq b.center b.radius_pos]
  rw [mul_pow]
  ring

lemma JNBall.volume_fivefold {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    volume b.fivefold = ENNReal.ofReal ((5 : ℝ) ^ d) * volume b.carrier := by
  have hleft : volume b.fivefold ≠ ⊤ := measure_ball_lt_top.ne
  have hright : ENNReal.ofReal ((5 : ℝ) ^ d) * volume b.carrier ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  rw [← ENNReal.toReal_eq_toReal_iff' hleft hright]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (5:ℝ) ^ d)]
  exact b.volumeReal_fivefold

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/Oscillation/BMO.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/Oscillation/Campanato.lean ======
section


/-!
# Chapter 02: Campanato and Holder Theory

This module packages the Campanato seminorm machinery and the equivalence with
Holder regularity.
-/

noncomputable section


open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Campanato Characterization of Hölder Spaces -/

/-- Admissible sub-balls of `Metric.ball x₀ R` for the Campanato seminorm. -/
def CampanatoBall (x₀ : E) (R : ℝ) :=
  {p : E × ℝ // 0 < p.2 ∧ p.2 ≤ R ∧ Metric.ball p.1 p.2 ⊆ Metric.ball x₀ R}

namespace CampanatoBall

def center {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : E := b.1.1

def radius {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : ℝ := b.1.2

lemma radius_pos {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : 0 < b.radius := b.2.1

lemma radius_le {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : b.radius ≤ R := b.2.2.1

lemma subset_ball {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) :
    Metric.ball b.center b.radius ⊆ Metric.ball x₀ R := b.2.2.2

end CampanatoBall

/-- The Campanato seminorm on a ball B_R(x₀):
sup_{B ⊆ B_R} ⨍_B |u - (u)_B|. -/
noncomputable def campanatoBallValue
    (u : E → ℝ) (α : ℝ) {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : ℝ :=
  (CampanatoBall.radius b)⁻¹ ^ α *
    ⨍ x in Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b),
      |u x - ⨍ z in Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b), u z| ∂volume

noncomputable def campanatoSeminorm (u : E → ℝ) (x₀ : E) (R : ℝ) (α : ℝ) : ℝ :=
  sSup (Set.range (campanatoBallValue u α (x₀ := x₀) (R := R)))

lemma campanatoBallValue_nonneg
    {u : E → ℝ} {α : ℝ} {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) :
    0 ≤ campanatoBallValue u α b := by
  rcases b with ⟨⟨x, r⟩, ⟨hr, hrR, hsub⟩⟩
  unfold campanatoBallValue
  have hAvg_nonneg :
      0 ≤ ⨍ y in Metric.ball x r,
          |u y - ⨍ z in Metric.ball x r, u z| ∂volume := by
    rw [MeasureTheory.setAverage_eq]
    refine mul_nonneg ?_ ?_
    · positivity
    · exact MeasureTheory.setIntegral_nonneg measurableSet_ball fun y hy ↦ abs_nonneg _
  exact mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _) hAvg_nonneg

/-- Expanded local form of a Campanato bound on `Metric.ball x₀ R`. -/
def HasCampanatoBound (u : E → ℝ) (x₀ : E) (R α C : ℝ) : Prop :=
  ∀ b : CampanatoBall x₀ R,
    IntegrableOn u (Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b)) volume ∧
      campanatoBallValue u α b ≤ C

noncomputable def dyadicBallAverage (u : E → ℝ) (x : E) (ρ : ℝ) (n : ℕ) : ℝ :=
  ⨍ z in Metric.ball x (ρ / (2 : ℝ) ^ n), u z ∂volume

lemma HasCampanatoBound.integrableOn
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C) (b : CampanatoBall x₀ R) :
    IntegrableOn u (Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b)) volume :=
  (hcamp b).1

lemma HasCampanatoBound.ballValue_le
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C) (b : CampanatoBall x₀ R) :
    campanatoBallValue u α b ≤ C :=
  (hcamp b).2

lemma HasCampanatoBound.campanatoSeminorm_le
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C) (hR : 0 < R) :
    campanatoSeminorm u x₀ R α ≤ C := by
  let f : CampanatoBall x₀ R → ℝ := campanatoBallValue u α
  have hS_bdd : BddAbove (Set.range f) := ⟨C, by
    rintro t ⟨b, rfl⟩
    exact hcamp.ballValue_le b⟩
  have hS_nonempty : (Set.range f).Nonempty := by
    have hhalf : 0 < R / 2 := by positivity
    let b : CampanatoBall x₀ R :=
      ⟨(x₀, R / 2), ⟨hhalf, by linarith, Metric.ball_subset_ball (by linarith)⟩⟩
    exact ⟨f b, ⟨b, rfl⟩⟩
  simpa [campanatoSeminorm, f] using (csSup_le_iff hS_bdd hS_nonempty).2 (by
    rintro t ⟨b, rfl⟩
    exact hcamp.ballValue_le b)

lemma HasCampanatoBound.nonneg
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (_hα : 0 < α) (hR : 0 < R) (hcamp : HasCampanatoBound u x₀ R α C) :
    0 ≤ C := by
  let _ := _hα
  let b : CampanatoBall x₀ R := ⟨(x₀, R), ⟨hR, le_rfl, Set.Subset.rfl⟩⟩
  exact (campanatoBallValue_nonneg b).trans (hcamp.ballValue_le b)

/-- A conservative Hölder constant extracted from a Campanato bound. -/
noncomputable def CCampanatoHolder (d : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (d + 3) / (1 - (2 : ℝ) ^ (-α))

lemma closedBall_ae_eq_ball_of_pos (x : E) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall x r =ᵐ[volume] Metric.ball x r := by
  by_cases hd : d = 0
  · subst hd
    have hball : Metric.ball x r = Set.univ := by
      ext y
      have hyx : y = x := Subsingleton.elim _ _
      simp [Metric.mem_ball, hyx, hr]
    have hclosed : Metric.closedBall x r = Set.univ := by
      ext y
      have hyx : y = x := Subsingleton.elim _ _
      simp [Metric.mem_closedBall, hyx, hr.le]
    simp [hball, hclosed]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) <| by
      simpa [finrank_euclideanSpace] using hdpos
    refine (ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall ?_
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
    simpa using le_of_eq (Measure.addHaar_closedBall_eq_addHaar_ball (μ := volume) x r)

lemma setAverage_closedBall_eq_ball_of_pos
    {u : E → ℝ} (x : E) {r : ℝ} (hr : 0 < r) :
    ⨍ z in Metric.closedBall x r, u z ∂volume = ⨍ z in Metric.ball x r, u z ∂volume := by
  exact MeasureTheory.setAverage_congr (closedBall_ae_eq_ball_of_pos x hr)

lemma tendsto_dyadic_radius_nhdsWithin_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => ρ / (2 : ℝ) ^ n) atTop (𝓝[>] 0) := by
  refine (tendsto_nhdsWithin_iff).2 ?_
  refine ⟨?_, Eventually.of_forall ?_⟩
  · have hpow :
        Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, one_div, inv_pow, mul_assoc, mul_left_comm, mul_comm] using
      hpow.const_mul ρ
  · intro n
    show ρ / (2 : ℝ) ^ n ∈ Set.Ioi (0 : ℝ)
    simpa [Set.mem_Ioi] using (show 0 < ρ / (2 : ℝ) ^ n by positivity)

lemma ball_subset_ball_of_mem_ball_half
    {x₀ x : E} {R r : ℝ}
    (hx : x ∈ Metric.ball x₀ (R / 2)) (_hr : 0 ≤ r) (hrR : r ≤ R / 2) :
    Metric.ball x r ⊆ Metric.ball x₀ R := by
  let _ := _hr
  intro z hz
  have hx' : dist x x₀ < R / 2 := by simpa using hx
  have hz' : dist z x < r := by simpa using hz
  refine Metric.mem_ball.mpr ?_
  calc
    dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle _ _ _
    _ < r + R / 2 := by linarith
    _ ≤ R := by linarith

lemma closedBall_subset_ball_of_mem_ball_half
    {x₀ x : E} {R r : ℝ}
    (hx : x ∈ Metric.ball x₀ (R / 2)) (_hr : 0 ≤ r) (hrR : r ≤ R / 2) :
    Metric.closedBall x r ⊆ Metric.ball x₀ R := by
  let _ := _hr
  intro z hz
  have hx' : dist x x₀ < R / 2 := by simpa using hx
  have hz' : dist z x ≤ r := by simpa using hz
  refine Metric.mem_ball.mpr ?_
  calc
    dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle _ _ _
    _ < r + R / 2 := by linarith
    _ ≤ R := by linarith

lemma hasCampanatoBound_of_ballSubset
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    {x : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.ball x r ⊆ Metric.ball x₀ R) :
    IntegrableOn u (Metric.ball x r) volume ∧
      r⁻¹ ^ α *
          ⨍ z in Metric.ball x r,
            |u z - ⨍ w in Metric.ball x r, u w| ∂volume
        ≤ C := by
  let b : CampanatoBall x₀ R := ⟨(x, r), ⟨hr, hrR, hsub⟩⟩
  exact hcamp b

lemma le_mul_rpow_of_inv_rpow_mul_le
    {a C r α : ℝ} (hr : 0 < r)
    (h : r⁻¹ ^ α * a ≤ C) :
    a ≤ C * r ^ α := by
  have hrpow_nonneg : 0 ≤ r ^ α := Real.rpow_nonneg hr.le _
  have hrpow_ne : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have h' := mul_le_mul_of_nonneg_left h hrpow_nonneg
  calc
    a = (r ^ α * (r⁻¹ ^ α)) * a := by
      rw [Real.inv_rpow hr.le, mul_inv_cancel₀ hrpow_ne, one_mul]
    _ = r ^ α * (r⁻¹ ^ α * a) := by ring
    _ ≤ r ^ α * C := h'
    _ = C * r ^ α := by ring

lemma abs_ballAverage_half_sub_ballAverage_le
    {u : E → ℝ} {x : E} {r : ℝ}
    (hr : 0 < r)
    (hu_int : IntegrableOn u (Metric.ball x r) volume) :
    |⨍ z in Metric.ball x (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d *
        ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume := by
  let S : Set E := Metric.ball x (r / 2)
  let B : Set E := Metric.ball x r
  let avg : ℝ := ⨍ w in B, u w ∂volume
  have hSsub : S ⊆ B := by
    intro z hz
    have hz' : dist z x < r / 2 := by simpa [S] using hz
    simpa [B] using (lt_of_lt_of_le hz' (by linarith))
  have hSfin : volume S ≠ ∞ := by
    simpa [S] using (measure_ball_lt_top (μ := volume) (x := x) (r := r / 2)).ne
  have hBfin : volume B ≠ ∞ := by
    simpa [B] using (measure_ball_lt_top (μ := volume) (x := x) (r := r)).ne
  have hS0 : volume S ≠ 0 := by
    simpa [S] using (measure_ball_pos (μ := volume) x (by positivity)).ne'
  have hB0 : volume B ≠ 0 := by
    simpa [B] using (measure_ball_pos (μ := volume) x hr).ne'
  have hSreal0 : volume.real S ≠ 0 := (MeasureTheory.measureReal_ne_zero_iff hSfin).2 hS0
  have hBreal0 : volume.real B ≠ 0 := (MeasureTheory.measureReal_ne_zero_iff hBfin).2 hB0
  have huS_int : IntegrableOn u S volume := hu_int.mono_set hSsub
  have hsub_int : IntegrableOn (fun z => u z - avg) S volume :=
    huS_int.sub (integrableOn_const hSfin)
  have habsB_int : IntegrableOn (fun z => |u z - avg|) B volume := by
    change Integrable (fun z => ‖u z - avg‖) (volume.restrict B)
    exact (hu_int.sub (integrableOn_const hBfin)).norm
  have hdiff :
      (⨍ z in S, u z ∂volume) - avg = ⨍ z in S, (u z - avg) ∂volume := by
    rw [MeasureTheory.setAverage_eq (μ := volume) (f := u) (s := S),
      MeasureTheory.setAverage_eq (μ := volume) (f := fun z => u z - avg) (s := S)]
    rw [integral_sub huS_int (integrableOn_const hSfin),
      MeasureTheory.setIntegral_const avg]
    simp [smul_eq_mul]
    field_simp [hSreal0]
  have hnorm :
      |⨍ z in S, (u z - avg) ∂volume|
        ≤ ⨍ z in S, |u z - avg| ∂volume := by
    have hnorm' :
        |∫ z in S, (u z - avg) ∂volume| ≤ ∫ z in S, |u z - avg| ∂volume := by
      simpa [Real.norm_eq_abs, avg] using
        (norm_integral_le_integral_norm (fun z => u z - avg) :
          ‖∫ z in S, (u z - avg) ∂volume‖ ≤ ∫ z in S, ‖u z - avg‖ ∂volume)
    have hSreal_inv_nonneg : 0 ≤ (volume.real S)⁻¹ := by positivity
    have hnorm'' := mul_le_mul_of_nonneg_left hnorm' hSreal_inv_nonneg
    calc
      |⨍ z in S, (u z - avg) ∂volume|
          = (volume.real S)⁻¹ * |∫ z in S, (u z - avg) ∂volume| := by
              rw [MeasureTheory.setAverage_eq, smul_eq_mul, abs_mul, abs_inv,
                abs_of_nonneg MeasureTheory.measureReal_nonneg]
      _ ≤ (volume.real S)⁻¹ * ∫ z in S, |u z - avg| ∂volume := hnorm''
      _ = ⨍ z in S, |u z - avg| ∂volume := by
            rw [MeasureTheory.setAverage_eq, smul_eq_mul]
  have hmono :
      ∫ z in S, |u z - avg| ∂volume ≤ ∫ z in B, |u z - avg| ∂volume := by
    exact MeasureTheory.setIntegral_mono_set habsB_int
      (Filter.Eventually.of_forall fun z => abs_nonneg (u z - avg))
      (Filter.Eventually.of_forall hSsub)
  have hvol :
      volume.real B = (2 : ℝ) ^ d * volume.real S := by
    simpa [S, B] using volumeReal_ball_halves x hr
  calc
    |⨍ z in S, u z ∂volume - avg|
        = |⨍ z in S, (u z - avg) ∂volume| := by rw [hdiff]
    _ ≤ ⨍ z in S, |u z - avg| ∂volume := hnorm
    _ = (volume.real S)⁻¹ * ∫ z in S, |u z - avg| ∂volume := by
      rw [MeasureTheory.setAverage_eq (μ := volume) (f := fun z => |u z - avg|) (s := S),
        smul_eq_mul]
    _ ≤ (volume.real S)⁻¹ * ∫ z in B, |u z - avg| ∂volume := by
      gcongr
    _ = (2 : ℝ) ^ d * ((volume.real B)⁻¹ * ∫ z in B, |u z - avg| ∂volume) := by
      rw [hvol]
      field_simp [hSreal0, hBreal0]
    _ = (2 : ℝ) ^ d * ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume := by
      simp [B, avg, MeasureTheory.setAverage_eq, smul_eq_mul]

lemma abs_halfSubballAverage_sub_ballAverage_le
    {u : E → ℝ} {x c : E} {r : ℝ}
    (hr : 0 < r)
    (hsub : Metric.ball c (r / 2) ⊆ Metric.ball x r)
    (hu_int : IntegrableOn u (Metric.ball x r) volume) :
    |⨍ z in Metric.ball c (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d *
        ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume := by
  let S : Set E := Metric.ball c (r / 2)
  let B : Set E := Metric.ball x r
  let avg : ℝ := ⨍ w in B, u w ∂volume
  have hSfin : volume S ≠ ∞ := by
    simpa [S] using (measure_ball_lt_top (μ := volume) (x := c) (r := r / 2)).ne
  have hBfin : volume B ≠ ∞ := by
    simpa [B] using (measure_ball_lt_top (μ := volume) (x := x) (r := r)).ne
  have hS0 : volume S ≠ 0 := by
    simpa [S] using (measure_ball_pos (μ := volume) c (by positivity)).ne'
  have hB0 : volume B ≠ 0 := by
    simpa [B] using (measure_ball_pos (μ := volume) x hr).ne'
  have hSreal0 : volume.real S ≠ 0 := (MeasureTheory.measureReal_ne_zero_iff hSfin).2 hS0
  have hBreal0 : volume.real B ≠ 0 := (MeasureTheory.measureReal_ne_zero_iff hBfin).2 hB0
  have huS_int : IntegrableOn u S volume := hu_int.mono_set hsub
  have hdiff :
      (⨍ z in S, u z ∂volume) - avg = ⨍ z in S, (u z - avg) ∂volume := by
    rw [MeasureTheory.setAverage_eq (μ := volume) (f := u) (s := S),
      MeasureTheory.setAverage_eq (μ := volume) (f := fun z => u z - avg) (s := S)]
    rw [integral_sub huS_int (integrableOn_const hSfin),
      MeasureTheory.setIntegral_const avg]
    simp [smul_eq_mul]
    field_simp [hSreal0]
  have hnorm :
      |⨍ z in S, (u z - avg) ∂volume|
        ≤ ⨍ z in S, |u z - avg| ∂volume := by
    have hnorm' :
        |∫ z in S, (u z - avg) ∂volume| ≤ ∫ z in S, |u z - avg| ∂volume := by
      simpa [Real.norm_eq_abs, avg] using
        (norm_integral_le_integral_norm (fun z => u z - avg) :
          ‖∫ z in S, (u z - avg) ∂volume‖ ≤ ∫ z in S, ‖u z - avg‖ ∂volume)
    have hSreal_inv_nonneg : 0 ≤ (volume.real S)⁻¹ := by positivity
    have hnorm'' := mul_le_mul_of_nonneg_left hnorm' hSreal_inv_nonneg
    calc
      |⨍ z in S, (u z - avg) ∂volume|
          = (volume.real S)⁻¹ * |∫ z in S, (u z - avg) ∂volume| := by
              rw [MeasureTheory.setAverage_eq, smul_eq_mul, abs_mul, abs_inv,
                abs_of_nonneg MeasureTheory.measureReal_nonneg]
      _ ≤ (volume.real S)⁻¹ * ∫ z in S, |u z - avg| ∂volume := hnorm''
      _ = ⨍ z in S, |u z - avg| ∂volume := by
            rw [MeasureTheory.setAverage_eq, smul_eq_mul]
  have habsB_int : IntegrableOn (fun z => |u z - avg|) B volume := by
    change Integrable (fun z => ‖u z - avg‖) (volume.restrict B)
    exact (hu_int.sub (integrableOn_const hBfin)).norm
  have hmono :
      ∫ z in S, |u z - avg| ∂volume ≤ ∫ z in B, |u z - avg| ∂volume := by
    exact MeasureTheory.setIntegral_mono_set habsB_int
      (Filter.Eventually.of_forall fun z => abs_nonneg (u z - avg))
      (Filter.Eventually.of_forall hsub)
  have hvol :
      volume.real B = (2 : ℝ) ^ d * volume.real S := by
    rw [show B = Metric.ball x r by rfl, show S = Metric.ball c (r / 2) by rfl]
    rw [volumeReal_ball_eq x hr, volumeReal_ball_eq c (by positivity)]
    have hr_eq : r ^ d = ((2 : ℝ) * (r / 2)) ^ d := by
      congr 1
      ring
    rw [hr_eq, mul_pow]
    ring
  calc
    |⨍ z in S, u z ∂volume - avg|
        = |⨍ z in S, (u z - avg) ∂volume| := by rw [hdiff]
    _ ≤ ⨍ z in S, |u z - avg| ∂volume := hnorm
    _ = (volume.real S)⁻¹ * ∫ z in S, |u z - avg| ∂volume := by
      rw [MeasureTheory.setAverage_eq (μ := volume) (f := fun z => |u z - avg|) (s := S),
        smul_eq_mul]
    _ ≤ (volume.real S)⁻¹ * ∫ z in B, |u z - avg| ∂volume := by
      gcongr
    _ = (2 : ℝ) ^ d * ((volume.real B)⁻¹ * ∫ z in B, |u z - avg| ∂volume) := by
      rw [hvol]
      field_simp [hSreal0, hBreal0]
    _ = (2 : ℝ) ^ d * ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume := by
      simp [B, avg, MeasureTheory.setAverage_eq, smul_eq_mul]

lemma ballAverage_sub_ballAverage_sameRadius_le_campanato
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    {x y : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hxy : dist x y ≤ r)
    (hxsub : Metric.ball x r ⊆ Metric.ball x₀ R)
    (hysub : Metric.ball y r ⊆ Metric.ball x₀ R) :
    |⨍ z in Metric.ball x r, u z ∂volume - ⨍ z in Metric.ball y r, u z ∂volume|
      ≤ (2 : ℝ) ^ (d + 1) * C * r ^ α := by
  let c : E := midpoint ℝ x y
  have hcx : dist c x ≤ r / 2 := by
    calc
      dist c x = dist (midpoint ℝ x y) x := rfl
      _ = (1 / 2 : ℝ) * dist x y := by
          rw [dist_midpoint_left (𝕜 := ℝ)]
          rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
          ring
      _ = dist x y / 2 := by ring
      _ ≤ r / 2 := by linarith
  have hcy : dist c y ≤ r / 2 := by
    calc
      dist c y = dist (midpoint ℝ x y) y := rfl
      _ = (1 / 2 : ℝ) * dist x y := by
          rw [dist_midpoint_right (𝕜 := ℝ)]
          rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
          ring
      _ = dist x y / 2 := by ring
      _ ≤ r / 2 := by linarith
  have hsubx : Metric.ball c (r / 2) ⊆ Metric.ball x r := by
    intro z hz
    have hz' : dist z c < r / 2 := by simpa [c] using hz
    refine Metric.mem_ball.mpr <| lt_of_le_of_lt (dist_triangle z c x) ?_
    linarith
  have hsuby : Metric.ball c (r / 2) ⊆ Metric.ball y r := by
    intro z hz
    have hz' : dist z c < r / 2 := by simpa [c] using hz
    refine Metric.mem_ball.mpr <| lt_of_le_of_lt (dist_triangle z c y) ?_
    linarith
  rcases hasCampanatoBound_of_ballSubset hcamp hr hrR hxsub with ⟨hx_int, hx_ball⟩
  rcases hasCampanatoBound_of_ballSubset hcamp hr hrR hysub with ⟨hy_int, hy_ball⟩
  have hoscx :
      ⨍ z in Metric.ball x r,
          |u z - ⨍ w in Metric.ball x r, u w| ∂volume
        ≤ C * r ^ α :=
    le_mul_rpow_of_inv_rpow_mul_le hr hx_ball
  have hoscy :
      ⨍ z in Metric.ball y r,
          |u z - ⨍ w in Metric.ball y r, u w| ∂volume
        ≤ C * r ^ α :=
    le_mul_rpow_of_inv_rpow_mul_le hr hy_ball
  calc
    |⨍ z in Metric.ball x r, u z ∂volume - ⨍ z in Metric.ball y r, u z ∂volume|
      ≤ |⨍ z in Metric.ball x r, u z ∂volume - ⨍ z in Metric.ball c (r / 2), u z ∂volume| +
          |⨍ z in Metric.ball c (r / 2), u z ∂volume - ⨍ z in Metric.ball y r, u z ∂volume| := by
        have := abs_sub_le
          (⨍ z in Metric.ball x r, u z ∂volume)
          (⨍ z in Metric.ball c (r / 2), u z ∂volume)
          (⨍ z in Metric.ball y r, u z ∂volume)
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    _ ≤ (2 : ℝ) ^ d * ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume +
          (2 : ℝ) ^ d * ⨍ z in Metric.ball y r, |u z - ⨍ w in Metric.ball y r, u w| ∂volume := by
        gcongr
        · simpa [abs_sub_comm] using abs_halfSubballAverage_sub_ballAverage_le hr hsubx hx_int
        · simpa using abs_halfSubballAverage_sub_ballAverage_le hr hsuby hy_int
    _ ≤ (2 : ℝ) ^ d * (C * r ^ α) + (2 : ℝ) ^ d * (C * r ^ α) := by
        gcongr
    _ = (2 : ℝ) ^ (d + 1) * C * r ^ α := by
        ring

lemma dyadicBallAverage_step_le_campanato
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R)
    (n : ℕ) :
    |dyadicBallAverage u x ρ n - dyadicBallAverage u x ρ (n + 1)|
      ≤ (2 : ℝ) ^ d * C * (ρ / (2 : ℝ) ^ n) ^ α := by
  have hr : 0 < ρ / (2 : ℝ) ^ n := by positivity
  have hrR : ρ / (2 : ℝ) ^ n ≤ R := by
    calc
      ρ / (2 : ℝ) ^ n ≤ ρ := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
          exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        exact div_le_self hρ.le hpow
      _ ≤ R := hρR
  have hsubn : Metric.ball x (ρ / (2 : ℝ) ^ n) ⊆ Metric.ball x₀ R := by
    refine Set.Subset.trans ?_ hsub
    exact Metric.ball_subset_ball (by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      exact div_le_self hρ.le hpow)
  rcases hasCampanatoBound_of_ballSubset hcamp hr hrR hsubn with ⟨hu_int, hball⟩
  have hosc :
      ⨍ z in Metric.ball x (ρ / (2 : ℝ) ^ n),
          |u z - ⨍ w in Metric.ball x (ρ / (2 : ℝ) ^ n), u w| ∂volume
        ≤ C * (ρ / (2 : ℝ) ^ n) ^ α :=
    le_mul_rpow_of_inv_rpow_mul_le hr hball
  calc
    |dyadicBallAverage u x ρ n - dyadicBallAverage u x ρ (n + 1)|
      ≤ (2 : ℝ) ^ d *
          ⨍ z in Metric.ball x (ρ / (2 : ℝ) ^ n),
            |u z - ⨍ w in Metric.ball x (ρ / (2 : ℝ) ^ n), u w| ∂volume := by
        simpa [abs_sub_comm, dyadicBallAverage, div_eq_mul_inv, pow_succ, mul_assoc, mul_left_comm,
          mul_comm] using abs_ballAverage_half_sub_ballAverage_le hr hu_int
    _ ≤ (2 : ℝ) ^ d * (C * (ρ / (2 : ℝ) ^ n) ^ α) := by
      gcongr
    _ = (2 : ℝ) ^ d * C * (ρ / (2 : ℝ) ^ n) ^ α := by ring

lemma dyadicBallAverage_step_le_geometric
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (_hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R)
    (n : ℕ) :
    dist (dyadicBallAverage u x ρ n) (dyadicBallAverage u x ρ (n + 1))
      ≤ ((2 : ℝ) ^ d * C * ρ ^ α) * ((2 : ℝ) ^ (-α)) ^ n := by
  let _ := _hα
  have hstep := dyadicBallAverage_step_le_campanato hcamp hρ hρR hsub n
  have hrpow :
      (ρ / (2 : ℝ) ^ n) ^ α = ρ ^ α * ((2 : ℝ) ^ (-α)) ^ n := by
    calc
      (ρ / (2 : ℝ) ^ n) ^ α = ρ ^ α / (((2 : ℝ) ^ n) ^ α) := by
        rw [Real.div_rpow hρ.le (by positivity)]
      _ = ρ ^ α / (((2 : ℝ) ^ α) ^ n) := by
        rw [← Real.rpow_natCast_mul (by positivity) n α]
        rw [mul_comm, Real.rpow_mul_natCast (by positivity)]
      _ = ρ ^ α * ((((2 : ℝ) ^ α) ^ n)⁻¹) := by rw [div_eq_mul_inv]
      _ = ρ ^ α * (((2 : ℝ) ^ α)⁻¹) ^ n := by rw [inv_pow]
      _ = ρ ^ α * ((2 : ℝ) ^ (-α)) ^ n := by
          rw [Real.rpow_neg (by positivity)]
  simpa [Real.dist_eq, hrpow, mul_assoc, mul_left_comm, mul_comm] using hstep

lemma dyadicBallAverage_cauchy
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R) :
    CauchySeq (dyadicBallAverage u x ρ) := by
  have hq_lt : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by positivity)]
    have h2a : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    exact inv_lt_one_of_one_lt₀ h2a
  exact cauchySeq_of_le_geometric (r := (2 : ℝ) ^ (-α))
    (C := (2 : ℝ) ^ d * C * ρ ^ α) hq_lt
    (dyadicBallAverage_step_le_geometric hα hcamp hρ hρR hsub)

noncomputable def dyadicBallAverageLimit
    (u : E → ℝ) (x : E) (ρ : ℝ) : ℝ :=
  limUnder atTop (dyadicBallAverage u x ρ)

lemma tendsto_dyadicBallAverageLimit
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R) :
    Tendsto (dyadicBallAverage u x ρ) atTop (𝓝 (dyadicBallAverageLimit u x ρ)) := by
  simpa [dyadicBallAverageLimit] using
    (dyadicBallAverage_cauchy hα hcamp hρ hρR hsub).tendsto_limUnder

lemma dyadicBallAverage_tail_le
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R)
    (n : ℕ) :
    dist (dyadicBallAverage u x ρ n) (dyadicBallAverageLimit u x ρ)
      ≤ (((2 : ℝ) ^ d * C * ρ ^ α) * ((2 : ℝ) ^ (-α)) ^ n) / (1 - (2 : ℝ) ^ (-α)) := by
  have hq_lt : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by positivity)]
    have h2a : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    exact inv_lt_one_of_one_lt₀ h2a
  exact dist_le_of_le_geometric_of_tendsto
    (r := (2 : ℝ) ^ (-α)) (C := (2 : ℝ) ^ d * C * ρ ^ α)
    hq_lt (dyadicBallAverage_step_le_geometric hα hcamp hρ hρR hsub)
    (tendsto_dyadicBallAverageLimit hα hcamp hρ hρR hsub) n

lemma abs_halfSubballAverage_sub_ballAverage_le_campanato
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hR : 0 < R) (hcamp : HasCampanatoBound u x₀ R α C)
    {c : E} (hsub : Metric.ball c (R / 2) ⊆ Metric.ball x₀ R) :
    |⨍ z in Metric.ball c (R / 2), u z ∂volume - ⨍ z in Metric.ball x₀ R, u z ∂volume|
      ≤ (2 : ℝ) ^ d * C * R ^ α := by
  rcases hasCampanatoBound_of_ballSubset hcamp hR le_rfl
    (Set.Subset.rfl : Metric.ball x₀ R ⊆ Metric.ball x₀ R)
    with ⟨hu_int, hball⟩
  have hosc :
      ⨍ z in Metric.ball x₀ R,
          |u z - ⨍ w in Metric.ball x₀ R, u w| ∂volume
        ≤ C * R ^ α :=
    le_mul_rpow_of_inv_rpow_mul_le hR hball
  calc
    |⨍ z in Metric.ball c (R / 2), u z ∂volume - ⨍ z in Metric.ball x₀ R, u z ∂volume|
      ≤ (2 : ℝ) ^ d *
          ⨍ z in Metric.ball x₀ R,
            |u z - ⨍ w in Metric.ball x₀ R, u w| ∂volume := by
        simpa [abs_sub_comm] using abs_halfSubballAverage_sub_ballAverage_le hR hsub hu_int
    _ ≤ (2 : ℝ) ^ d * (C * R ^ α) := by
        gcongr
    _ = (2 : ℝ) ^ d * C * R ^ α := by ring

lemma ballAverage_half_sub_ballAverage_le_campanato
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    {x : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.ball x r ⊆ Metric.ball x₀ R) :
    |⨍ z in Metric.ball x (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d * C * r ^ α := by
  rcases hasCampanatoBound_of_ballSubset hcamp hr hrR hsub with ⟨hu_int, hball⟩
  have hosc :
      ⨍ z in Metric.ball x r,
          |u z - ⨍ w in Metric.ball x r, u w| ∂volume
        ≤ C * r ^ α :=
    le_mul_rpow_of_inv_rpow_mul_le hr hball
  calc
    |⨍ z in Metric.ball x (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d *
          ⨍ z in Metric.ball x r,
            |u z - ⨍ w in Metric.ball x r, u w| ∂volume :=
      abs_ballAverage_half_sub_ballAverage_le hr hu_int
    _ ≤ (2 : ℝ) ^ d * (C * r ^ α) := by
      gcongr
    _ = (2 : ℝ) ^ d * C * r ^ α := by ring

/-- On the inner ball, the dyadic Campanato average limit agrees a.e. with the original function. -/
lemma ae_eq_dyadicBallAverageLimit_on_halfBall
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (hα : 0 < α) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp) :
    ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (R / 2)),
      dyadicBallAverageLimit u x (R / 2) = u x := by
  classical
  let outer : Set E := Metric.ball x₀ R
  let inner : Set E := Metric.ball x₀ (R / 2)
  let ρ : ℝ := R / 2
  let f : E → ℝ := outer.indicator u
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρR : ρ ≤ R := by
    dsimp [ρ]
    linarith
  have hinner_subset_outer : inner ⊆ outer := by
    exact Metric.ball_subset_ball hρR
  let bouter : CampanatoBall x₀ R := ⟨(x₀, R), ⟨hR, le_rfl, Set.Subset.rfl⟩⟩
  have houter_int : IntegrableOn u outer volume := hcamp.integrableOn bouter
  have hf_int : Integrable f volume := houter_int.integrable_indicator measurableSet_ball
  have hdiff_ae :
      ∀ᵐ x ∂volume,
        Tendsto (fun n : ℕ => ⨍ y in Metric.closedBall x (ρ / (2 : ℝ) ^ n), f y ∂volume)
          atTop (𝓝 (f x)) := by
    filter_upwards
        [((IsUnifLocDoublingMeasure.vitaliFamily (μ := volume) (K := 0)).ae_tendsto_average
          hf_int.locallyIntegrable)] with x hdx
    exact Tendsto.comp hdx <|
      IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt (μ := volume) (K := 0)
        (fun _ : ℕ => x) (fun n : ℕ => ρ / (2 : ℝ) ^ n)
        (tendsto_dyadic_radius_nhdsWithin_zero hρ)
        (Eventually.of_forall fun n => by
          exact Metric.mem_closedBall_self (x := x)
            (by positivity : 0 ≤ 0 * (ρ / (2 : ℝ) ^ n)))
  have hinner_eq_ae :
      ∀ᵐ x ∂volume.restrict inner, dyadicBallAverageLimit u x ρ = u x := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hdiff_ae] with x hdx hx_inner
    have hx_outer : x ∈ outer := hinner_subset_outer hx_inner
    have hsub_ball : Metric.ball x ρ ⊆ outer :=
      ball_subset_ball_of_mem_ball_half hx_inner hρ.le le_rfl
    have hlimit_u :
        Tendsto (dyadicBallAverage u x ρ) atTop (𝓝 (dyadicBallAverageLimit u x ρ)) :=
      tendsto_dyadicBallAverageLimit hα hcamp hρ hρR hsub_ball
    have hclosed_to_u :
        Tendsto (fun n : ℕ => ⨍ y in Metric.closedBall x (ρ / (2 : ℝ) ^ n), f y ∂volume)
          atTop (𝓝 (u x)) := by
      simpa [f, outer, hx_outer] using hdx
    have hclosed_eq :
        (fun n : ℕ => ⨍ y in Metric.closedBall x (ρ / (2 : ℝ) ^ n), f y ∂volume)
          =ᶠ[atTop] dyadicBallAverage u x ρ := by
      refine Eventually.of_forall fun n => ?_
      have hrn_nonneg : 0 ≤ ρ / (2 : ℝ) ^ n := by positivity
      have hrnR : ρ / (2 : ℝ) ^ n ≤ R / 2 := by
        calc
          ρ / (2 : ℝ) ^ n ≤ ρ := by
            exact div_le_self hρ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          _ = R / 2 := by rfl
      have hclosedsub :
          Metric.closedBall x (ρ / (2 : ℝ) ^ n) ⊆ outer :=
        closedBall_subset_ball_of_mem_ball_half hx_inner hrn_nonneg hrnR
      calc
        ⨍ y in Metric.closedBall x (ρ / (2 : ℝ) ^ n), f y ∂volume
            = ⨍ y in Metric.closedBall x (ρ / (2 : ℝ) ^ n), u y ∂volume := by
                apply MeasureTheory.setAverage_congr_fun Metric.isClosed_closedBall.measurableSet
                exact Eventually.of_forall fun z hz => by
                  simp [f, outer, hclosedsub hz]
        _ = ⨍ y in Metric.ball x (ρ / (2 : ℝ) ^ n), u y ∂volume := by
              exact setAverage_closedBall_eq_ball_of_pos x (by positivity)
        _ = dyadicBallAverage u x ρ n := by
              simp [dyadicBallAverage]
    have hdyad_to_u :
        Tendsto (dyadicBallAverage u x ρ) atTop (𝓝 (u x)) :=
      Tendsto.congr' hclosed_eq hclosed_to_u
    exact tendsto_nhds_unique hlimit_u hdyad_to_u
  simpa [inner, ρ] using hinner_eq_ae

lemma dyadicBallAverageLimit_holder_small
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp)
    {x y : E}
    (hx : x ∈ Metric.ball x₀ (R / 2))
    (hy : y ∈ Metric.ball x₀ (R / 2))
    (hsmall : ‖x - y‖ ≤ R / 2) :
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)|
      ≤ CCampanatoHolder d α * C_camp * ‖x - y‖ ^ α := by
  let outer : Set E := Metric.ball x₀ R
  let ρ : ℝ := R / 2
  let q : ℝ := (2 : ℝ) ^ (-α)
  let invDen : ℝ := (1 - q)⁻¹
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρR : ρ ≤ R := by
    dsimp [ρ]
    linarith
  have hC_nonneg : 0 ≤ C_camp := hcamp.nonneg hα hR
  have hq_lt : q < 1 := by
    dsimp [q]
    rw [Real.rpow_neg (by positivity)]
    have h2a : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    exact inv_lt_one_of_one_lt₀ h2a
  have hden_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have h2a_le : (2 : ℝ) ^ α ≤ 2 := by
    simpa using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hα_le)
  have hq_ge_half : (1 / 2 : ℝ) ≤ q := by
    dsimp [q]
    rw [Real.rpow_neg (by positivity)]
    have h2a_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    simpa [one_div] using (one_div_le_one_div_of_le h2a_pos h2a_le)
  have hinvDen_ge_two : (2 : ℝ) ≤ invDen := by
    dsimp [invDen]
    have hden_half : 1 - q ≤ (1 / 2 : ℝ) := by linarith
    have hinv := one_div_le_one_div_of_le hden_pos hden_half
    simpa using hinv
  have hsubx : Metric.ball x ρ ⊆ outer :=
    ball_subset_ball_of_mem_ball_half hx hρ.le le_rfl
  have hsuby : Metric.ball y ρ ⊆ outer :=
    ball_subset_ball_of_mem_ball_half hy hρ.le le_rfl
  let K1 : ℝ := (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α
  have hK1_nonneg : 0 ≤ K1 := by
    dsimp [K1]
    positivity
  by_cases hxy_eq : x = y
  · subst x
    have hzero : ‖y - y‖ ^ α = 0 := by
      simp [Real.zero_rpow hα.ne']
    rw [sub_self, abs_zero, hzero]
    simp
  · have hdist_pos : 0 < ‖x - y‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hxy_eq)
    obtain ⟨n, hn_lt, hn_le⟩ := exists_nat_pow_near_of_lt_one
      (show 0 < ‖x - y‖ / ρ by exact div_pos hdist_pos hρ)
      (show ‖x - y‖ / ρ ≤ 1 by
        have hsmall' : ‖x - y‖ ≤ 1 * ρ := by simpa [ρ] using hsmall
        exact (div_le_iff₀ hρ).2 hsmall')
      (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)
    let r_n : ℝ := ρ / (2 : ℝ) ^ n
    let ax : ℝ := dyadicBallAverage u x ρ n
    let ay : ℝ := dyadicBallAverage u y ρ n
    let lx : ℝ := dyadicBallAverageLimit u x ρ
    let ly : ℝ := dyadicBallAverageLimit u y ρ
    have hrn : 0 < r_n := by
      dsimp [r_n]
      positivity
    have hrn_half : r_n ≤ R / 2 := by
      calc
        r_n ≤ ρ := by
          dsimp [r_n]
          exact div_le_self hρ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        _ = R / 2 := by rfl
    have hrnR : r_n ≤ R := le_trans hrn_half hρR
    have hsubx_n : Metric.ball x r_n ⊆ outer :=
      ball_subset_ball_of_mem_ball_half hx hrn.le hrn_half
    have hsuby_n : Metric.ball y r_n ⊆ outer :=
      ball_subset_ball_of_mem_ball_half hy hrn.le hrn_half
    have hdist_le_rn_norm : ‖x - y‖ ≤ r_n := by
      have h := (div_le_iff₀ hρ).1 hn_le
      simpa [r_n, div_eq_mul_inv, inv_pow, mul_assoc, mul_left_comm, mul_comm] using h
    have hdist_le_rn : dist x y ≤ r_n := by
      simpa [dist_eq_norm] using hdist_le_rn_norm
    have hrn_lt_two_norm : r_n < 2 * ‖x - y‖ := by
      have h := (lt_div_iff₀ hρ).mp hn_lt
      calc
        r_n = ρ * ((1 / 2 : ℝ) ^ n) := by
          dsimp [r_n]
          rw [div_eq_mul_inv]
          have hpowinv : ((2 : ℝ) ^ n)⁻¹ = ((1 / 2 : ℝ) ^ n) := by
            rw [one_div]
            exact (inv_pow (2 : ℝ) n).symm
          exact congrArg (fun t : ℝ => ρ * t) hpowinv
        _ = 2 * (ρ * ((1 / 2 : ℝ) ^ (n + 1))) := by
          rw [pow_succ]
          ring
        _ < 2 * ‖x - y‖ := by
          have h' : ρ * ((1 / 2 : ℝ) ^ (n + 1)) < ‖x - y‖ := by
            simpa [mul_comm] using h
          gcongr
    have hrpow_le_two :
        r_n ^ α ≤ 2 * ‖x - y‖ ^ α := by
      calc
        r_n ^ α ≤ (2 * ‖x - y‖) ^ α := by
          exact Real.rpow_le_rpow (by positivity) hrn_lt_two_norm.le hα.le
        _ = (2 : ℝ) ^ α * ‖x - y‖ ^ α := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
        _ ≤ 2 * ‖x - y‖ ^ α := by
            exact mul_le_mul_of_nonneg_right h2a_le
              (Real.rpow_nonneg (norm_nonneg _) _)
    have hrpow_eq : r_n ^ α = ρ ^ α * q ^ n := by
      dsimp [r_n, q]
      calc
        (ρ / (2 : ℝ) ^ n) ^ α = ρ ^ α / (((2 : ℝ) ^ n) ^ α) := by
          rw [Real.div_rpow hρ.le (by positivity)]
        _ = ρ ^ α / (((2 : ℝ) ^ α) ^ n) := by
          rw [← Real.rpow_natCast_mul (by positivity) n α]
          rw [mul_comm, Real.rpow_mul_natCast (by positivity)]
        _ = ρ ^ α * ((((2 : ℝ) ^ α) ^ n)⁻¹) := by rw [div_eq_mul_inv]
        _ = ρ ^ α * (((2 : ℝ) ^ α)⁻¹) ^ n := by rw [inv_pow]
        _ = ρ ^ α * ((2 : ℝ) ^ (-α)) ^ n := by
            rw [Real.rpow_neg (by positivity)]
    have hscaleTail :
        (2 : ℝ) ^ d * invDen * C_camp * r_n ^ α ≤ K1 := by
      dsimp [K1]
      calc
        (2 : ℝ) ^ d * invDen * C_camp * r_n ^ α
            ≤ (2 : ℝ) ^ d * invDen * C_camp * (2 * ‖x - y‖ ^ α) := by
                gcongr
        _ = (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α := by
            rw [pow_succ']
            ring
    have htailx :
        dist ax lx ≤ (2 : ℝ) ^ d * invDen * C_camp * r_n ^ α := by
      simpa [ax, lx, invDen, q, hrpow_eq, div_eq_mul_inv,
        mul_assoc, mul_left_comm, mul_comm] using
        (dyadicBallAverage_tail_le hα hcamp hρ hρR hsubx n)
    have htaily :
        dist ay ly ≤ (2 : ℝ) ^ d * invDen * C_camp * r_n ^ α := by
      simpa [ay, ly, invDen, q, hrpow_eq, div_eq_mul_inv,
        mul_assoc, mul_left_comm, mul_comm] using
        (dyadicBallAverage_tail_le hα hcamp hρ hρR hsuby n)
    have htailxK : dist ax lx ≤ K1 := by
      exact htailx.trans hscaleTail
    have htailyK : dist ay ly ≤ K1 := by
      exact htaily.trans hscaleTail
    have havgxy :
        |ax - ay| ≤ (2 : ℝ) ^ (d + 1) * C_camp * r_n ^ α := by
      simpa [ax, ay, dyadicBallAverage, r_n] using
        (ballAverage_sub_ballAverage_sameRadius_le_campanato
          hcamp hrn hrnR hdist_le_rn hsubx_n hsuby_n)
    have hscaleAvg :
        (2 : ℝ) ^ (d + 1) * C_camp * r_n ^ α ≤ K1 := by
      dsimp [K1]
      calc
        (2 : ℝ) ^ (d + 1) * C_camp * r_n ^ α
            ≤ (2 : ℝ) ^ (d + 1) * C_camp * (2 * ‖x - y‖ ^ α) := by
                gcongr
        _ ≤ (2 : ℝ) ^ (d + 1) * C_camp * (invDen * ‖x - y‖ ^ α) := by
                gcongr
        _ = (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α := by
                ring
    have havgxyK : |ax - ay| ≤ K1 := by
      exact havgxy.trans hscaleAvg
    have htri : dist lx ly ≤ dist lx ax + dist ax ay + dist ay ly := by
      calc
        dist lx ly ≤ dist lx ax + dist ax ly := dist_triangle _ _ _
        _ ≤ dist lx ax + (dist ax ay + dist ay ly) := by
            gcongr
            exact dist_triangle _ _ _
        _ = dist lx ax + dist ax ay + dist ay ly := by ring
    have hlxax : dist lx ax ≤ K1 := by
      simpa [dist_comm] using htailxK
    have haxay : dist ax ay ≤ K1 := by
      simpa [Real.dist_eq] using havgxyK
    have hsumK : dist lx ax + dist ax ay + dist ay ly ≤ K1 + K1 + K1 := by
      exact add_le_add (add_le_add hlxax haxay) htailyK
    calc
      |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)|
          = |lx - ly| := by simp [lx, ly, ρ]
      _ ≤ K1 + K1 + K1 := by
          calc
            |lx - ly| = dist lx ly := by rw [Real.dist_eq]
            _ ≤ dist lx ax + dist ax ay + dist ay ly := htri
            _ ≤ K1 + K1 + K1 := hsumK
      _ ≤ 4 * K1 := by
          linarith
      _ = CCampanatoHolder d α * C_camp * ‖x - y‖ ^ α := by
          dsimp [K1, CCampanatoHolder, invDen, q]
          ring

lemma dyadicBallAverageLimit_holder_large
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp)
    {x y : E}
    (hx : x ∈ Metric.ball x₀ (R / 2))
    (hy : y ∈ Metric.ball x₀ (R / 2))
    (hlarge : R / 2 ≤ ‖x - y‖) :
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)|
      ≤ CCampanatoHolder d α * C_camp * ‖x - y‖ ^ α := by
  let outer : Set E := Metric.ball x₀ R
  let ρ : ℝ := R / 2
  let q : ℝ := (2 : ℝ) ^ (-α)
  let invDen : ℝ := (1 - q)⁻¹
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρR : ρ ≤ R := by
    dsimp [ρ]
    linarith
  have hC_nonneg : 0 ≤ C_camp := hcamp.nonneg hα hR
  have hq_lt : q < 1 := by
    dsimp [q]
    rw [Real.rpow_neg (by positivity)]
    have h2a : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    exact inv_lt_one_of_one_lt₀ h2a
  have hden_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hinvDen_nonneg : 0 ≤ invDen := by
    dsimp [invDen]
    positivity
  have h2a_le : (2 : ℝ) ^ α ≤ 2 := by
    simpa using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hα_le)
  have hq_ge_half : (1 / 2 : ℝ) ≤ q := by
    dsimp [q]
    rw [Real.rpow_neg (by positivity)]
    have h2a_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    simpa [one_div] using (one_div_le_one_div_of_le h2a_pos h2a_le)
  have hinvDen_ge_two : (2 : ℝ) ≤ invDen := by
    dsimp [invDen]
    have hden_half : 1 - q ≤ (1 / 2 : ℝ) := by linarith
    have hinv := one_div_le_one_div_of_le hden_pos hden_half
    simpa using hinv
  have hsubx : Metric.ball x ρ ⊆ outer :=
    ball_subset_ball_of_mem_ball_half hx hρ.le le_rfl
  have hsuby : Metric.ball y ρ ⊆ outer :=
    ball_subset_ball_of_mem_ball_half hy hρ.le le_rfl
  let K1 : ℝ := (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α
  let ax0 : ℝ := dyadicBallAverage u x ρ 0
  let ay0 : ℝ := dyadicBallAverage u y ρ 0
  let lx : ℝ := dyadicBallAverageLimit u x ρ
  let ly : ℝ := dyadicBallAverageLimit u y ρ
  let m0 : ℝ := ⨍ z in outer, u z ∂volume
  have hρpow_le :
      ρ ^ α ≤ ‖x - y‖ ^ α :=
    Real.rpow_le_rpow hρ.le hlarge hα.le
  have hR_le_two_norm : R ≤ 2 * ‖x - y‖ := by
    have hlarge' : R / 2 ≤ ‖x - y‖ := by simpa [ρ] using hlarge
    linarith
  have hRpow_le_two :
      R ^ α ≤ 2 * ‖x - y‖ ^ α := by
    calc
      R ^ α ≤ (2 * ‖x - y‖) ^ α := by
        exact Real.rpow_le_rpow hR.le hR_le_two_norm hα.le
      _ = (2 : ℝ) ^ α * ‖x - y‖ ^ α := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
      _ ≤ 2 * ‖x - y‖ ^ α := by
          exact mul_le_mul_of_nonneg_right h2a_le
            (Real.rpow_nonneg (norm_nonneg _) _)
  have hscaleTail :
      (2 : ℝ) ^ d * invDen * C_camp * ρ ^ α ≤ K1 := by
    have hpow_le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (d + 1) := by
      rw [pow_succ']
      nlinarith [show 0 ≤ (2 : ℝ) ^ d by positivity]
    dsimp [K1]
    calc
      (2 : ℝ) ^ d * invDen * C_camp * ρ ^ α
          ≤ (2 : ℝ) ^ d * invDen * C_camp * ‖x - y‖ ^ α := by
              gcongr
      _ ≤ (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α := by
              have hfac_nonneg : 0 ≤ invDen * C_camp * ‖x - y‖ ^ α := by positivity
              calc
                (2 : ℝ) ^ d * invDen * C_camp * ‖x - y‖ ^ α
                    = (2 : ℝ) ^ d * (invDen * C_camp * ‖x - y‖ ^ α) := by ring
                _ ≤ (2 : ℝ) ^ (d + 1) * (invDen * C_camp * ‖x - y‖ ^ α) := by
                    exact mul_le_mul_of_nonneg_right hpow_le hfac_nonneg
                _ = (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α := by ring
  have htailx :
      dist ax0 lx ≤ (2 : ℝ) ^ d * invDen * C_camp * ρ ^ α := by
    simpa [ax0, lx, invDen, q, dyadicBallAverage, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm] using
      (dyadicBallAverage_tail_le hα hcamp hρ hρR hsubx 0)
  have htaily :
      dist ay0 ly ≤ (2 : ℝ) ^ d * invDen * C_camp * ρ ^ α := by
    simpa [ay0, ly, invDen, q, dyadicBallAverage, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm] using
      (dyadicBallAverage_tail_le hα hcamp hρ hρR hsuby 0)
  have htailxK : dist ax0 lx ≤ K1 := by
    exact htailx.trans hscaleTail
  have htailyK : dist ay0 ly ≤ K1 := by
    exact htaily.trans hscaleTail
  have havgx :
      |ax0 - m0| ≤ (2 : ℝ) ^ d * C_camp * R ^ α := by
    simpa [ax0, m0, dyadicBallAverage, ρ] using
      (abs_halfSubballAverage_sub_ballAverage_le_campanato hR hcamp hsubx)
  have havgy :
      |m0 - ay0| ≤ (2 : ℝ) ^ d * C_camp * R ^ α := by
    have htmp := abs_halfSubballAverage_sub_ballAverage_le_campanato hR hcamp hsuby
    simpa [ay0, m0, dyadicBallAverage, ρ, abs_sub_comm] using htmp
  have hscaleOuter :
      (2 : ℝ) ^ d * C_camp * R ^ α ≤ K1 := by
    have hone_le_invDen : (1 : ℝ) ≤ invDen := by linarith
    have hbase_nonneg : 0 ≤ C_camp * ‖x - y‖ ^ α := by positivity
    have hC_mul :
        C_camp * ‖x - y‖ ^ α ≤ invDen * C_camp * ‖x - y‖ ^ α := by
      simpa [one_mul, mul_assoc] using
        (mul_le_mul_of_nonneg_right hone_le_invDen hbase_nonneg)
    dsimp [K1]
    calc
      (2 : ℝ) ^ d * C_camp * R ^ α
          ≤ (2 : ℝ) ^ d * C_camp * (2 * ‖x - y‖ ^ α) := by
              gcongr
      _ = (2 : ℝ) ^ (d + 1) * C_camp * ‖x - y‖ ^ α := by
          rw [pow_succ']
          ring
      _ ≤ (2 : ℝ) ^ (d + 1) * (invDen * C_camp * ‖x - y‖ ^ α) := by
              calc
                (2 : ℝ) ^ (d + 1) * C_camp * ‖x - y‖ ^ α
                    = (2 : ℝ) ^ (d + 1) * (C_camp * ‖x - y‖ ^ α) := by ring
                _ ≤ (2 : ℝ) ^ (d + 1) * (invDen * C_camp * ‖x - y‖ ^ α) := by
                    exact mul_le_mul_of_nonneg_left hC_mul (by positivity)
      _ = (2 : ℝ) ^ (d + 1) * invDen * C_camp * ‖x - y‖ ^ α := by
          ring
  have havgxK : |ax0 - m0| ≤ K1 := by
    exact havgx.trans hscaleOuter
  have havgyK : |m0 - ay0| ≤ K1 := by
    exact havgy.trans hscaleOuter
  have htri :
      dist lx ly ≤ dist lx ax0 + dist ax0 m0 + dist m0 ay0 + dist ay0 ly := by
    calc
      dist lx ly ≤ dist lx ax0 + dist ax0 ly := dist_triangle _ _ _
      _ ≤ dist lx ax0 + (dist ax0 m0 + dist m0 ly) := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ dist lx ax0 + (dist ax0 m0 + (dist m0 ay0 + dist ay0 ly)) := by
          gcongr
          exact dist_triangle _ _ _
      _ = dist lx ax0 + dist ax0 m0 + dist m0 ay0 + dist ay0 ly := by ring
  have hlxax0 : dist lx ax0 ≤ K1 := by
    simpa [dist_comm] using htailxK
  have hax0m0 : dist ax0 m0 ≤ K1 := by
    simpa [Real.dist_eq] using havgxK
  have hm0ay0 : dist m0 ay0 ≤ K1 := by
    simpa [Real.dist_eq] using havgyK
  have hsumK :
      dist lx ax0 + dist ax0 m0 + dist m0 ay0 + dist ay0 ly ≤ K1 + K1 + K1 + K1 := by
    exact add_le_add (add_le_add (add_le_add hlxax0 hax0m0) hm0ay0) htailyK
  calc
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)|
        = |lx - ly| := by simp [lx, ly, ρ]
    _ ≤ K1 + K1 + K1 + K1 := by
        calc
          |lx - ly| = dist lx ly := by rw [Real.dist_eq]
          _ ≤ dist lx ax0 + dist ax0 m0 + dist m0 ay0 + dist ay0 ly := htri
          _ ≤ K1 + K1 + K1 + K1 := hsumK
    _ = CCampanatoHolder d α * C_camp * ‖x - y‖ ^ α := by
        dsimp [K1, CCampanatoHolder, invDen, q]
        ring

/-- A Campanato bound determines a Hölder representative up to a.e. equality. -/
theorem campanato_implies_holder
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp) :
    ∃ v : E → ℝ,
      (∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), v x = u x) ∧
      ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
        |v x - v y| ≤ CCampanatoHolder d α * C_camp * ‖x - y‖ ^ α := by
  classical
  let outer : Set E := Metric.ball x₀ R
  let inner : Set E := Metric.ball x₀ (R / 2)
  let ρ : ℝ := R / 2
  let q : ℝ := (2 : ℝ) ^ (-α)
  let invDen : ℝ := (1 - q)⁻¹
  let v : E → ℝ := fun x =>
    if x ∈ inner then dyadicBallAverageLimit u x ρ else u x
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρR : ρ ≤ R := by
    dsimp [ρ]
    linarith
  have hC_nonneg : 0 ≤ C_camp := hcamp.nonneg hα hR
  have hq_lt : q < 1 := by
    dsimp [q]
    rw [Real.rpow_neg (by positivity)]
    have h2a : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    exact inv_lt_one_of_one_lt₀ h2a
  have hden_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hinvDen_nonneg : 0 ≤ invDen := by
    dsimp [invDen]
    positivity
  have h2a_le : (2 : ℝ) ^ α ≤ 2 := by
    simpa using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hα_le)
  have hq_ge_half : (1 / 2 : ℝ) ≤ q := by
    dsimp [q]
    rw [Real.rpow_neg (by positivity)]
    have h2a_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    simpa [one_div] using (one_div_le_one_div_of_le h2a_pos h2a_le)
  have hinvDen_ge_two : (2 : ℝ) ≤ invDen := by
    dsimp [invDen]
    have hden_half : 1 - q ≤ (1 / 2 : ℝ) := by linarith
    have hinv := one_div_le_one_div_of_le hden_pos hden_half
    simpa using hinv
  have hinner_eq_global :
      ∀ᵐ x ∂volume, x ∈ inner → dyadicBallAverageLimit u x ρ = u x := by
    have hinner_eq_ae :
        ∀ᵐ x ∂volume.restrict inner, dyadicBallAverageLimit u x ρ = u x := by
      simpa [inner, ρ] using ae_eq_dyadicBallAverageLimit_on_halfBall hα hR hcamp
    rw [ae_restrict_iff' measurableSet_ball] at hinner_eq_ae
    exact hinner_eq_ae
  refine ⟨v, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hinner_eq_global] with x hx hx_outer
    by_cases hx_inner : x ∈ inner
    · dsimp [v]
      rw [ite_eq_left hx_inner]
      exact hx hx_inner
    · dsimp [v]
      rw [ite_eq_right hx_inner]
  · intro x hx y hy
    have hx_inner : x ∈ inner := by simpa [inner] using hx
    have hy_inner : y ∈ inner := by simpa [inner] using hy
    have hvx : v x = dyadicBallAverageLimit u x ρ := by
      dsimp [v]
      rw [ite_eq_left hx_inner]
    have hvy : v y = dyadicBallAverageLimit u y ρ := by
      dsimp [v]
      rw [ite_eq_left hy_inner]
    by_cases hsmall : ‖x - y‖ ≤ ρ
    · rw [hvx, hvy]
      simpa [ρ] using
        (dyadicBallAverageLimit_holder_small hα hα_le hR hcamp hx hy
          (by simpa [ρ] using hsmall))
    · have hlarge : ρ ≤ ‖x - y‖ := le_of_not_ge hsmall
      rw [hvx, hvy]
      simpa [ρ] using
        (dyadicBallAverageLimit_holder_large hα hα_le hR hcamp hx hy
          (by simpa [ρ] using hlarge))

lemma holder_hasCampanatoBound
    {u : E → ℝ} {x₀ : E} {R α C_hold : ℝ}
    (hα : 0 < α) (hC_hold : 0 ≤ C_hold)
    (hhold : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R,
      |u x - u y| ≤ C_hold * ‖x - y‖ ^ α) :
    HasCampanatoBound u x₀ R α (C_hold * (2 : ℝ) ^ α) := by
  intro b
  rcases b with ⟨⟨y, r⟩, hbr⟩
  rcases hbr with ⟨hr, hrR, hsub⟩
  let αnn : ℝ≥0 := ⟨α, hα.le⟩
  let Chold : ℝ≥0 := ⟨C_hold, hC_hold⟩
  let B : Set E := Metric.ball y r
  let avg : ℝ := ⨍ z in B, u z ∂volume
  have hBmeas : MeasurableSet B := by
    simpa [B] using (Metric.isOpen_ball.measurableSet : MeasurableSet (Metric.ball y r))
  have hyB : y ∈ B := by
    change y ∈ Metric.ball y r
    exact Metric.mem_ball_self hr
  have hyR : y ∈ Metric.ball x₀ R := hsub hyB
  have hBfin : volume B ≠ ∞ := by
    simpa [B] using (measure_ball_lt_top (μ := volume) (x := y) (r := r)).ne
  have hB0 : volume B ≠ 0 := by
    exact (measure_ball_pos (μ := volume) y hr).ne'
  have hholderB : HolderOnWith Chold αnn u B := by
    intro x hx z hz
    have hChold : ENNReal.ofReal C_hold = (Chold : ℝ≥0∞) := by
      unfold Chold
      exact ENNReal.ofReal_eq_coe_nnreal hC_hold
    have hdist0 : ENNReal.ofReal (dist (u x) (u z)) ≤
        ENNReal.ofReal C_hold * ENNReal.ofReal (dist x z) ^ α := by
      rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
        ← ENNReal.ofReal_mul hC_hold]
      exact ENNReal.ofReal_le_ofReal <| by
        simpa [Real.dist_eq, dist_eq_norm] using hhold x (hsub hx) z (hsub hz)
    have hdist : ENNReal.ofReal (dist (u x) (u z)) ≤
        (Chold : ℝ≥0∞) * ENNReal.ofReal (dist x z) ^ α := by
      calc
        ENNReal.ofReal (dist (u x) (u z))
            ≤ ENNReal.ofReal C_hold * ENNReal.ofReal (dist x z) ^ α := hdist0
        _ = (Chold : ℝ≥0∞) * ENNReal.ofReal (dist x z) ^ α := by rw [hChold]
    rw [edist_dist, edist_dist]
    rw [show (αnn : ℝ) = α by rfl]
    exact hdist
  have hcontB : ContinuousOn u B := hholderB.continuousOn (show 0 < αnn by exact hα)
  have hu_int : IntegrableOn u B volume := by
    have hBfin_lt : volume B < ∞ := lt_top_iff_ne_top.2 hBfin
    refine IntegrableOn.of_bound hBfin_lt (hcontB.aestronglyMeasurable hBmeas)
      (‖u y‖ + C_hold * r ^ α) ?_
    filter_upwards [self_mem_ae_restrict hBmeas] with z hz
    have hzR : z ∈ Metric.ball x₀ R := hsub hz
    have hdist_le : dist z y ≤ r := le_of_lt (by simpa [B] using hz)
    have hrpow_le : dist z y ^ α ≤ r ^ α :=
      Real.rpow_le_rpow dist_nonneg hdist_le hα.le
    have hdiff : |u z - u y| ≤ C_hold * r ^ α := by
      calc
        |u z - u y| ≤ C_hold * dist z y ^ α := by
          change |u z - u y| ≤ C_hold * ‖z - y‖ ^ α
          exact hhold z hzR y hyR
        _ ≤ C_hold * r ^ α := by
          exact mul_le_mul_of_nonneg_left hrpow_le hC_hold
    calc
      ‖u z‖ ≤ |u z - u y| + ‖u y‖ := by
        simpa [Real.dist_eq] using (dist_triangle (u z) (u y) 0)
      _ ≤ ‖u y‖ + C_hold * r ^ α := by
          linarith
  refine ⟨hu_int, ?_⟩
  have hpoint : ∀ x ∈ B, |u x - avg| ≤ C_hold * (2 * r) ^ α := by
    obtain ⟨c, hcB, havg⟩ := MeasureTheory.exists_eq_setAverage
      (μ := volume) (s := B) (f := u) (isConnected_ball hr) hcontB hu_int hBfin hB0
    intro x hx
    have hxR : x ∈ Metric.ball x₀ R := hsub hx
    have hcR : c ∈ Metric.ball x₀ R := hsub hcB
    have hdist_le : dist x c ≤ 2 * r := by
      have hxy : dist x y < r := by simpa [B] using hx
      have hyc : dist c y < r := by simpa [B] using hcB
      have hyc' : dist y c < r := by simpa [dist_comm] using hyc
      have htri : dist x c ≤ dist x y + dist y c := dist_triangle _ _ _
      have hsum : dist x y + dist y c < 2 * r := by
        linarith
      exact htri.trans hsum.le
    calc
      |u x - avg| = |u x - u c| := by
        change |u x - (⨍ z in B, u z ∂volume)| = |u x - u c|
        rw [← havg]
      _ ≤ C_hold * dist x c ^ α := by
          change |u x - u c| ≤ C_hold * ‖x - c‖ ^ α
          exact hhold x hxR c hcR
      _ ≤ C_hold * (2 * r) ^ α := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hdist_le hα.le) hC_hold
  have hAvgBound : (⨍ x in B, |u x - avg| ∂volume) ≤ C_hold * (2 * r) ^ α := by
    have hg_int : IntegrableOn (fun x => |u x - avg|) B volume := by
      change Integrable (fun x => ‖u x - avg‖) (volume.restrict B)
      exact (hu_int.sub (integrableOn_const hBfin)).norm
    obtain ⟨x', hx'B, hAvgLe⟩ := MeasureTheory.exists_setAverage_le
        (μ := volume) (s := B) (f := fun x => |u x - avg|) hB0 hBfin hg_int
    exact hAvgLe.trans (hpoint x' hx'B)
  have hrpow :
      r⁻¹ ^ α * (2 * r) ^ α = (r⁻¹ * (2 * r)) ^ α := by
    simpa using
      (Real.mul_rpow (x := r⁻¹) (y := 2 * r) (z := α)
        (inv_nonneg.mpr hr.le) (by positivity)).symm
  have hmul : r⁻¹ * (2 * r) = (2 : ℝ) := by
    calc
      r⁻¹ * (2 * r) = 2 * (r⁻¹ * r) := by ring
      _ = 2 := by rw [inv_mul_cancel₀ (ne_of_gt hr), mul_one]
  calc
    r⁻¹ ^ α * (⨍ x in B, |u x - avg| ∂volume)
        ≤ r⁻¹ ^ α * (C_hold * (2 * r) ^ α) := by
        exact mul_le_mul_of_nonneg_left hAvgBound (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)
    _ = C_hold * (r⁻¹ ^ α * (2 * r) ^ α) := by ring
    _ = C_hold * ((r⁻¹ * (2 * r)) ^ α) := by rw [hrpow]
    _ = C_hold * (2 : ℝ) ^ α := by rw [hmul]

/-- A Hölder continuous function has controlled Campanato seminorm. -/
theorem holder_implies_campanato
    {u : E → ℝ} {x₀ : E} {R α C_hold : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hC_hold : 0 ≤ C_hold)
    (hhold : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R,
      |u x - u y| ≤ C_hold * ‖x - y‖ ^ α) :
    campanatoSeminorm u x₀ R α ≤ C_hold * (2 : ℝ) ^ α := by
  exact (holder_hasCampanatoBound hα hC_hold hhold).campanatoSeminorm_le hR

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/Oscillation/Campanato.lean ======
