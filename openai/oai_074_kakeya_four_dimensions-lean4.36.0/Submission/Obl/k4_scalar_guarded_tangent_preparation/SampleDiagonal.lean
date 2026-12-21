/-
Adapted from this LOT tree, o093, session x0318, branch x0318,
file Submission/Obl/k4_scalar_critical_path_terminal/GuardedDiagonal.lean.
The stage powers and complexity guard are shifted by one to match o168.
-/

import Submission.Lib.K4MeshListRecovery.MassDiagonal
import Submission.Lib.K4MeshListRecovery.ComplexityGuard

/-!
Select the original sample after fixing the stage, exact path and
complexity guard. The accepted mass/slack estimates are used separately
on each fixed exact sequence before any stage diagonal is taken.
-/

namespace Submission.Obl.k4_scalar_guarded_tangent_preparation.SampleDiagonal

open Filter
open scoped Topology

noncomputable def tangentResolution (N : ℕ → ℕ → ℝ) (ε : ℕ → ℝ)
    (sample : ℕ → ℕ) (n : ℕ) : ℝ := N n (sample n) ^ ε n

noncomputable def pathSlack (N K : ℕ → ℕ → ℝ) (sample : ℕ → ℕ) (n : ℕ) : ℝ :=
  max 1 ((K n (sample n) * Real.log (N n (sample n))) ^ (n + 1))

/-- A diagonal respecting every already fixed finite-sample exclusion.
The path factors, including stage-dependent powers and logarithms, are
subpower in tangent resolution along the selected samples. -/
theorem exists_guarded_tangent_samples
    (N K : ℕ → ℕ → ℝ) (ε G : ℕ → ℝ) (M : ℕ → ℕ)
    (extra : ℕ → ℕ → Prop) (guard : ℕ → ℕ → ℕ → Prop)
    (hN : ∀ n, Tendsto (N n) atTop atTop) (hK : ∀ n j, 1 ≤ K n j)
    (hsub : ∀ n : ℕ, ∀ τ : ℝ, 0 < τ → ∀ᶠ j in atTop, K n j ≤ N n j ^ τ)
    (hε : ∀ n, 0 < ε n)
    (hextra : ∀ n, ∀ᶠ j in atTop, extra n j)
    (hguard : ∀ n B, ∀ᶠ j in atTop, guard n B j) :
    ∃ sample : ℕ → ℕ,
      (∀ n, n ≤ sample n ∧ extra n (sample n) ∧
        guard n (2 ^ ((M n + n + 1) ^ 2)) (sample n) ∧
        2 ≤ N n (sample n) ∧ (n : ℝ) + 2 ≤ tangentResolution N ε sample n ∧
        G n / Real.log (N n (sample n)) ≤ 1 / ((n : ℝ) + 1) ∧
        K n (sample n) * Real.log (N n (sample n)) / N n (sample n) ≤
          1 / ((n : ℝ) + 1) ∧
        pathSlack N K sample n ≤ tangentResolution N ε sample n ^ (1 / ((n : ℝ) + 1))) ∧
      Tendsto (tangentResolution N ε sample) atTop atTop ∧
      (∀ n, 1 ≤ pathSlack N K sample n) ∧
      (∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop,
        pathSlack N K sample n ≤ tangentResolution N ε sample n ^ τ) := by
  classical
  have hchoose (n : ℕ) : ∃ j : ℕ,
      n ≤ j ∧ extra n j ∧ guard n (2 ^ ((M n + n + 1) ^ 2)) j ∧
      2 ≤ N n j ∧ (n : ℝ) + 2 ≤ N n j ^ ε n ∧
      G n / Real.log (N n j) ≤ 1 / ((n : ℝ) + 1) ∧
      K n j * Real.log (N n j) / N n j ≤ 1 / ((n : ℝ) + 1) ∧
      max 1 ((K n j * Real.log (N n j)) ^ (n + 1)) ≤
        (N n j ^ ε n) ^ (1 / ((n : ℝ) + 1)) := by
    have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hdiag := Submission.Lib.K4MeshListRecovery.eventually_path_diagonal_requirements
      (N n) (K n) (hN n) (hK n) (hsub n) (G n) (n + 1) (ε n)
      (1 / ((n : ℝ) + 1)) (hε n) hδ
    have htangent := (tendsto_rpow_atTop (hε n)).comp (hN n)
    have hevent : ∀ᶠ j in atTop,
        n ≤ j ∧ extra n j ∧ guard n (2 ^ ((M n + n + 1) ^ 2)) j ∧
        2 ≤ N n j ∧ (n : ℝ) + 2 ≤ N n j ^ ε n ∧
        G n / Real.log (N n j) ≤ 1 / ((n : ℝ) + 1) ∧
        K n j * Real.log (N n j) / N n j ≤ 1 / ((n : ℝ) + 1) ∧
        max 1 ((K n j * Real.log (N n j)) ^ (n + 1)) ≤
          (N n j ^ ε n) ^ (1 / ((n : ℝ) + 1)) := by
      filter_upwards [eventually_ge_atTop n, hextra n,
        hguard n (2 ^ ((M n + n + 1) ^ 2)), (hN n).eventually (eventually_ge_atTop 2),
        htangent.eventually (eventually_ge_atTop ((n : ℝ) + 2)), hdiag]
        with j hj he hg hNj htan hd
      change (n : ℝ) + 2 ≤ N n j ^ ε n at htan
      refine ⟨hj, he, hg, hNj, htan, hd.1, hd.2.1, max_le ?_ ?_⟩
      · exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hδ.le
      · have hNp : 0 < N n j := by linarith
        have hlog : 0 < Real.log (N n j) := Real.log_pos (by linarith)
        have hA : 0 < (K n j * Real.log (N n j)) ^ (n + 1) :=
          pow_pos (mul_pos (by linarith [hK n j]) hlog) _
        apply (Real.log_le_log_iff hA (Real.rpow_pos_of_pos
          (Real.rpow_pos_of_pos hNp _) _)).1
        rw [Real.log_rpow (Real.rpow_pos_of_pos hNp _), Real.log_rpow hNp]
        have hb := (div_le_iff₀ (mul_pos (hε n) hlog)).1 hd.2.2
        nlinarith
    exact hevent.exists
  choose sample hsample using hchoose
  have htendsto : Tendsto (tangentResolution N ε sample) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    have hb := (hsample n).2.2.2.2.1
    change (n : ℝ) ≤ N n (sample n) ^ ε n
    linarith
  refine ⟨sample, hsample, htendsto, (fun n => le_max_left _ _), ?_⟩
  intro τ hτ
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (Iio_mem_nhds hτ)] with n hn
  have hbase : 1 ≤ tangentResolution N ε sample n := by
    have hb := (hsample n).2.2.2.2.1
    change 1 ≤ N n (sample n) ^ ε n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (hsample n).2.2.2.2.2.2.2.trans
    (Real.rpow_le_rpow_of_exponent_le hbase hn.le)

/-- The exact allowance appearing in the frozen interface. -/
noncomputable def allowance (N H : ℕ → ℕ → ℝ) (sample : ℕ → ℕ) (n : ℕ) : ℝ :=
  (H n (sample n) * Real.log (N n (sample n))) ^ (n + 1)

/-- The guard and all finite-stage preparation conditions are imposed
before sampling. The resulting allowance is literally `(H log N₀)^(n+1)`;
its logarithmic exponent vanishes even in tangent units. -/
theorem exists_exact_allowance_samples
    (N H : ℕ → ℕ → ℝ) (scale G : ℕ → ℝ) (M : ℕ → ℕ)
    (extra : ℕ → ℕ → Prop) (guard : ℕ → ℕ → ℕ → Prop)
    (hN : ∀ n, Tendsto (N n) atTop atTop) (hH : ∀ n j, 1 ≤ H n j)
    (hsub : ∀ n : ℕ, ∀ τ : ℝ, 0 < τ → ∀ᶠ j in atTop, H n j ≤ N n j ^ τ)
    (hscale : ∀ n, 0 < scale n)
    (hextra : ∀ n, ∀ᶠ j in atTop, extra n j)
    (hguard : ∀ n B, ∀ᶠ j in atTop, guard n B j) :
    ∃ sample : ℕ → ℕ,
      (∀ n, n ≤ sample n ∧ extra n (sample n) ∧
        guard n (2 ^ ((M n + n + 1) ^ 2)) (sample n) ∧
        2 ≤ N n (sample n) ∧ (n : ℝ) + 2 ≤ tangentResolution N scale sample n ∧
        1 ≤ Real.log (N n (sample n)) ∧
        G n / Real.log (N n (sample n)) ≤ 1 / ((n : ℝ) + 1) ∧
        H n (sample n) * Real.log (N n (sample n)) / N n (sample n) ≤
          1 / ((n : ℝ) + 1) ∧
        allowance N H sample n ≤ tangentResolution N scale sample n ^
          (1 / ((n : ℝ) + 1))) ∧
      Tendsto (tangentResolution N scale sample) atTop atTop ∧
      (∀ n, 1 ≤ allowance N H sample n) ∧
      (∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop,
        allowance N H sample n ≤ tangentResolution N scale sample n ^ τ) ∧
      Tendsto (fun n => Real.log (allowance N H sample n) /
        (scale n * Real.log (N n (sample n)))) atTop (𝓝 0) := by
  let extra' : ℕ → ℕ → Prop := fun n j => extra n j ∧ 1 ≤ Real.log (N n j)
  have hextra' (n : ℕ) : ∀ᶠ j in atTop, extra' n j :=
    (hextra n).and ((Real.tendsto_log_atTop.comp (hN n)).eventually (eventually_ge_atTop 1))
  obtain ⟨sample, hs, ht, hone, hsmall⟩ :=
    exists_guarded_tangent_samples N H scale G M extra' guard hN hH hsub hscale hextra' hguard
  have hA (n : ℕ) : 1 ≤ allowance N H sample n := by
    apply one_le_pow₀
    exact one_le_mul_of_one_le_of_one_le (hH n (sample n)) (hs n).2.1.2
  have heq (n : ℕ) : pathSlack N H sample n = allowance N H sample n :=
    max_eq_right (hA n)
  have hsmall' : ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop,
      allowance N H sample n ≤ tangentResolution N scale sample n ^ τ := by
    intro τ hτ
    simpa only [heq] using hsmall τ hτ
  have hlogratio := Submission.Lib.K4MeshListRecovery.subpower_log_ratio_tendsto_zero
    (tangentResolution N scale sample) (allowance N H sample) ht hA hsmall'
  refine ⟨sample, ?_, ht, hA, hsmall', ?_⟩
  · intro n
    obtain ⟨hj, he, hg, hN2, htan, hG, herr, hslack⟩ := hs n
    exact ⟨hj, he.1, hg, hN2, htan, he.2, hG, herr, (heq n) ▸ hslack⟩
  · convert hlogratio using 1
    funext n
    rw [tangentResolution, Real.log_rpow (by linarith [(hs n).2.2.2.1])]

end Submission.Obl.k4_scalar_guarded_tangent_preparation.SampleDiagonal
