/-
Adapted from: here:o032
Finite conditioning begun by session x0226; arbitrary observations and
countable retained profiles developed by session x0295.
-/

import Submission.Lib.BR3Homogenization.ProfileSelection

/-!
Choose a positive block length first, then precision.  The selected errors
are small relative to that block length, and the working logarithmic scale
tends to infinity.  No uniform error rate in the block length is assumed.
-/

namespace Submission.Lib.BR3Homogenization
namespace ProfileSelection

open Filter Topology Finset

/-- Simultaneous diagonalization at prescribed positive block lengths.
The last argument of `error` is logarithmic precision. -/
theorem exists_block_log_diagonal (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (error : ℕ → ℝ → ℝ → ℝ)
    (herror : ∀ j t, 0 < t → Tendsto (error j t) atTop (𝓝 0)) :
    ∃ L : ℕ → ℝ, StrictMono L ∧ Tendsto L atTop atTop ∧
      (∀ n, 1 ≤ L n ∧ (n : ℝ) + 1 ≤ h n * L n ∧
        ∀ j ≤ n, |error j (h n) (L n)| ≤ h n / ((n : ℝ) + 1)) := by
  classical
  have hgood (n : ℕ) : ∀ᶠ u in atTop, ∀ j : Fin (n + 1),
      |error j (h n) u| ≤ h n / ((n : ℝ) + 1) := by
    apply eventually_all.mpr
    intro j
    have hlim := (herror j (h n) (hh n)).abs
    have hpos : 0 < h n / ((n : ℝ) + 1) := div_pos (hh n) (by positivity)
    exact (hlim.eventually (eventually_lt_nhds (by simpa only [abs_zero] using hpos))).mono
      (fun _ hu => hu.le)
  choose N hN using fun n => eventually_atTop.mp (hgood n)
  let term : ℕ → ℝ := fun n => |N n| + ((n : ℝ) + 1) / h n + 2
  have hterm (n : ℕ) : 2 ≤ term n := by
    dsimp [term]
    have hhn := hh n
    have hquot : 0 ≤ ((n : ℝ) + 1) / h n := by positivity
    linarith [abs_nonneg (N n)]
  let L : ℕ → ℝ := fun n => ∑ k ∈ range (n + 1), term k
  have hsingle (n : ℕ) : term n ≤ L n :=
    single_le_sum (fun k _ => (by linarith [hterm k] : 0 ≤ term k)) (mem_range.mpr (Nat.lt_succ_self n))
  have hL (n : ℕ) : (n : ℝ) + 1 ≤ L n := by
    calc
      _ = ∑ _k ∈ range (n + 1), (1 : ℝ) := by simp
      _ ≤ L n := sum_le_sum (fun k _ => by linarith [hterm k])
  have hmono : StrictMono L := by
    apply strictMono_nat_of_lt_succ
    intro n
    have heq : L (n + 1) = L n + term (n + 1) := sum_range_succ _ _
    rw [heq]
    linarith [hterm (n + 1)]
  have hLtop : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => (by linarith [hL n] : (n : ℝ) ≤ L n))
      tendsto_natCast_atTop_atTop
  refine ⟨L, hmono, hLtop, fun n => ⟨?_, ?_, ?_⟩⟩
  · linarith [hL n, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  · have hquot : ((n : ℝ) + 1) / h n ≤ term n := by
      dsimp [term]
      linarith [abs_nonneg (N n)]
    simpa only [mul_comm] using (div_le_iff₀ (hh n)).mp (hquot.trans (hsingle n))
  · intro j hj
    have hNu : N n ≤ L n := by
      have hhn := hh n
      have hquot : 0 ≤ ((n : ℝ) + 1) / h n := by positivity
      have hNabs := le_abs_self (N n)
      have hs := hsingle n
      dsimp only [term] at hs
      linarith
    exact hN n (L n) hNu ⟨j, Nat.lt_succ_of_le hj⟩

/-- The same diagonal expressed in the actual small precision. -/
theorem exists_block_precision_diagonal (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (error : ℕ → ℝ → ℝ → ℝ)
    (herror : ∀ j t, 0 < t → Tendsto (fun u => error j t (Real.exp (-u))) atTop (𝓝 0)) :
    ∃ e : ℕ → ℝ, StrictAnti e ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ n, 0 < e n ∧ e n < 1 ∧ (n : ℝ) + 1 ≤ h n * Real.log (1 / e n) ∧
        ∀ j ≤ n, |error j (h n) (e n)| ≤ h n / ((n : ℝ) + 1)) := by
  obtain ⟨L, hmono, hLtop, hL⟩ :=
    exists_block_log_diagonal h hh (fun j t u => error j t (Real.exp (-u))) herror
  let e : ℕ → ℝ := fun n => Real.exp (-L n)
  have hlog (n : ℕ) : Real.log (1 / e n) = L n := by
    simp only [e, one_div, Real.log_inv, Real.log_exp, neg_neg]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro n m hnm
    exact Real.exp_lt_exp.mpr (neg_lt_neg (hmono hnm))
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hLtop)
  · intro n
    refine ⟨Real.exp_pos _, ?_, ?_, (hL n).2.2⟩
    · change Real.exp (-L n) < 1
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith [(hL n).1])
    · rw [hlog]
      exact (hL n).2.1

end ProfileSelection
end Submission.Lib.BR3Homogenization
