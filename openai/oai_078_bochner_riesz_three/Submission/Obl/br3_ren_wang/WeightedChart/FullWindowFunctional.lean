import Submission.Obl.br3_ren_wang.WeightedChart.ScalarClockRealization
import Submission.Obl.br3_ren_wang.BranchCutDominance

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Submission.Lib.BR3ChartChainCuts (cutCost)
open ProfileFunctional

/-- All four positive-pencil branches, or the genuine zero-pencil
strip branch, on the actual point profile. -/
noncomputable def fullWindowCost (h : ℝ → ℝ) (s γ a b u v : ℝ) : ℝ :=
  cutCost s γ (v - u) (h u - h a) (h v - h a) (b - v)

/-- The same full cost in original logarithmic units. -/
noncomputable def fullLogWindowCost (F : ℕ → ℝ) (B s γ : ℝ)
    (a b u v : ℕ) : ℝ :=
  cutCost s γ (B * ((v : ℝ) - u)) (F u - F a) (F v - F a)
    (B * ((b : ℝ) - v))

theorem cutCost_nonneg_homogeneous {w : ℝ} (hw : 0 ≤ w)
    (s γ L A B T : ℝ) :
    cutCost s γ (w * L) (w * A) (w * B) (w * T) =
      w * cutCost s γ L A B T := by
  unfold cutCost
  split_ifs
  · rw [mul_add, mul_max_of_nonneg _ _ hw]
    congr 2 <;> ring
  · rw [mul_add]
    simp only [mul_max_of_nonneg _ _ hw]
    congr 2
    · ring
    · congr 1
      · ring
      · congr 1 <;> ring

/-- Sampling a normalized scalar profile at ORIGINAL integer levels
preserves the full max-of-branches cost exactly. -/
theorem fullWindowCost_sampled {F : ℕ → ℝ} {h : ℝ → ℝ}
    {B s γ C : ℝ} {M a b u v : ℕ}
    (hB : 0 ≤ B) (hM : 0 < M)
    (ha : a ≤ M) (hu : u ≤ M) (hv : v ≤ M)
    (hmatch : ∀ j ≤ M, B * M * h ((j : ℝ) / M) = F j - C) :
    (B * M) * fullWindowCost h s γ ((a : ℝ) / M) ((b : ℝ) / M)
      ((u : ℝ) / M) ((v : ℝ) / M) = fullLogWindowCost F B s γ a b u v := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hscale : 0 ≤ B * (M : ℝ) := mul_nonneg hB hMr.le
  have hA : (B * M) * (h ((u : ℝ) / M) - h ((a : ℝ) / M)) = F u - F a := by
    have hh := hmatch u hu
    have hh' := hmatch a ha
    linarith only [hh, hh']
  have hV : (B * M) * (h ((v : ℝ) / M) - h ((a : ℝ) / M)) = F v - F a := by
    have hh := hmatch v hv
    have hh' := hmatch a ha
    linarith only [hh, hh']
  have hL : (B * M) * ((v : ℝ) / M - (u : ℝ) / M) = B * ((v : ℝ) - u) := by
    field_simp [hMr.ne']
    <;> ring
  have hT : (B * M) * ((b : ℝ) / M - (v : ℝ) / M) = B * ((b : ℝ) - v) := by
    field_simp [hMr.ne']
    <;> ring
  unfold fullWindowCost fullLogWindowCost
  rw [← cutCost_nonneg_homogeneous hscale, hA, hV, hL, hT]

/-- The raw central window is retained as one genuine full-cost branch. -/
theorem centralWindowCost_le_fullWindowCost {h : ℝ → ℝ}
    {s γ a b u v : ℝ} (hs : 0 < s) :
    windowCost h (s / 2 - γ) a b u v ≤ fullWindowCost h s γ a b u v := by
  have hh : ((h u - h a + (h v - h a) + s * (v - u)) / 2 - γ * (v - u)) +
      (b - v) ≤ fullWindowCost h s γ a b u v := by
    unfold fullWindowCost cutCost
    rw [if_neg hs.ne']
    exact add_le_add ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) le_rfl
  unfold windowCost
  linarith only [hh]

theorem classicalWindowCost_le_fullWindowCost {h : ℝ → ℝ}
    {s γ a b u v : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hvb : v ≤ b) :
    classicalWindowCost h s a b u ≤ fullWindowCost h s γ a b u v :=
  classicalWindowCost_le_full_cutCost hs hs1 hvb

theorem endpointWindowCost_le_fullWindowCost {h : ℝ → ℝ}
    {s γ a b u v : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hau : a ≤ u) :
    endpointWindowCost h s a b v ≤ fullWindowCost h s γ a b u v :=
  endpointWindowCost_le_full_cutCost hs hs1 hau

/-- The full head/coarse functional automatically supplies both exact
sampling comparisons required by the scalar/native-clock bridge. -/
theorem full_scalar_gain_realizes_clock_infimum
    {N J a k M t : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hfit : a + k ≤ M)
    (hmesh : tubeClockScale N a k M ≤
      Submission.Obl.br3_rw_multiscale_of_expansion.mesh J t)
    (F : ℕ → ℝ) (h : ℝ → ℝ) {sH sC γ E κ G C : ℝ}
    (hend : (N : ℝ) * (M - (a + k) : ℕ) ≤ (J : ℝ) * t + E)
    (hmatch : ∀ j ≤ M,
      ((N : ℝ) * Real.log 2) * M * h ((j : ℝ) / M) = F j - C)
    (hgain : ∀ oP oQ u v p q r z : ℝ,
      0 ≤ oP → oP ≤ oQ → oQ ≤ (a : ℝ) / M →
      0 ≤ u → u ≤ v → v ≤ 1 - (a : ℝ) / M - (k : ℝ) / M →
      (a : ℝ) / M + u ≤ p → p ≤ q → q ≤ (a : ℝ) / M + u + (k : ℝ) / M →
      (a : ℝ) / M + v ≤ r → r ≤ z → z ≤ (a : ℝ) / M + v + (k : ℝ) / M →
      G ≤ ballPairCost h (fullWindowCost h sH γ) (fullWindowCost h sC γ) κ
        ((a : ℝ) / M) ((k : ℝ) / M) oP oQ u v p q r z) :
    let B := (N : ℝ) * Real.log 2
    B * M * G - (((|κ| + 1) * N + E) * Real.log 2) ≤
      windowCutInf (fullLogWindowCost F B sH γ) 0 a +
        inheritedWindowProfile J
          (fun j => F (chartParentLevel N a k M J j) - F a +
            windowCutInf (fullLogWindowCost F B sC γ)
              (chartParentLevel N a k M J j) k) κ 0 t := by
  have hB : 0 ≤ (N : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  apply scalar_gain_realizes_clock_infimum hN hM hfit hmesh F h
    (fullLogWindowCost F ((N : ℝ) * Real.log 2) sH γ)
    (fullLogWindowCost F ((N : ℝ) * Real.log 2) sC γ)
    (fullWindowCost h sH γ) (fullWindowCost h sC γ) hend hmatch
  · intro oP oQ hoPQ hoQa
    have haM : a ≤ M := by omega
    simpa only [Nat.cast_zero, zero_div] using
      (fullWindowCost_sampled (s := sH) (γ := γ) (b := a) hB hM
        (Nat.zero_le M) ((hoPQ.trans hoQa).trans haM) (hoQa.trans haM) hmatch).le
  · intro b p q _ hbM _ hpq hq
    exact (fullWindowCost_sampled hB hM (by omega) ((hpq.trans hq).trans hbM)
      (hq.trans hbM) hmatch).le
  · exact hgain

end Submission.Obl.br3_ren_wang.WeightedChart
