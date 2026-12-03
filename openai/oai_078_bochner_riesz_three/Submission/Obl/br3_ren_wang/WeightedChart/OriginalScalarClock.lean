import Submission.Obl.br3_ren_wang.WeightedChart.FullWindowFunctional

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open ProfileFunctional Supercritical

/-- Exact original grid samples preserve the raw central ordinary cost.
Only the supplied integer values are used; no regularity of h is needed. -/
theorem originalWindowCost_sampled {N M a b u v : ℕ}
    (hN : 0 < N) (hM : 0 < M) (P : Finset Plane)
    {h : ℝ → ℝ} {κ C : ℝ}
    (ha : a ≤ M) (hu : u ≤ M) (hv : v ≤ M)
    (hmatch : ∀ j ≤ M,
      ((N : ℝ) * Real.log 2) * M * h ((j : ℝ) / M) =
        Real.log (((P.image (blockGrid N j)).card : ℝ)) - C) :
    (((N : ℝ) * Real.log 2) * M) *
      windowCost h κ ((a : ℝ) / M) ((b : ℝ) / M) ((u : ℝ) / M) ((v : ℝ) / M) =
        originalWindowCost N P κ a b u v := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let B := (N : ℝ) * Real.log 2
  let L := B * M
  have hc : L * (κ * ((v : ℝ) / M - (u : ℝ) / M) +
      ((b : ℝ) / M - (v : ℝ) / M)) =
      B * (κ * ((v : ℝ) - u) + ((b : ℝ) - v)) := by
    dsimp only [L]
    field_simp [hMr.ne']
  have ha' := hmatch a ha
  have hu' := hmatch u hu
  have hv' := hmatch v hv
  rw [originalWindowCost_log hN]
  unfold windowCost
  dsimp only [L, B] at hc
  nlinarith only [ha', hu', hv', hc]

/-- A raw unequal-pencil scalar gain realizes the two ACTUAL finite
profiles in the proved original-source counting backend. -/
theorem scalar_gain_realizes_original_profiles
    {N J a k M t : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hfit : a + k ≤ M) (hmesh : tubeClockScale N a k M ≤ mesh J t)
    (P : Finset Plane) (h : ℝ → ℝ) {E κO κC κF G C : ℝ}
    (hend : (N : ℝ) * (M - (a + k) : ℕ) ≤ (J : ℝ) * t + E)
    (hmatch : ∀ j ≤ M,
      ((N : ℝ) * Real.log 2) * M * h ((j : ℝ) / M) =
        Real.log (((P.image (blockGrid N j)).card : ℝ)) - C)
    (hgain : ∀ oP oQ u v p q r z : ℝ,
      0 ≤ oP → oP ≤ oQ → oQ ≤ (a : ℝ) / M →
      0 ≤ u → u ≤ v → v ≤ 1 - (a : ℝ) / M - (k : ℝ) / M →
      u ≤ p → p ≤ q → q ≤ u + (k : ℝ) / M →
      v ≤ r → r ≤ z → z ≤ v + (k : ℝ) / M →
      G ≤ ballUnequalCost h κO κC κF ((a : ℝ) / M) ((k : ℝ) / M)
        oP oQ u v p q r z) :
    ((N : ℝ) * Real.log 2) * M * G - (((|κF| + 1) * N + E) * Real.log 2) ≤
      originalWindowProfile N P κO 0 a +
        inheritedWindowProfile J
          (fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a k M J j))).card : ℝ)) -
            Real.log (((P.image (blockGrid N a)).card : ℝ)) +
            originalWindowProfile N P κC (chartParentLevel N a k M J j) k) κF 0 t := by
  apply scalar_gain_realizes_clock_infimum hN hM hfit hmesh
    (fun j => Real.log (((P.image (blockGrid N j)).card : ℝ))) h
    (originalWindowCost N P κO) (originalWindowCost N P κC)
    (windowCost h κO) (windowCost h κC) hend hmatch
  · intro oP oQ hoPQ hoQa
    have haM : a ≤ M := by omega
    simpa only [Nat.cast_zero, zero_div] using
      (originalWindowCost_sampled (κ := κO) (b := a) hN hM P
        (Nat.zero_le M) ((hoPQ.trans hoQa).trans haM) (hoQa.trans haM) hmatch).le
  · intro b p q _ hbM _ hpq hq
    exact (originalWindowCost_sampled hN hM P (by omega) ((hpq.trans hq).trans hbM)
      (hq.trans hbM) hmatch).le
  · intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
    have hh := hgain oP oQ u v (p - (a : ℝ) / M) (q - (a : ℝ) / M)
      (r - (a : ℝ) / M) (z - (a : ℝ) / M) hoP hoPQ hoQ hu huv hv
      (by linarith only [hup]) (by linarith only [hpq]) (by linarith only [hq])
      (by linarith only [hvr]) (by linarith only [hrz]) (by linarith only [hz])
    have heq := ballPairCost_eq_ballUnequalCost h κO κC κF ((a : ℝ) / M) ((k : ℝ) / M)
      oP oQ u v (p - (a : ℝ) / M) (q - (a : ℝ) / M)
      (r - (a : ℝ) / M) (z - (a : ℝ) / M)
    have hp' : (a : ℝ) / M + (p - (a : ℝ) / M) = p := by ring
    have hq' : (a : ℝ) / M + (q - (a : ℝ) / M) = q := by ring
    have hr' : (a : ℝ) / M + (r - (a : ℝ) / M) = r := by ring
    have hz' : (a : ℝ) / M + (z - (a : ℝ) / M) = z := by ring
    rw [hp', hq', hr', hz'] at heq
    exact hh.trans_eq heq.symm

end Submission.Obl.br3_ren_wang.WeightedChart
