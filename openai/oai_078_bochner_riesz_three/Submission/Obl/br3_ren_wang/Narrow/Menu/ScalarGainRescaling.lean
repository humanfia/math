-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ScalarGainRescaling.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ScalarGainRescaling.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ScalarGainRescaling.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.WindowCostSplitting

/-!
Profitable windows on a shortened terminal point interval lift to the
original unit clock. The ordinary head is split at the beginning of that
interval, where the original lower chord pays its prefix baseline.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- Exact scaling of the suffix head and the whole remaining tube cost. -/
theorem suffixBallCost_affine (h : ℝ → ℝ)
    (kO kC kF a L A C P Q U V p q r z : ℝ) (hL : L ≠ 0) :
    windowCost h kO a (a + L * A) (a + L * P) (a + L * Q) +
      terminalNestedCost (fun t => h (a + L * A + t) - h (a + L * A))
        kC kF (L * (1 - A)) (L * C) (L * U) (L * V)
        (L * p) (L * q) (L * r) (L * z) =
      L * ballUnequalCost (fun t => (h (a + L * t) - h a) / L)
        kO kC kF A C P Q U V p q r z := by
  unfold ballUnequalCost terminalNestedCost unequalNestedCost windowCost
  simp only [mul_add, add_mul, add_assoc]
  field_simp
  ring

/-- A genuine gain on a terminal subinterval is already a gain for the
original one-head profile game. No assumption of point periodicity or
pencil concavity is used. -/
theorem ScalarProfileGain.of_terminal_rescaling
    {h g : ℝ → ℝ} {s d γ L : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hγ : 0 ≤ γ) (hhzero : h 0 = 0)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hgain : ScalarProfileGain
      (fun t => (h (1 - L + L * t) - h (1 - L)) / L)
      (fun t => g (L * t) / L) s d γ) : ScalarProfileGain h g s d γ := by
  obtain ⟨A, C, α, β, e, hA, hC, hAC, hα, hα1, hβ, hβ1, he, hcoarse, hfine, hcost⟩ := hgain
  let a := 1 - L + L * A
  let c := L * C
  have hLA : 0 ≤ L * A := mul_nonneg hL.le hA
  have hLC : 0 ≤ L * C := mul_nonneg hL.le hC
  have ha0 : 0 ≤ a := by dsimp [a]; linarith only [hLA, hL1]
  have hac : a + c < 1 := by
    have hh := mul_lt_mul_of_pos_left hAC hL
    dsimp only [a, c]
    nlinarith only [hh]
  have ha1 : a ≤ 1 := by linarith only [hac, hLC]
  have hprefix : 0 ≤ 1 - L := by linarith only [hL1]
  have hjoin : 1 - L ≤ a := by dsimp only [a]; linarith only [hLA]
  have hAL : 0 ≤ d / 2 - (s / 2 - γ) := by linarith only [hsd, hγ]
  have hBL : 0 ≤ 1 - d / 2 - (s / 2 - γ) := by linarith only [hds, hγ]
  refine ⟨a, c, α, β, L * e, ha0, hLC, hac, hα, hα1, hβ, hβ1, mul_pos hL he, ?_, ?_, ?_⟩
  · intro t ht
    have htC : t / L ∈ Set.Icc (0 : ℝ) C :=
      ⟨div_nonneg ht.1 hL.le, (div_le_iff₀ hL).mpr (by dsimp [c] at ht; nlinarith only [ht.2])⟩
    have hh := (le_div_iff₀ hL).mp (hcoarse (t / L) htC)
    simpa only [mul_assoc, mul_div_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne'] using hh
  · intro t ht
    have htC : t / L ∈ Set.Icc (0 : ℝ) (1 - A - C) := by
      refine ⟨div_nonneg ht.1 hL.le, (div_le_iff₀ hL).mpr ?_⟩
      dsimp only [a, c] at ht
      nlinarith only [ht.2]
    have hh := mul_le_mul_of_nonneg_left (hfine (t / L) htC) hL.le
    have heq : L * (C + t / L) = c + t := by dsimp only [c]; field_simp
    dsimp only at hh
    rw [heq] at hh
    simp only [mul_sub, mul_div_cancel₀ _ hL.ne'] at hh
    have hel : L * (β * (t / L)) = β * t := by field_simp
    rw [hel] at hh
    exact hh
  · intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
    obtain ⟨P, Q, hP, hPQ, hQ, hhead⟩ :=
      windowCost_prefix_baseline hAL hBL hprefix hjoin ha1 hoP hoPQ hoQ hhzero hhbase
    have divn (x : ℝ) : L * (x / L) = x := by field_simp
    have hP' : 0 ≤ (P - (1 - L)) / L := div_nonneg (sub_nonneg.mpr hP) hL.le
    have hPQ' : (P - (1 - L)) / L ≤ (Q - (1 - L)) / L :=
      div_le_div_of_nonneg_right (by linarith only [hPQ]) hL.le
    have hQ' : (Q - (1 - L)) / L ≤ A := by
      apply (div_le_iff₀ hL).mpr
      dsimp only [a] at hQ
      linarith only [hQ]
    have hu' : 0 ≤ u / L := div_nonneg hu hL.le
    have huv' : u / L ≤ v / L := div_le_div_of_nonneg_right huv hL.le
    have hv' : v / L ≤ 1 - A - C := by
      apply (div_le_iff₀ hL).mpr
      dsimp only [a, c] at hv
      nlinarith only [hv]
    have hup' : u / L ≤ p / L := div_le_div_of_nonneg_right hup hL.le
    have hpq' : p / L ≤ q / L := div_le_div_of_nonneg_right hpq hL.le
    have hq' : q / L ≤ u / L + C := by
      apply (div_le_iff₀ hL).mpr
      rw [add_mul, div_mul_cancel₀ _ hL.ne']
      dsimp only [c] at hq
      nlinarith only [hq]
    have hvr' : v / L ≤ r / L := div_le_div_of_nonneg_right hvr hL.le
    have hrz' : r / L ≤ z / L := div_le_div_of_nonneg_right hrz hL.le
    have hz' : z / L ≤ v / L + C := by
      apply (div_le_iff₀ hL).mpr
      rw [add_mul, div_mul_cancel₀ _ hL.ne']
      dsimp only [c] at hz
      nlinarith only [hz]
    have hh := mul_le_mul_of_nonneg_left
      (hcost ((P - (1 - L)) / L) ((Q - (1 - L)) / L)
        (u / L) (v / L) (p / L) (q / L) (r / L) (z / L)
        hP' hPQ' hQ' hu' huv' hv' hup' hpq' hq' hvr' hrz' hz') hL.le
    have hscale := suffixBallCost_affine h (s / 2 - γ) (α / 2 - γ) (β / 2 - γ)
      (1 - L) L A C ((P - (1 - L)) / L) ((Q - (1 - L)) / L)
      (u / L) (v / L) (p / L) (q / L) (r / L) (z / L) hL.ne'
    simp only [divn] at hscale
    have hPP : 1 - L + (P - (1 - L)) = P := by ring
    have hQQ : 1 - L + (Q - (1 - L)) = Q := by ring
    have hterm : L * (1 - A) = 1 - a := by dsimp only [a]; ring
    rw [hPP, hQQ, hterm] at hscale
    change windowCost h (s / 2 - γ) (1 - L) a P Q +
      terminalNestedCost (fun t => h (a + t) - h a)
        (α / 2 - γ) (β / 2 - γ) (1 - a) c u v p q r z = _ at hscale
    unfold ballUnequalCost
    nlinarith only [hh, hscale, hhead]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
