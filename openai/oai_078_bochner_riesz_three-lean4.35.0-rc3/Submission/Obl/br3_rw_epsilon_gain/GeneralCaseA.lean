-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralCaseA.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralWindowContradiction
import Submission.Obl.br3_rw_epsilon_gain.GeneralCaseACalibration
import Submission.Obl.br3_rw_epsilon_gain.GeneralDenseWindow
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushTop

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Submission.Obl.br3_rw_epsilon_gain.TorusGrid
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open scoped Classical

/-- The general point-dimension Case A follows from the bounded graph
projection exclusion. All windows, moments, directions and codes are actual. -/
theorem caseALeaf_of_bounded {s θ : ℝ} (hs : 0 < s) (hsθ : s < θ) (hθ : θ ≤ 1)
    (hbounded : ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      BoundedLineGraphExclusion.{0} (2 * s) (θ - s) ((1 - s) / 2) η D) :
    CaseALeaf s θ := by
  intro c L hc hL
  let c' := c / 2
  let L' := 2 * L
  let γ := c' / L'
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hL' : 1 ≤ L' := by dsimp [L']; linarith
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hβ : 0 < θ - s := sub_pos.mpr hsθ
  have hβ1 : θ - s ≤ 1 := by linarith
  obtain ⟨η, D, hη, hD, hexcl⟩ := hbounded
  obtain ⟨ζ, rF, δF, hζ, hrF, hδF, hfalse⟩ :=
    fine_two_ends_reduction hβ.le hβ1 hη hD hγ hexcl
  obtain ⟨ℓ, ν, d₀, εK, hℓ, hℓ1, hν, hν1, hd₀, hεK, hεK1, NK, hNK, hKcut⟩ :=
    caseA_calibration hs.le hsθ hθ hγ hζ
  obtain ⟨rM, hrM, _, hmoment⟩ := single_tube_pin_moment hs.le hsθ hθ hν hν1
  let e := γ * ζ / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨εD, hεD, ND, hDcut⟩ := denseWindowLeaf hs.le hsθ hθ e he
  let δG := min (δF / 2) (1 / 2)
  have hδG : 0 < δG := lt_min (by positivity) (by norm_num)
  obtain ⟨NG, _, hGcut⟩ := caseA_geometry_cutoff hc' hL' hδG
  obtain ⟨NT, hNT⟩ := exists_nat_gt (4 * L + 4 * L / c + 1)
  let d := min d₀ (γ * ζ / 12)
  let ε' := min εK εD
  have hd : 0 < d := lt_min hd₀ (by positivity)
  have hε' : 0 < ε' := lt_min hεK hεD
  obtain ⟨rS, hrS, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := γ * ζ / 2) (B := (2 : ℝ) ^ (-ζ)) (by positivity) (by positivity)
  refine ⟨d, ε', hd, hε', max NK (max ND (max NG NT)), ?_⟩
  intro n hn
  have hnK : NK ≤ n := (le_max_left _ _).trans hn
  have hnD : ND ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnG : NG ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnT : NT ≤ n := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnpos : 0 < n := hNK.trans_le hnK
  have hnL : 4 * L ≤ (n : ℝ) := by
    have hh : (NT : ℝ) ≤ n := by exact_mod_cast hnT
    have hp : 0 < 4 * L / c := by positivity
    linarith
  have hnc : 4 * L / c ≤ (n : ℝ) := by
    have hh : (NT : ℝ) ≤ n := by exact_mod_cast hnT
    linarith
  obtain ⟨rK, hrK, hrK52, hnum⟩ := hKcut n hnK
  obtain ⟨rD, hrD, hdense⟩ := hDcut n hnD
  obtain ⟨rG, hrG, _, hgeom⟩ := hGcut n hnG
  refine ⟨min rD (min rK (min rG (min rS (min rM rF)))),
    lt_min hrD (lt_min hrK (lt_min hrG (lt_min hrS (lt_min hrM hrF)))), ?_⟩
  intro r ε₀ ε κ P Ds S J₀ cls J₁ tb hr hrr hε₀ hε₀small hε hεsmall hκ hκsmall H
    p₀ hp₀ h a han hna hah hgap hmin hunif
  obtain ⟨hrD', hrr⟩ := le_min_iff.mp hrr
  obtain ⟨hrK', hrr⟩ := le_min_iff.mp hrr
  obtain ⟨hrG', hrr⟩ := le_min_iff.mp hrr
  obtain ⟨hrS', hrr⟩ := le_min_iff.mp hrr
  obtain ⟨hrM', hrF'⟩ := le_min_iff.mp hrr
  have hr52 : r ≤ 1 / 52 := hrK'.trans hrK52
  have hr1 : r < 1 := by linarith
  have hwin := caseA_trim_window hc hL hnpos han hnL hnc hna hah hgap
  let a' := a - 1
  have hha : h < a' := hwin.1
  have ha'n : a' < n := hwin.2.1
  have hna' : (n : ℝ) ≤ L' * a' := hwin.2.2.1
  have hah' : (a' : ℝ) ≤ 2 * h := hwin.2.2.2.1
  have hgap' : (h : ℝ) + c' * a' ≤ a' := hwin.2.2.2.2
  have hh0 := (caseA_window_indices hc hL hnpos hna hah hgap).1
  have hhn : h ≤ n := hha.le.trans ha'n.le
  obtain ⟨hrR, hRρ, hsquare, hρsmall, htolG, htolγ⟩ :=
    hgeom r hr hrG' h a' ha'n hna' hah' hgap'
  let ρ := palScale r n h
  let R := palScale r n a'
  let tok := tubeTol (27 * R) (16 * ρ) (ρ / 2)
  have hρ : 0 < ρ := palScale_pos hr h
  have hR : 0 < R := palScale_pos hr a'
  have htok : 0 < tok := tubeTol_pos (by positivity) (by positivity) (by positivity)
  have htol : tok < δF := (htolG.trans (min_le_left _ _)).trans_lt (by linarith)
  have htok1 : tok ≤ 1 := (htolG.trans (min_le_right _ _)).trans (by norm_num)
  have hlines : ((S.image cls).card : ℝ) ≤ r ^ (-(2 * s) - ε₀) := by
    have hsub : S.image cls ⊆ J₀ := by
      intro j hj
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
      exact H.cls_mem q (H.sub hq)
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (H.fail.few_lines J₀ H.lines_sub H.lines_sep).le
  obtain ⟨hrℓ, hfar, hbudget, hKK, hAA, hCC⟩ := hnum r ε₀ ε κ d (S.image cls).card tok hr hrK'
    hε₀.le (hε₀small.trans (min_le_left _ _)) hε.le (hεsmall.trans (min_le_left _ _))
    hκ.le (hκsmall.trans (min_le_left _ _)) hd.le (min_le_left _ _) hlines htok htok1 htolγ
  obtain ⟨T, hT, hTdense⟩ := hdense r ε₀ ε κ P Ds S J₀ cls J₁ tb hr hrD'
    hε₀ (hε₀small.trans (min_le_right _ _)) hε (hεsmall.trans (min_le_right _ _))
    hκ (hκsmall.trans (min_le_right _ _)) H d hd.le p₀ hp₀ h a' hh0 hha ha'n.le
    (fun i hhi hia => hmin i hhi (hia.trans (Nat.sub_le a 1))) hunif
  have hbudgetD : 3 * d + e ≤ γ * ζ / 2 := by
    have hh : d ≤ γ * ζ / 12 := min_le_right _ _
    dsimp [e]
    linarith only [hh]
  have h2fit : (2 : ℝ) ^ ζ * r ^ (γ * ζ / 2) ≤ 1 := by
    calc
      _ ≤ (2 : ℝ) ^ ζ * 2 ^ (-ζ) :=
        mul_le_mul_of_nonneg_left (hsmall r hr hrS') (Real.rpow_nonneg (by norm_num) _)
      _ = 1 := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
  have hdensity : tok ^ ζ ≤ r ^ (3 * d + e) := by
    calc
      _ ≤ (2 * r ^ γ) ^ ζ := Real.rpow_le_rpow htok.le htolγ hζ.le
      _ = (2 : ℝ) ^ ζ * r ^ (γ * ζ) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
      _ = ((2 : ℝ) ^ ζ * r ^ (γ * ζ / 2)) * r ^ (γ * ζ / 2) := by
        rw [mul_assoc, ← Real.rpow_add hr]
        congr 1
        ring
      _ ≤ r ^ (γ * ζ / 2) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h2fit (Real.rpow_nonneg hr.le _)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr hr1.le hbudgetD
  have htRatio : tok ≤ 2 * (R / ρ) := by
    dsimp [tok]
    rw [tubeTol_half hρ, mul_div_assoc', div_le_div_iff₀ (by positivity) hρ]
    nlinarith only [hsquare, hR, hρ]
  have hcode := caseA_code_transfer hρ hR htok hs.le htRatio hCC
  have hexp : -((1 - s) / 2 + s) = -(1 - (1 - s) / 2) := by ring
  rw [hexp] at hcode
  have hMom := fun i hi hrw hw2 => hmoment r ε₀ ε κ n P Ds S J₀ cls J₁ tb hrM'
    (hεsmall.trans ((min_le_left _ _).trans hεK1)) hbudget hnpos H i hi hrw hw2
  refine H.window_contradiction hs.le hsθ hθ hfalse hnpos hr1 (by linarith) 
    (hεsmall.trans ((min_le_left _ _).trans hεK1)) hp₀ ha'n.le hhn hrR hRρ hsquare hρsmall
    hunif hrℓ hfar (by positivity : 0 ≤ r ^ (-ν)) hMom hT hrF' htol htolγ
    ((le_max_of_le_left (le_max_right _ _)).trans hKK) ((le_max_right _ _).trans hKK) hAA hcode ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans hTdense

/-- The bounded Bourgain theorem completes Case A for every positive
bush dimension below the point dimension, including parameter dimension below one. -/
theorem caseALeaf {s θ : ℝ} (hs : 0 < s) (hsθ : s < θ) (hθ : θ ≤ 1) : CaseALeaf s θ := by
  apply caseALeaf_of_bounded hs hsθ hθ
  have hs1 : s < 1 := hsθ.trans_le hθ
  obtain ⟨η, D, hη, hD, _, he⟩ := bounded_line_graph_exclusion.{0}
    (d := 2 * s) (β := θ - s) (γ := (1 - s) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨η, D, hη, hD, he⟩

/-- A quantitative failed configuration is impossible for every `0<s<theta<=1`.
This assembles all constructed leaves and the actual bounded projection theorem. -/
theorem failure_impossible {s θ : ℝ} (hs : 0 < s) (hsθ : s < θ) (hθ : θ ≤ 1) :
    FailureImpossible s θ :=
  failure_impossible_of_caseA hs hsθ hθ (caseALeaf hs hsθ hθ)

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
