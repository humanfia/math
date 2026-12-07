import Submission.Obl.br3_ren_wang.ScalarMenuMatch
import Submission.Obl.br3_ren_wang.PointSourceAssembly
import Submission.Obl.br3_ren_wang.Narrow.ActualSourceProfiles

/-! The complete scalar selector gives actual point-prefix power gains. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.PointSourceAssembly

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI
open FiniteSourceMenu

/-- A genuine excess of an original point prefix gives a uniform power
gain, with gain and source tolerance fixed before the original block size. -/
theorem point_prefix_power {γ s d θ : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2) (hθ : 0 < θ) :
    PointPrefixPower s d θ γ := by
  have hsd : s < d := by linarith only [hgap, hγ]
  have hd0 : 0 ≤ d := (hs.trans hsd).le
  have hd2 : d ≤ 2 := by linarith only [hd, hs]
  let lo := (s + 2 * γ + d) / 2
  let hi := (d + 2 - s) / 2
  have hlo : s + 2 * γ < lo := by dsimp only [lo]; linarith only [hgap]
  have hlod : lo < d := by dsimp only [lo]; linarith only [hgap]
  have hdhi : d < hi := by dsimp only [hi]; linarith only [hd]
  have hhi : hi < 2 - s := by dsimp only [hi]; linarith only [hd]
  have ht : 0 ≤ (d + s) / 2 - γ := by linarith only [hd0, hγs]
  obtain ⟨eB, ε, ψ, heB, _heB4, hε, hψ, hmono, hpower⟩ :=
    uniform_certified_menu_power hγ hbase hs hs1 hγs hlo (hlod.trans hdhi).le hhi ht
  let ε₀ := min eB (min (ε / 2) ((hi - d) / 2))
  have hε₀ : 0 < ε₀ := lt_min heB (lt_min (half_pos hε) (half_pos (sub_pos.mpr hdhi)))
  have hε₀B : ε₀ ≤ eB := min_le_left _ _
  have hε₀ε : ε₀ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀hi : ε₀ ≤ (hi - d) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨e, he, n₀, hselect⟩ := Narrow.Scalar.uniform_fin_menu
    (s := s) (d := d) (γ := γ) (θ := θ / 2) (ε₀ := ε₀) (ε := ε)
    (eB := eB) (lo := lo) (hi := hi) hs hs1.le hsd.le
    (by linarith only [hd]) hγ (by linarith only [hγs, hs1])
    (show 0 < θ / 2 by positivity) hε₀ (by linarith only [hε₀ε, hε]) heB hε₀B
    hlod (by linarith only [hε₀hi, hdhi]) ψ (fun g _hg => hψ g) hmono
  obtain ⟨ηG, eGain, hηG, heGain, hpower⟩ := hpower e he
  obtain ⟨ηP, hηP, hprofiles⟩ :=
    Narrow.uniform_reserved_original_profiles hs.le hs1.le hd0 hd2 hθ he n₀
  let η := min ηG ηP
  have hη : 0 < η := lt_min hηG hηP
  have hηG' : η ≤ ηG := min_le_left _ _
  have hηP' : η ≤ ηP := min_le_right _ _
  refine ⟨eGain, η, heGain, hη, ?_⟩
  intro N hN
  obtain ⟨DG, cG, hDG, hcG, hcount⟩ := hpower N hN
  obtain ⟨DP, hDP, hdata⟩ := hprofiles N hN
  refine ⟨min DG DP, cG, lt_min hDG hDP, hcG, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprevious P m T src hexcess
  have hρDG : ρ < DG := hρD.trans_le (min_le_left _ _)
  have hρDP : ρ < DP := hρD.trans_le (min_le_right _ _)
  let H := n - 3
  obtain ⟨x₀, hx₀⟩ := src.cfg.1
  obtain ⟨hn₀H, hH, hρH, hp, k, hk, hkexcess⟩ :=
    hdata ρ hρ hρDP hρ1 n hscale hprevious P m T
      (src.mono_eta hρ hρ1.le hηP') hexcess x₀ hx₀
  have hHn : H ≤ n := Nat.sub_le _ _
  have hnH : n ≤ H + 3 := by dsimp only [H]; omega
  have hmenu := hselect H (Narrow.relativeGridProfile N P) (Narrow.relativeGridProfile N (T x₀))
    e hn₀H le_rfl hp ⟨k, hk, hkexcess⟩
  have hscheme := certified_menu_scheme_of_finMenu hs he hmenu
  exact hcount ρ hρ hρDG hρ1 n H hscale hH hHn hnH hρH d P m T hd2
    (src.mono_eta hρ hρ1.le hηG') x₀ hx₀ hscheme

/-- The actual point-prefix gain and the accepted prepared core close
the full soft recurrence. No remaining geometric input is assumed. -/
theorem actual_soft_core : SharpSoft.SoftCore :=
  soft_core_of_point_prefix_gains fun γ hγ hbase s d hs hs1 hd hgap hγs θ hθ =>
    point_prefix_power hγ hbase hs hs1 hd hgap hγs hθ

end Submission.Obl.br3_ren_wang.PointSourceAssembly
