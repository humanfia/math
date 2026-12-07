-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/CoreEngine/SoftProfiles/CoarseControlled.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this LOT tree, o005, x0114 commit 9f975790db5c0567730c74f5850468e0548f354b.
-- Source: Submission/Obl/br3_ren_wang/SoftProfiles/CoarseControlled.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoreEngine.SoftProfiles.CellGain
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CellGainScalar

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoreEngine.SoftProfiles

open Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Rate)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_succ mesh_window_factor cell)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- The actual local gains combine into a global gain once every reverse
fibre has its stated occupied-cell bound. The gain, tolerance, and reverse
allowance are fixed before the original block length. -/
theorem coarse_controlled_gain_on_core {κ γ s d θ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hsd : s + κ ≤ d) (hd : d < 2 - s) (hgap : γ < (d - s) / 2)
    (hσgap : κ ≤ d - ((d + s) / 2 - γ)) (hγs : γ ≤ s / 2)
    (hσhi : d - ((d + s) / 2 - γ) ≤ 1 - κ)
    (hθ : 0 < θ)
    (hbase : ∀ v w : ℝ, κ ≤ v → v ≤ 1 - κ → v + κ ≤ w → w ≤ 2 - v →
      Rate v w ((w + v) / 2 - γ)) :
    ∃ e η ψ v : ℝ, 0 < e ∧ 0 < η ∧ 0 < ψ ∧ 0 < v ∧ ∀ N : ℕ,
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        0 < m → Configuration ρ η s d m P T →
        (m : ℝ) ≤ ρ ^ (-s - θ / 2) →
        (∀ j : ℕ, j ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (cell P (blockGrid N j) x).card = (cell P (blockGrid N j) y).card) →
        (∀ j : ℕ, j ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          (cell (T x) (blockGrid N j) l).card = (cell (T y) (blockGrid N j) l').card) →
        (∀ j : ℕ, j ≤ n → ((P.image (blockGrid N j)).card : ℝ) ≤
          ρ ^ (-ψ) * (mesh N j) ^ (-d)) →
        (∀ l ∈ P.biUnion T, ∀ j : ℕ,
          (((P.filter (fun x => l ∈ T x)).image (blockGrid 1 j)).card : ℝ) ≤
            ρ ^ (-v) * ((2 : ℝ) ^ j) ^ (d - ((d + s) / 2 - γ))) →
        (∃ x ∈ P, ∃ k : ℕ, k ≤ n ∧
          ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
            (((T x).image (blockGrid N k)).card : ℝ)) →
        ρ ^ (-(((d + s) / 2 - γ) + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  let t := (d + s) / 2 - γ
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hspos : 0 < s := hκ.trans_le hs
  have hdpos : 0 < d := by linarith
  let ζ := θ / 4
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  obtain ⟨eC, ηC, ψ, heC, hηC, hψ, hcell⟩ :=
    cell_gain_on_core hκ hγ hs hs1 hsd hd hgap hσgap hγs hσhi hθ hbase
  let b := ζ * eC
  have hb : 0 < b := mul_pos hζ heC
  let v := b / 8
  let η := min ηC v
  let e := b / 4
  have hv : 0 < v := by dsimp [v]; positivity
  have hη : 0 < η := lt_min hηC hv
  have he : 0 < e := by dsimp [e]; positivity
  have hηC' : η ≤ ηC := min_le_left _ _
  have hηv : η ≤ v := min_le_right _ _
  obtain ⟨Dl, hDl, hlogcost⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    (show 0 < θ / 2 by positivity) (by norm_num : (0 : ℝ) < 32)
  obtain ⟨Dc, hDc, hcost⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    (show 0 < b / 2 by positivity) (show 0 < 3136 * (2 : ℝ) ^ d by positivity)
  refine ⟨e, η, ψ, v, he, hη, hψ, hv, ?_⟩
  intro N
  obtain ⟨DM, hDM, hlocal⟩ := hcell N
  obtain ⟨Ds, hDs, hscalecost⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    hζ (show 0 < 4 * (2 : ℝ) ^ N by positivity)
  refine ⟨min DM (min Dl (min Dc Ds)), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hm hcfg hmcap hregP hregT hprefix hreverse hwitness
  obtain ⟨hρDM, hρDl, hρDc, hρDs⟩ : ρ < DM ∧ ρ < Dl ∧ ρ < Dc ∧ ρ < Ds := by
    simpa only [lt_min_iff] using hρD
  obtain ⟨x, hx, k, hkn, hexcess⟩ := hwitness
  let R := mesh N k
  let w := mesh N (n - k)
  have hR : 0 < R := mesh_pos N k
  have hw : 0 < w := mesh_pos N (n - k)
  have hlog : Real.log 16 < θ / 2 * Real.log (1 / ρ) := by
    have hh := hlogcost ρ hρ hρDl
    have h16 : 16 * ρ ^ (θ / 2) < 1 := by nlinarith
    have hh' := Real.log_lt_log (show 0 < 16 * ρ ^ (θ / 2) by positivity) h16
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hρ _).ne', Real.log_rpow hρ,
      Real.log_one] at hh'
    rw [one_div, Real.log_inv]
    linarith
  have hscales := CanonicalDegree.scales_of_fibre_excess N k hρ hρ1 hspos (by linarith) hθ
    (le_refl (θ / 2)) hlog (T x) (hcfg.line_bound x hx)
    (by simpa only [hcfg.card_eq x hx] using hmcap) hexcess
  have hRρ : R ≤ ρ ^ ζ := hscales.1.le
  have hfactor : mesh N n = R * w := mesh_window_factor N k n hkn
  have hproduct : w * R ≤ ρ := by nlinarith only [hscale, hfactor, hρ]
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    simp only [hn0, mesh, Nat.mul_zero, pow_zero, div_one] at hscale
    linarith
  have hpred : mesh N (n - 1) = (2 : ℝ) ^ N * mesh N n := by
    simpa only [Nat.sub_add_cancel hn] using mesh_succ N (n - 1)
  have hcoefScale : (4 * (2 : ℝ) ^ N) * R ≤ 1 :=
    (mul_le_mul_of_nonneg_left hRρ (by positivity)).trans (hscalecost ρ hρ hρDs)
  have hρw : ρ ≤ 2 * w := by
    have hh := mul_le_mul_of_nonneg_right hcoefScale hw.le
    have hp := hprev
    rw [hpred, hfactor] at hp
    nlinarith only [hp, hh, hw]
  have hparent := CanonicalDegree.parent_mass_lower hρ hρ1 hη.le hdpos.le hρw
    hcfg.point_nc (hregP (n - k) (by omega)) hx
  have hlocal' := hlocal ρ hρ hρDM hρ1 n hscale hprev P m T hm
    (hcfg.weaken hρ hρ1.le hηC' le_rfl le_rfl) hmcap hregP hregT hprefix k hkn ⟨x, hx, hexcess⟩
  have hsum := union_bound_from_cells P T (blockGrid N (n - k))
    (H := (1 / 3136 : ℝ) * R ^ (-(t + eC)) * m)
    (K := ρ ^ (-v) * w ^ (-(d - t))) (by
      intro c hc
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
      exact hlocal' y hy) (by
      intro l hl
      have hh := hreverse l hl (N * (n - k))
      have heq : blockGrid 1 (N * (n - k)) = blockGrid N (n - k) := by
        funext z i
        simp only [blockGrid, Nat.one_mul]
      simpa only [heq, w, mesh, one_div, ← Real.rpow_neg_eq_inv_rpow, neg_neg] using hh)
  exact cell_gain_scalar hρ hρ1.le hR hw ht heC.le (Nat.cast_nonneg m) hRρ hproduct
    (show e + η + v ≤ ζ * eC / 2 by
      change ζ * eC / 4 + η + ζ * eC / 8 ≤ ζ * eC / 2
      have hh : η ≤ ζ * eC / 8 := hηv
      linarith)
    (hcost ρ hρ hρDc) hparent hsum

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoreEngine.SoftProfiles
