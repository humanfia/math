-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/CoreEngine/SoftProfiles/CellGain.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this LOT tree, o005, x0114 commit 9f975790db5c0567730c74f5850468e0548f354b.
-- Source: Submission/Obl/br3_ren_wang/SoftProfiles/CellGain.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CellModelPrefixes
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoreEngine.SoftProfiles.FinestControlled

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoreEngine.SoftProfiles

open Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Rate)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh cell)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- The actual finest gain applies in every complementary original point
cell. The bound retains the ORIGINAL fibre size after the full canonical
model, its source tolerances, and its new point-prefix bounds. -/
theorem cell_gain_on_core {κ γ s d θ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hsd : s + κ ≤ d) (hd : d < 2 - s) (hgap : γ < (d - s) / 2)
    (hσgap : κ ≤ d - ((d + s) / 2 - γ)) (hγs : γ ≤ s / 2)
    (hσhi : d - ((d + s) / 2 - γ) ≤ 1 - κ)
    (hθ : 0 < θ)
    (hbase : ∀ v w : ℝ, κ ≤ v → v ≤ 1 - κ → v + κ ≤ w → w ≤ 2 - v →
      Rate v w ((w + v) / 2 - γ)) :
    ∃ e η ψ : ℝ, 0 < e ∧ 0 < η ∧ 0 < ψ ∧ ∀ N : ℕ,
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
      ∀ k : ℕ, k ≤ n →
        (∃ x ∈ P, ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
          (((T x).image (blockGrid N k)).card : ℝ)) →
      ∀ x₀ ∈ P,
        (1 / 3136 : ℝ) * (mesh N k) ^ (-(((d + s) / 2 - γ) + e)) * m ≤
          (((cell P (blockGrid N (n - k)) x₀).biUnion T).card : ℝ) := by
  classical
  have hspos : 0 < s := hκ.trans_le hs
  have hdpos : 0 < d := by linarith
  let t := (d + s) / 2 - γ
  have ht : 0 ≤ t := by dsimp [t]; linarith
  obtain ⟨e, ηF, ψF, DF, he, hηF, hψF, hDF, hfinest⟩ :=
    finest_controlled_gain_on_core hκ hγ hs hs1 hsd hd hgap hσgap hγs hσhi
      (show 0 < θ / 2 by positivity) hbase
  obtain ⟨η, ψ, hη, hψ, hcells⟩ := CanonicalDegree.cell_local_model_with_prefixes
    hspos (by linarith) hdpos.le (by linarith) hθ hηF hψF hDF
  refine ⟨e, η, ψ, he, hη, hψ, ?_⟩
  intro N
  obtain ⟨D, hD, hcellN⟩ := hcells N
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hm hcfg hmcap hregP hregT hprefix k hkn hexcess x₀ hx₀
  obtain ⟨Q, m', μ', V, _hQsub, _hQ, _hQcard, hsmall, hm', _hμ', hmass,
      hmexcess, hcfgLocal, hlift, hbits⟩ :=
    hcellN ρ hρ hρD hρ1 n hscale hprev P m T hm hcfg hmcap hregP hregT hprefix k hkn hexcess x₀ hx₀
  have hR : 0 < mesh N k := Submission.Obl.br3_rw_multiscale_of_expansion.mesh_pos N k
  have hδ : 0 < 3 * mesh N k / 4 := by positivity
  have hbound := hfinest (3 * mesh N k / 4) hδ (hsmall.trans_le (min_le_left _ _))
    (hsmall.trans_le (min_le_right _ _))
    (Q.image (localPoint (ρ / mesh N k) x₀)) m' V hm' hcfgLocal hbits hmexcess.le
  have hpow : (mesh N k) ^ (-(t + e)) ≤ (3 * mesh N k / 4) ^ (-(t + e)) :=
    Real.rpow_le_rpow_of_nonpos hδ (by linarith) (by linarith)
  have hmass' := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ (1 / 3136 : ℝ) * (mesh N k) ^ (-(t + e)) by positivity)
  have hmodel' := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg μ')
  calc
    _ ≤ (mesh N k) ^ (-(t + e)) * m' * μ' := by nlinarith only [hmass']
    _ ≤ (3 * mesh N k / 4) ^ (-(t + e)) * m' * μ' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ (μ' : ℝ) * (((Q.image (localPoint (ρ / mesh N k) x₀)).biUnion V).card : ℝ) := by
      convert hmodel' using 1 <;> ring
    _ ≤ _ := hlift

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoreEngine.SoftProfiles
