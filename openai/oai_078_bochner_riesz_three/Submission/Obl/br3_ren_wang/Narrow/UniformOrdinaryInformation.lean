-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/UniformOrdinaryInformation.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/UniformOrdinaryInformation.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.UniformPrefixWindows
import Submission.Obl.br3_ren_wang.Narrow.OrdinaryInformation
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.InteriorAux

/-!
A supplied incidence rate yields the ordinary-window information rate
with arbitrary positive output loss. The source tolerance precedes `N`,
including when the pencil dimension is increased using its actual
original prefixes. No final profile selection is assumed here.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)
open MI

/-- One ordinary window estimate at fixed source tolerance and scale
threshold; all original source data remain quantified after them. -/
def WindowInformationAt (σ v r ℓ ε η : ℝ) (N : ℕ) (D : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
  ∀ n a b : ℕ, a ≤ b → b ≤ n → mesh N n ≤ ρ / 4 →
    ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
  ∀ (s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
    0 ≤ s → s ≤ 1 → Source ρ η s d N n P m T →
    (∀ k : ℕ, a ≤ k → k ≤ b →
      v * ((k : ℝ) - a) ≤ gridLogProfile N P k - gridLogProfile N P a) →
    (∀ x ∈ P, ∀ j ≤ b - a,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-η) * (mesh N j) ^ σ * ((T x).image (blockGrid N j)).card) →
    ∀ _ : Nonempty (IΩ P T),
      (r - ε) * Real.log (1 / wmesh N a b) - 1 ≤
        information (incLaw P T m) (gLab N a b P T) (cLab N b P T) (cLab N a P T)

/-- Quantitative ordinary-window information from one supplied rate,
with the exact pre-block-length tolerance order. -/
theorem uniform_window_information_of_rate {σ v r ℓ ε : ℝ}
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hv : 0 ≤ v) (hv2 : v ≤ 2)
    (hr : 0 ≤ r) (hr2 : r ≤ 2) (hR : RFrozen σ v r)
    (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      WindowInformationAt σ v r ℓ ε η N D := by
  classical
  by_cases hactive : ε ≤ r
  · obtain ⟨ηR, DR, cR, hηR, hDR, hcR, hboundR⟩ := hR (ε / 4) (by positivity)
    let μ := min (ε / 8) (ηR / 8)
    have hμ : 0 < μ := lt_min (by positivity) (by positivity)
    have hμε : μ ≤ ε / 8 := min_le_left _ _
    have hμη : μ ≤ ηR / 8 := min_le_right _ _
    let α' := ε / 4 + 2 * μ
    have hα' : 0 ≤ α' := by dsimp only [α']; positivity
    have hα'ε : α' ≤ ε / 2 := by dsimp only [α']; linarith
    obtain ⟨η, hη, hgeo⟩ := exists_uniform_prefix_window_wcfg hℓ
      (show 0 < ηR / 8 by positivity)
    obtain ⟨σpar, hσpar, _, hpar⟩ := window_params_small hr hr2
      (show 0 ≤ ε / 4 by positivity) hμ (show ε / 4 + 2 * μ ≤ α' by rfl)
      (show 0 < cR / (17 : ℝ) ^ 2 by positivity) (show 0 ≤ ηR / 8 by positivity)
      (show ηR / 8 + μ < ηR / 2 by linarith) (show 0 < ε / 8 by positivity)
    obtain ⟨σthin, hσthin, hthin⟩ := exists_thin_loss hηR
    let u := min (σpar / 2) (min (σthin / 2) (DR / 16))
    have hu : 0 < u := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hupar : u < σpar := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have huthin : u < σthin := lt_of_le_of_lt
      ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    have huD : u ≤ DR / 16 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨η, hη, ?_⟩
    intro N hN
    obtain ⟨Dg, hDg, hgeoN⟩ := hgeo N hN
    refine ⟨min Dg (u ^ (1 / ℓ)), lt_min hDg (Real.rpow_pos_of_pos hu _), ?_⟩
    intro ρ hρ hρD hρ1 n a b hab hb hscale hρmesh hwindow s d P m T
      hs hs1 hsource hlower hprefix hΩ
    letI := hΩ
    have hpow : ρ ^ ℓ < u := by
      have hh := Real.rpow_lt_rpow hρ.le (hρD.trans_le (min_le_right _ _)) hℓ
      have he : (1 / ℓ) * ℓ = (1 : ℝ) := by field_simp
      rw [← Real.rpow_mul hu.le, he, Real.rpow_one] at hh
      exact hh
    let w := wmesh N a b
    have hw : 0 < w := wmesh_pos N a b
    have hwU : w < u := hwindow.trans_lt hpow
    have hw1 : w < 1 := hwindow.trans_lt (Real.rpow_lt_one hρ.le hρ1 hℓ)
    obtain ⟨hδX, hδη, hbad⟩ := hpar w hw (hwU.trans hupar).le
    have hX : ∀ (Q : Finset Plane) (m' : ℕ) (V : Plane → Finset Plane),
        Adm w (ηR / 2) 8 σ v Q m' V →
          ((cR / (17 : ℝ) ^ 2) * (8 * w) ^ (-r + ε / 4)) * m' ≤
            ((Q.biUnion V).card : ℝ) := by
      intro Q m' V hcfg
      have hh := window_bound_of_RFrozen hboundR hcR.le hw
        (show 8 * w < DR by linarith only [hwU, huD, hDR])
        (hthin w hw (hwU.trans huthin))
        (fun _ => True) (fun _ _ _ _ => trivial) Q m' V hcfg trivial
      convert hh using 1 <;> ring
    have hW := hgeoN ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 n a b hab hb
      hscale hρmesh hwindow s d v σ P m T hs hs1 hv hv2 hσ hσ1 hsource hlower hprefix
    have hθ1 : w ^ (r - α') ≤ 1 := Real.rpow_le_one hw.le hw1.le (by linarith)
    have hi := hsource.window_information_of_bound (J := levels w) hab hb
      (Real.rpow_pos_of_pos hw (r - α')) hθ1 (Real.rpow_pos_of_pos hw μ)
      hX hW hδη hδX
    let L := Real.log (1 / w)
    have hL : 0 ≤ L := Real.log_nonneg (by rw [one_le_div hw]; exact hw1.le)
    have he : Real.log (1 / w ^ (r - α')) = (r - α') * L := by
      simp only [one_div, Real.log_inv, Real.log_rpow hw, L]
      ring
    have ht0 : 0 ≤ Real.log (1 / w ^ (r - α')) := Real.log_nonneg
      (by rw [one_le_div (Real.rpow_pos_of_pos hw _)]; exact hθ1)
    have ht2 : Real.log (1 / w ^ (r - α')) ≤ 2 * L := by
      rw [he]
      nlinarith only [hr2, hα', hL]
    have herr := mul_le_mul hbad ht2 ht0 (show 0 ≤ ε / 8 by positivity)
    change _ ≤ information (incLaw P T m) (gLab N a b P T) (cLab N b P T) (cLab N a P T)
    change (r - ε) * L - 1 ≤ _
    change Real.log (1 / w ^ (r - α')) *
      (1 - ((levels w : ℝ) * w ^ μ + 36 / w ^ 2 * (1 / 2 : ℝ) ^ levels w)) - 1 ≤ _ at hi
    have hαL := mul_le_mul_of_nonneg_right hα'ε hL
    have hεL : 0 ≤ ε * L := mul_nonneg hε.le hL
    nlinarith only [hi, herr, he, hαL, hεL]
  · refine ⟨1, zero_lt_one, fun N _ => ⟨1, zero_lt_one, ?_⟩⟩
    intro ρ hρ _ hρ1 n a b _ _ _ _ hwindow s d P m T _ _ hsource _ _ hΩ
    letI := hΩ
    have hm := hsource.cfg.2.2.2.2.1
    have hcard : ∀ x ∈ P, (T x).card = m := fun x hx => (hsource.cfg.2.2.2.2.2 x hx).1
    have := incLaw_prob hsource.cfg.1 hm hcard
    have hi := information_nonneg (incLaw P T m)
      (X := gLab N a b P T) (Y := cLab N b P T) (Z := cLab N a P T)
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    have hw : wmesh N a b < 1 := hwindow.trans_lt (Real.rpow_lt_one hρ.le hρ1 hℓ)
    have hL : 0 ≤ Real.log (1 / wmesh N a b) :=
      Real.log_nonneg (by rw [one_le_div (wmesh_pos N a b)]; exact hw.le)
    nlinarith only [hi, hL, lt_of_not_ge hactive]

end Submission.Obl.br3_ren_wang.Narrow
