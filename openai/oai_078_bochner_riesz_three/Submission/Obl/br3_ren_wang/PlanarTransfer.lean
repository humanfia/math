/-
Adapted from this LOT tree, o208, x0807, commit 813cab2ee76e282c00f089b4f5624adc0810d75e.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer_lower_boundary/PlanarTransfer.lean.
Its existing source provenance and accepted-helper imports are retained.
-/
/-
Adapted from this LOT tree, o191, session x0712, commit 93ddfb2783cb08687c59292ca9b9358fa24e5597.
Source: Submission/Obl/br3_rw_lower_edge_fine_collision/PlanarTransfer.lean.
This strengthens the accepted interior assembly by removing an unused cap;
all earlier source attributions are retained. Only the owned namespace changes.
-/
/-
Strengthens the strict point transfer by dropping the classical window cap.
Assembly adapted from this LOT tree, o164/x0608 commit 592fa29,
MI/Interior.lean (now accepted in o207); the classical cap was unpacked but
never used. All geometric, profile and information lemmas are IMPORTED from
accepted o207. No part of its helper closure is copied here.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.InteriorAux
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.TerminalReserve

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.PlanarTransfer

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (ExactProfile mesh mesh_pos mesh_mono log_mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

/-- Source regularity and the planar window cap; no classical cap. -/
def PlanarInput (ρ τ η s d θ : ℝ) (n : ℕ)
    (q : ℕ → Plane → Fin 2 → ℤ) (N : ℕ)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) : Prop :=
  CFrozen ρ η s d P m T ∧
    (P.card : ℝ) ≤ ρ ^ (-d - η) ∧
    (m : ℝ) ≤ ρ ^ (-s - η) ∧
    (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q k z = q k x)).card =
        (P.filter (fun z => q k z = q k y)).card) ∧
    (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => q k z = q k l)).card =
        ((T y).filter (fun z => q k z = q k l')).card) ∧
    (∃ k : ℕ, k ≤ n ∧
      ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ d < ((P.image (q k)).card : ℝ)) ∧
    (∀ a b : ℕ, a < b → b ≤ n → ∀ x ∈ P,
      ((P.image (q b)).card : ℝ) * (((T x).image (q (b - a))).card : ℝ) ≤
        ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 *
          ((P.image (q a)).card : ℝ) * (((T x).image (q 0)).card : ℝ))

def PlanarGain (s d θ γ : ℝ) : Prop :=
  ∃ τ e η : ℝ, 0 < τ ∧ τ ≤ min θ γ / 100 ∧ 0 < e ∧ 0 < η ∧
    ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
        ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
      ∀ q : ℕ → Plane → Fin 2 → ℤ,
        (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        PlanarInput ρ τ η s d θ n q N P m T →
          c * ρ ^ (-((d + s) / 2 - γ + e)) * m ≤ ((P.biUnion T).card : ℝ)

set_option maxHeartbeats 4000000 in
theorem gain_of_planar_caps (hepsilon : EpsilonFamily) (hendpoint : EndpointFamily)
    {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hR : RateWindow κ γ)
    (hB : ControlledGainWindow κ γ)
    {s d θ : ℝ} (hs : κ ≤ s) (hs1 : s ≤ 1 - κ) (hsd : s + κ < d) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2) (hθ : 0 < θ) :
    PlanarGain s d θ γ := by
  classical
  have hs0 : 0 < s := hκ.trans_le hs
  have hs1' : s ≤ 1 := by linarith
  have hsκ2 : s + κ ≤ 2 - s := by linarith
  have hd2 : d ≤ 2 := by linarith
  have hd0 : 0 ≤ d := by linarith
  -- the uniform controlled B estimate on all marked dimensions
  obtain ⟨e₁, he₁, hε₁⟩ := hepsilon κ hκ
  obtain ⟨ν₀, eB, ψ, ηC, DC, cC, hν₀, heB, hψ, hηC, hDC, hcC, hBunif⟩ :=
    uniform_controlledB_fixed_slope hκ hγ hs hs1 (by linarith) hsκ2
      ⟨e₁, he₁, fun s' d' h1 h2 h3 h4 => incidenceBound_of_rfrozen (hε₁ s' d' h1 h2 h3 h4)⟩
      (fun s' h1 h2 => incidenceBound_of_rfrozen (hendpoint s' h1 h2)) hB
  obtain ⟨ν, hν, hνν₀, hνκ⟩ : ∃ ν : ℝ, 0 < ν ∧ ν ≤ ν₀ ∧ ν ≤ κ / 4 :=
    ⟨min ν₀ (κ / 4), lt_min hν₀ (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨g₀, hg₀, hg₀e, hg₀4, hg₀κ⟩ : ∃ g₀ : ℝ, 0 < g₀ ∧ g₀ ≤ eB ∧ g₀ ≤ 1 / 4 ∧ g₀ ≤ κ :=
    ⟨min eB (min (1 / 4) κ), lt_min heB (lt_min (by norm_num) hκ), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the marked window geometry and the decomposition
  obtain ⟨εg, hεg, hgeoB⟩ := exists_uniform_thick_chord_window_data_fixed_error
    (show 0 < ηC / 8 by positivity) hψ
  obtain ⟨δ, hδ, hδ1, hdecomp⟩ := exists_actual_window_decomposition_fixed_length
    (c := s + κ) (d := d) (by linarith) hsd hd2 hεg
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = g₀ * δ := ⟨_, rfl⟩
  have hg : 0 < g := hgdef ▸ mul_pos hg₀ hδ
  have hgg₀ : g ≤ g₀ := by rw [hgdef]; nlinarith
  have hgκ : g ≤ κ := hgg₀.trans hg₀κ
  have hg4 : g ≤ 1 / 4 := hgg₀.trans hg₀4
  have hgδ : g ≤ δ / 4 := by rw [hgdef]; nlinarith
  obtain ⟨ηdec, hηdec, K, hK, hdec⟩ :=
    hdecomp (g / 8) (g / 16) (by positivity) (by positivity) (by linarith)
  -- the R constants on the finite grid of clamped slopes
  obtain ⟨ηR, DR, cR, hηR, hDR, hDR1, hcR, hRc⟩ := exists_common_R_constants
    (α := g / 32) (by positivity) K s (fun j => min (s + κ + g / 8 * j) (2 - s))
    (fun j => (min (s + κ + g / 8 * j) (2 - s) + s) / 2 - γ)
    (fun j _ => hR s _ hs hs1
      (le_min (le_add_of_nonneg_right (by positivity)) hsκ2) (min_le_right _ _))
  -- the window losses
  obtain ⟨μ, hμ, hμg, hμR, hμC⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ g / 64 ∧ μ ≤ ηR / 8 ∧ μ ≤ ηC / 8 :=
    ⟨min (g / 64) (min (ηR / 8) (ηC / 8)),
      lt_min (by positivity) (lt_min (by positivity) (by positivity)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨α', hα'def⟩ : ∃ α' : ℝ, α' = g / 32 + 2 * μ := ⟨_, rfl⟩
  have hα'0 : 0 ≤ α' := by rw [hα'def]; positivity
  have hα'g : α' ≤ g / 16 := by rw [hα'def]; linarith
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = g / 48 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβdef]; positivity
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = g / (48 * (2 * K + 1)) := ⟨_, rfl⟩
  have hK1 : (0 : ℝ) < 2 * K + 1 := by positivity
  have hℓ : 0 < ℓ := by rw [hℓdef]; positivity
  have hℓJ : 3 * ((K + K + 1 : ℕ) : ℝ) * ℓ = g / 16 := by
    rw [hℓdef]; push_cast; field_simp; ring
  have hℓδ : ℓ < δ := by
    have : ℓ ≤ g / 48 := by
      rw [hℓdef]; apply div_le_div_of_nonneg_left hg.le (by norm_num); nlinarith
    linarith
  -- the window geometries at relative length ℓ / 2 and the marked cap budget
  obtain ⟨ηRg, hηRg, hgeoR⟩ := exists_uniform_superlinear_window_wcfg
    (ℓ := ℓ / 2) (ζ := ηR / 8) (by positivity) (by positivity)
  obtain ⟨ηBg, hηBg, hgeoB'⟩ := hgeoB (ℓ / 2) (by positivity)
  obtain ⟨tcap, Dcap, htcap, hDcap, hcapb⟩ :=
    exists_paired_cap_chord_budget (ℓ := δ / 2) (ε := ν) (by positivity) hν
  -- asymptotic window conditions
  obtain ⟨σR, hσR, hσR8, hparR⟩ := window_params_small_uniform
    (α := g / 32) (α' := α') (μ := μ) (η' := ηR / 2) (C := cR / 17 ^ 2) (ν := ηR / 8)
    (β := β) (by positivity) hμ (by rw [hα'def]) (by positivity) (by linarith) hβ0
  obtain ⟨σB, hσB, hσB8, hparB⟩ := window_params_small_uniform
    (α := 0) (α' := α') (μ := μ) (η' := ηC / 2) (C := cC / 17 ^ 2) (ν := ηC / 8)
    (β := β) le_rfl hμ (by rw [hα'def]; linarith) (by positivity) (by linarith) hβ0
  obtain ⟨σLR, hσLR, hthinR⟩ := exists_thin_loss hηR
  obtain ⟨σLB, hσLB, hthinB⟩ := exists_thin_loss hηC
  obtain ⟨σs, hσs, hσsR, hσsB, hσsLR, hσsLB, hσsDR, hσsDC, hσs16⟩ : ∃ σs : ℝ, 0 < σs ∧
      σs ≤ σR ∧ σs ≤ σB ∧ σs < σLR ∧ σs < σLB ∧ σs ≤ DR / 16 ∧ σs ≤ DC / 16 ∧
      σs ≤ 1 / 16 :=
    ⟨min (min σR σB) (min (min (σLR / 2) (σLB / 2)) (min (DR / 16) (min (DC / 16) (1 / 16)))),
      lt_min (lt_min hσR hσB) (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        (by linarith),
      lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        (by linarith),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩
  -- the final tolerances
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  obtain ⟨τ, hτ, hτθ, hτK, hτcap⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ min θ γ / 100 ∧
      τ ≤ g / (32 * (K + 1)) ∧ τ ≤ tcap :=
    ⟨min (min θ γ / 100) (min (g / (32 * (K + 1))) tcap),
      lt_min (by have := lt_min hθ hγ; positivity) (lt_min (by positivity) htcap),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨η, hη, hηdec', hηRg', hηBg', hηK, hηcap⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ηdec ∧ η ≤ ηRg ∧
      η ≤ ηBg ∧ η ≤ g / (32 * (K + 1)) ∧ η ≤ tcap :=
    ⟨min (min ηdec (min ηRg ηBg)) (min (g / (32 * (K + 1))) tcap),
      lt_min (lt_min hηdec (lt_min hηRg hηBg)) (lt_min (by positivity) htcap),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hτη2 : (τ + η) * (K + 1) ≤ g / 16 := by
    have h1 : τ * (K + 1) ≤ g / 32 :=
      calc τ * (K + 1) ≤ g / (32 * (K + 1)) * (K + 1) :=
            mul_le_mul_of_nonneg_right hτK hK0.le
        _ = g / 32 := by field_simp
    have h2 : η * (K + 1) ≤ g / 32 :=
      calc η * (K + 1) ≤ g / (32 * (K + 1)) * (K + 1) :=
            mul_le_mul_of_nonneg_right hηK hK0.le
        _ = g / 32 := by field_simp
    have h3 : (τ + η) * (K + 1) = τ * (K + 1) + η * (K + 1) := by ring
    linarith only [h1, h2, h3]
  refine ⟨τ, g₀ * δ / 2 / 2, η, hτ, hτθ, by positivity, hη, ?_⟩
  intro N hN
  obtain ⟨h₀, hh₀⟩ := hdec N hN
  obtain ⟨DRg, hDRg, hRg⟩ := hgeoR N hN
  obtain ⟨DBg, hDBg, hBg⟩ := hgeoB' N hN
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  refine ⟨min (min DRg DBg) (min Dcap (min (σs ^ (2 / ℓ)) (mesh N (h₀ + 7)))),
    Real.exp (-(((N : ℝ) * Real.log 2) *
        ((3 * η + (d * Real.log 2 + Real.log 9) / ((N : ℝ) * Real.log 2)) / 2 +
          ((K + K : ℕ) : ℝ) * (3 * (τ + η) +
            (Real.log 9 + s * Real.log 2) / ((N : ℝ) * Real.log 2)) / 2) +
          ((K + K + 1 : ℕ) : ℝ)) -
      3 * ((d + s) / 2 - γ + g₀ * δ / 2 / 2) * ((N : ℝ) * Real.log 2)),
    lt_min (lt_min hDRg hDBg) (lt_min hDcap (lt_min (by positivity) (mesh_pos _ _))),
    Real.exp_pos _, ?_⟩
  intro ρ hρ hρD hρ1 n hn1 hn2 q hq P m T hin
  obtain ⟨hcfr, hPcard, hmcard, hregP, hregT, hexc, hcap1⟩ := hin
  have hqe := blockGrid_eq_of_frozen_formula N q hq
  subst hqe
  have hρDRg : ρ < DRg := hρD.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρDBg : ρ < DBg := hρD.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρDcap : ρ < Dcap := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρσs : ρ < σs ^ (2 / ℓ) :=
    hρD.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρh₀ : ρ < mesh N (h₀ + 7) :=
    hρD.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the horizon three blocks before the original depth
  have hscale4 : mesh N n ≤ ρ / 4 := hn1
  have hscale : mesh N n ≤ ρ := hscale4.trans (by linarith only [hρ])
  have hn7 : h₀ + 7 < n := by
    by_contra hcon
    have := mesh_mono N (not_lt.mp hcon)
    linarith only [this, hρh₀, hscale4, hρ]
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = n - 3 := ⟨_, rfl⟩
  have hH3 : 3 ≤ H := by omega
  have hh₀H : h₀ ≤ H := by omega
  have hH0 : 0 < H := by omega
  have hHn : H ≤ n := by omega
  have hnH : n ≤ H + 3 := by omega
  have hρH : ρ ≤ mesh N H := by
    rw [hHdef]; exact (original_scale_lt_reserved_mesh N n hN (by omega) hn2).le
  have hp : ExactProfile n (2 ^ (2 * N)) 9 P (blockGrid N) :=
    (exact_profile_of_frozen_regularity hρ hn1 hcfr (blockGrid N)
      (fun _ _ _ => rfl) hregP).some
  have hncdec : Nonconcentrated ρ d (ρ ^ (-ηdec)) P :=
    (nonconcentrated_iff _ _ _ _).mpr (cfrozen_mono_eta hρ hρ1.le hηdec' hcfr).2.2.2.1
  have hncη : Nonconcentrated ρ d (ρ ^ (-η)) P :=
    (nonconcentrated_iff _ _ _ _).mpr hcfr.2.2.2.1
  -- the decomposition of the actual profile
  obtain ⟨o, a, b, hoa, hab, hbH, hoω, hlenδ, hcv, hv2, hctrl, ⟨hl⟩, ⟨hr⟩⟩ :=
    hh₀ n H hh₀H hH0 hHn hnH P hp ρ hρ hρ1.le hcfr.1 hscale4 hρH hncdec
  have hbn : b ≤ n := hbH.trans hHn
  have hlenH : b - a ≤ H := by omega
  have hlenR : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hcastba : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := Nat.cast_sub hab.le
  -- the marked slope stays in the domain of the uniform B estimate
  have hmeshB : mesh N (b - a) ≤ ρ ^ (δ / 2) :=
    mesh_le_rpow_of_reserved_length hρ hδ.le hH3 hnH hscale (by rw [hcastba]; exact hlenδ)
  have hEν := hcapb N hN ρ τ η s hρ hρDcap hρ1 hτcap hηcap hs1' a b hab hmeshB
  have hchordcap := chord_cap_upper hN hρ hρ1.le hη.le hs0.le hcfr hHn hρH hregT hcap1
    hab hbn hlenH
  have hvBup : chordSlope (gridLogProfile N P) a b ≤ 2 - s + ν := by
    have h1 := hchordcap.trans hEν
    have h2 := le_of_mul_le_mul_right h1 hlenR
    linarith only [h2]
  -- the joined windows
  set vB := chordSlope (gridLogProfile N P) a b with hvBdef
  have hvB0 : 0 ≤ vB := by linarith only [hcv, hs0, hκ]
  have hvBlo : s + κ - ν₀ ≤ vB := by linarith only [hcv, hν₀]
  have hvBhi : vB ≤ 2 - s + ν₀ := by linarith only [hvBup, hνν₀]
  set lev := joinedLevels hl.cut hr.cut K with hlevdef
  have hmarkA : lev K = a := (joinedLevels_marker hl hr).1
  have hmarkB : lev (K + 1) = b := (joinedLevels_marker hl hr).2
  have hlast : lev (K + K + 1) = H := (joinedLevels_first_last hl hr).2
  have hmonoJ : ∀ i < K + K + 1, lev i ≤ lev (i + 1) := joinedLevels_mono hl hr hab.le
  have hlevH : ∀ i, i ≤ K + K + 1 → lev i ≤ H :=
    fun i hi => (joinedLevels_bounds hl hr hab.le hi).2
  have hwin : ∀ i < K + K + 1, ℓ * H < (lev (i + 1) : ℝ) - lev i →
      0 < wmesh N (lev i) (lev (i + 1)) ∧ wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ (ℓ / 2) ∧
        wmesh N (lev i) (lev (i + 1)) ≤ σs := by
    intro i hi hact
    have hcast : ((lev (i + 1) - lev i : ℕ) : ℝ) = (lev (i + 1) : ℝ) - lev i :=
      Nat.cast_sub (hmonoJ i hi)
    have h1 : wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ (ℓ / 2) :=
      wmesh_le_rpow_of_reserved_length hρ hℓ.le hH3 hnH hscale (by rw [hcast]; exact hact.le)
    have h2 : ρ ^ (ℓ / 2) ≤ σs :=
      calc ρ ^ (ℓ / 2) ≤ (σs ^ (2 / ℓ)) ^ (ℓ / 2) :=
            Real.rpow_le_rpow hρ.le hρσs.le (by positivity)
        _ = σs := by
            rw [← Real.rpow_mul hσs.le, show 2 / ℓ * (ℓ / 2) = 1 by field_simp, Real.rpow_one]
    exact ⟨wmesh_pos _ _ _, h1, h1.trans h2⟩
  have hdimK : ∀ i, i = K → joinedDimension K (s + κ) (g / 8) vB s i = vB := by
    intro i hiK; rw [hiK]; simp [joinedDimension]
  have hrateK : ∀ i, i = K →
      joinedRate K (s + κ) (g / 8) vB s γ g₀ i = (vB + s) / 2 - γ + g₀ := by
    intro i hiK; rw [hiK]; simp [joinedRate, joinedDimension]
  have hdimR : ∀ i, i ≠ K → joinedDimension K (s + κ) (g / 8) vB s i ≤ 2 - s := by
    intro i hiK; simp only [joinedDimension, if_neg hiK]; exact min_le_right _ _
  have hrateR : ∀ i, i ≠ K → joinedRate K (s + κ) (g / 8) vB s γ g₀ i =
      (joinedDimension K (s + κ) (g / 8) vB s i + s) / 2 - γ := by
    intro i hiK; simp only [joinedRate, if_neg hiK, add_zero]
  have hdimB : ∀ i, s + κ ≤ joinedDimension K (s + κ) (g / 8) vB s i ∧
      joinedDimension K (s + κ) (g / 8) vB s i ≤ 2 :=
    fun i => joinedDimension_bounds (by positivity) hcv hv2 hsκ2 hs0.le
  have hrate2 : ∀ i, joinedRate K (s + κ) (g / 8) vB s γ g₀ i ≤ 2 := by
    intro i
    by_cases hiK : i = K
    · rw [hrateK i hiK]; linarith only [hvBup, hνκ, hg₀4, hγ, hs, hs1]
    · rw [hrateR i hiK]; linarith only [hdimR i hiK, hγ]
  have hbα : ∀ i < K + K + 1, ℓ * H < (lev (i + 1) : ℝ) - lev i →
      α' ≤ joinedRate K (s + κ) (g / 8) vB s γ g₀ i := by
    intro i _ _
    have hb := (hdimB i).1
    have hif : (0 : ℝ) ≤ if i = K then g₀ else 0 := by
      split_ifs
      · exact hg₀.le
      · exact le_rfl
    show α' ≤ (joinedDimension K (s + κ) (g / 8) vB s i + s) / 2 - γ +
      if i = K then g₀ else 0
    linarith only [hb, hif, hα'g, hgκ, hγs, hs0, hκ]
  have hcfgRg : Cfg ρ ηRg s d P m T := cfg_of_cfrozen (cfrozen_mono_eta hρ hρ1.le hηRg' hcfr)
  have hcfgBg : Cfg ρ ηBg s d P m T := cfg_of_cfrozen (cfrozen_mono_eta hρ hρ1.le hηBg' hcfr)
  have hρb : ρ ≤ mesh N b := hρH.trans (mesh_mono N hbH)
  have hBwin : ∀ x₀ ∈ P, wmesh N a b ≤ ρ ^ (ℓ / 2) →
      WCfg (wmesh N a b) ((wmesh N a b) ^ (-(ηC / 8))) 8 s vB (wY N a b P x₀)
        (wSp N a b P T x₀) (wν N a b P T m x₀) ∧
      ∀ Q : Finset Plane, Q ⊆ wY N a b P x₀ → BinaryPrefixes (8 * wmesh N a b) ψ vB Q :=
    fun x₀ hx₀ hσρ => hBg ρ hρ hρDBg hρ1 n 9 a b hab hbn hρb hσρ s d P m T hs0.le hs1'
      hcfgBg hp hctrl hvB0 hv2 x₀ hx₀
  have hExtra_mono : ∀ i < K + K + 1, ℓ * H < (lev (i + 1) : ℝ) - lev i →
      ∀ A' B' : Finset Plane, A' ⊆ B' →
        (if i = K then BinaryPrefixes (8 * wmesh N (lev i) (lev (i + 1))) ψ vB B' else True) →
        (if i = K then BinaryPrefixes (8 * wmesh N (lev i) (lev (i + 1))) ψ vB A' else True) := by
    intro i _ _ A' B' hAB h
    by_cases hiK : i = K
    · rw [if_pos hiK] at h ⊢; exact binaryPrefixes_mono hAB h
    · rw [if_neg hiK]; trivial
  have hX : ∀ i < K + K + 1, ℓ * H < (lev (i + 1) : ℝ) - lev i →
      ∀ (P' : Finset Plane) (m' : ℕ) (T' : Plane → Finset Plane),
        Adm (wmesh N (lev i) (lev (i + 1))) (if i = K then ηC / 2 else ηR / 2) 8 s
          (joinedDimension K (s + κ) (g / 8) vB s i) P' m' T' →
        (if i = K then BinaryPrefixes (8 * wmesh N (lev i) (lev (i + 1))) ψ vB P' else True) →
        (if i = K then cC / 17 ^ 2 else cR / 17 ^ 2) *
          (8 * wmesh N (lev i) (lev (i + 1))) ^
            (-joinedRate K (s + κ) (g / 8) vB s γ g₀ i + if i = K then 0 else g / 32) * m' ≤
          ((P'.biUnion T').card : ℝ) := by
    intro i hi hact P' m' T' hadm hex
    obtain ⟨hσ0, -, hσs'⟩ := hwin i hi hact
    have h8σ1 : 8 * wmesh N (lev i) (lev (i + 1)) < 1 := by linarith only [hσs', hσs16]
    by_cases hiK : i = K
    · simp only [if_pos hiK] at hadm hex ⊢
      rw [hdimK i hiK] at hadm
      rw [hrateK i hiK]
      have hbound := window_bound_of_controlledB (s := s) (d := vB)
        (b := (vB + s) / 2 - γ + eB) (ψ := ψ) (η := ηC) (D := DC) (c := cC)
        (σ := wmesh N (lev i) (lev (i + 1))) (η' := ηC / 2) (ζ := 0)
        (fun ρ' hρ' hρ'D hρ'1 P'' m'' T'' hc hpre => by
          have := hBunif vB hvBlo hvBhi ρ' hρ' hρ'D hρ'1 P'' m'' T'' hc hpre
          simpa only [add_zero] using this)
        hcC.le hσ0 (by linarith only [hσs', hσsDC, hDC]) h8σ1
        (hthinB _ hσ0 (by linarith only [hσs', hσsLB])) P' m' T' hadm hex
      have hexp : (8 * wmesh N (lev i) (lev (i + 1))) ^ (-((vB + s) / 2 - γ + g₀) + 0) ≤
          (8 * wmesh N (lev i) (lev (i + 1))) ^ (-((vB + s) / 2 - γ + eB) + 0) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) h8σ1.le (by linarith only [hg₀e])
      calc cC / 17 ^ 2 * (8 * wmesh N (lev i) (lev (i + 1))) ^ (-((vB + s) / 2 - γ + g₀) + 0) *
            (m' : ℝ) ≤ cC / 17 ^ 2 * (8 * wmesh N (lev i) (lev (i + 1))) ^
              (-((vB + s) / 2 - γ + eB) + 0) * m' := by gcongr
        _ = cC * (8 * wmesh N (lev i) (lev (i + 1))) ^ (-((vB + s) / 2 - γ + eB) + 0) /
              17 ^ 2 * m' := by ring
        _ ≤ _ := hbound
    · simp only [if_neg hiK] at hadm hex ⊢
      obtain ⟨j, hj, hdimj⟩ := joinedDimension_finite (K₁ := K) (K₂ := K) (c := s + κ)
        (ε := g / 8) (v := vB) (s := s) hi hiK
      have hjK : j < K := by simpa using hj
      rw [hdimj] at hadm
      rw [hrateR i hiK, hdimj]
      have hbound := window_bound_of_RFrozen (s := s) (d := min (s + κ + g / 8 * j) (2 - s))
        (b := (min (s + κ + g / 8 * j) (2 - s) + s) / 2 - γ) (α := g / 32) (η := ηR) (D := DR)
        (c := cR) (σ := wmesh N (lev i) (lev (i + 1))) (η' := ηR / 2)
        (hRc j hjK) hcR.le hσ0 (by linarith only [hσs', hσsDR, hDR])
        (hthinR _ hσ0 (by linarith only [hσs', hσsLR]))
        (fun _ => True) (fun _ _ _ _ => trivial) P' m' T' hadm trivial
      calc cR / 17 ^ 2 * (8 * wmesh N (lev i) (lev (i + 1))) ^
            (-((min (s + κ + g / 8 * j) (2 - s) + s) / 2 - γ) + g / 32) * (m' : ℝ) =
          cR * (8 * wmesh N (lev i) (lev (i + 1))) ^
            (-((min (s + κ + g / 8 * j) (2 - s) + s) / 2 - γ) + g / 32) / 17 ^ 2 * m' := by
            ring
        _ ≤ _ := hbound
  have hW : ∀ i < K + K + 1, ℓ * H < (lev (i + 1) : ℝ) - lev i → ∀ x₀ ∈ P,
      WCfg (wmesh N (lev i) (lev (i + 1)))
        (if i = K then wmesh N (lev i) (lev (i + 1)) ^ (-(ηC / 8))
          else wmesh N (lev i) (lev (i + 1)) ^ (-(ηR / 8))) 8 s
        (joinedDimension K (s + κ) (g / 8) vB s i) (wY N (lev i) (lev (i + 1)) P x₀)
        (wSp N (lev i) (lev (i + 1)) P T x₀) (wν N (lev i) (lev (i + 1)) P T m x₀) := by
    intro i hi hact x₀ hx₀
    obtain ⟨-, hσρ, -⟩ := hwin i hi hact
    by_cases hiK : i = K
    · simp only [if_pos hiK]
      rw [hdimK i hiK]
      have hA' : lev i = a := hiK ▸ hmarkA
      have hB' : lev (i + 1) = b := hiK ▸ hmarkB
      rw [hA', hB'] at hσρ ⊢
      exact (hBwin x₀ hx₀ hσρ).1
    · simp only [if_neg hiK]
      have hlevn : lev (i + 1) ≤ n := (hlevH (i + 1) (by omega)).trans hHn
      have hρlev : ρ ≤ mesh N (lev (i + 1)) := hρH.trans (mesh_mono N (hlevH (i + 1) (by omega)))
      exact hRg ρ hρ hρDRg hρ1 n 9 (lev i) (lev (i + 1)) (hmonoJ i hi) hlevn hρlev hσρ s d
        (joinedDimension K (s + κ) (g / 8) vB s i) P m T hs0.le hs1'
        (by linarith only [(hdimB i).1, hs0, hκ]) (hdimB i).2 hcfgRg hp
        (fun k hk1 hk2 => joined_clipped_lower_profile hl hr hi hiK hk1 hk2) x₀ hx₀
  have hWex : ∀ i < K + K + 1, ℓ * H < (lev (i + 1) : ℝ) - lev i → ∀ x₀ ∈ P,
      (if i = K then BinaryPrefixes (8 * wmesh N (lev i) (lev (i + 1))) ψ vB
        (wY N (lev i) (lev (i + 1)) P x₀) else True) := by
    intro i hi hact x₀ hx₀
    obtain ⟨-, hσρ, -⟩ := hwin i hi hact
    by_cases hiK : i = K
    · rw [if_pos hiK]
      have hA' : lev i = a := hiK ▸ hmarkA
      have hB' : lev (i + 1) = b := hiK ▸ hmarkB
      rw [hA', hB'] at hσρ ⊢
      exact (hBwin x₀ hx₀ hσρ).2 _ (Finset.Subset.refl _)
    · rw [if_neg hiK]; trivial
  have hcard : ∀ i < K + K + 1, ℓ * H < (lev (i + 1) : ℝ) - lev i →
      4 < wmesh N (lev i) (lev (i + 1)) ^ μ *
        ((if i = K then cC / 17 ^ 2 else cR / 17 ^ 2) * (8 * wmesh N (lev i) (lev (i + 1))) ^
          (-joinedRate K (s + κ) (g / 8) vB s γ g₀ i + if i = K then 0 else g / 32)) *
        wmesh N (lev i) (lev (i + 1)) ^ (joinedRate K (s + κ) (g / 8) vB s γ g₀ i - α') := by
    intro i hi hact
    obtain ⟨hσ0, -, hσs'⟩ := hwin i hi hact
    by_cases hiK : i = K
    · simp only [if_pos hiK]
      exact (hparB _ hσ0 (hσs'.trans hσsB)).1 _ (hrate2 i)
    · simp only [if_neg hiK]
      exact (hparR _ hσ0 (hσs'.trans hσsR)).1 _ (hrate2 i)
  have hball : ∀ i < K + K + 1, ℓ * H < (lev (i + 1) : ℝ) - lev i →
      4 / wmesh N (lev i) (lev (i + 1)) ^ μ *
        (if i = K then wmesh N (lev i) (lev (i + 1)) ^ (-(ηC / 8))
          else wmesh N (lev i) (lev (i + 1)) ^ (-(ηR / 8))) ≤
        wmesh N (lev i) (lev (i + 1)) ^ (-(if i = K then ηC / 2 else ηR / 2)) := by
    intro i hi hact
    obtain ⟨hσ0, -, hσs'⟩ := hwin i hi hact
    by_cases hiK : i = K
    · simp only [if_pos hiK]
      exact (hparB _ hσ0 (hσs'.trans hσsB)).2.1
    · simp only [if_neg hiK]
      exact (hparR _ hσ0 (hσs'.trans hσsR)).2.1
  have key := log_union_ge_active (N := N) (P := P) (T := T) (m := m) hcfr.1
    hcfr.2.2.2.2.1 (fun x hx => (hcfr.2.2.2.2.2 x hx).1) (K + K + 1) lev hmonoJ
    (fun i hi => regAt_of_frozen_regularity (blockGrid N) (fun _ _ _ => rfl) hregP
      ((hlevH (i + 1) (by omega)).trans hHn))
    (fun i => ℓ * H < (lev (i + 1) : ℝ) - lev i)
    (fun i => if i = K then wmesh N (lev i) (lev (i + 1)) ^ (-(ηC / 8))
      else wmesh N (lev i) (lev (i + 1)) ^ (-(ηR / 8)))
    (fun _ => 8) (fun _ => s) (fun i => joinedDimension K (s + κ) (g / 8) vB s i)
    (fun i => joinedRate K (s + κ) (g / 8) vB s γ g₀ i)
    (fun i => if i = K then 0 else g / 32) (fun _ => α') (fun _ => μ)
    (fun i => if i = K then ηC / 2 else ηR / 2)
    (fun i => if i = K then cC / 17 ^ 2 else cR / 17 ^ 2)
    (fun i Q => if i = K then BinaryPrefixes (8 * wmesh N (lev i) (lev (i + 1))) ψ vB Q
      else True)
    hExtra_mono hX hW hWex hbα (fun _ _ _ => hμ) hcard hball
  -- the scalar budget
  have hprofile := gridLogProfile_coarse_prefix_lower hN hp hcfr.1 hρ hρ1.le hη.le hd0 hscale4
    hncη (k := H) hHn (by linarith only [hρH, mesh_pos N H])
  have horigin : gridLogProfile N P o - gridLogProfile N P 0 ≤ 2 * o := by
    have h := gridLogProfile_lipschitz hN hp hcfr.1 0 o (Nat.zero_le _)
      ((hoa.trans hab.le).trans hbn)
    have h' := (le_abs_self _).trans h
    simpa using h'
  have hlogρ : 0 ≤ Real.log (1 / ρ) := by
    rw [one_div, Real.log_inv]; exact neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1.le)
  have hE0 : 0 ≤ ((τ + η) * Real.log (1 / ρ) + Real.log 9 + s * Real.log 2) /
      ((N : ℝ) * Real.log 2) := by
    apply div_nonneg _ hA.le
    have h9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ s * Real.log 2 := mul_nonneg hs0.le (Real.log_nonneg (by norm_num))
    have h3 : 0 ≤ (τ + η) * Real.log (1 / ρ) := mul_nonneg (by linarith only [hτ, hη]) hlogρ
    linarith only [h9, h2, h3]
  have hcapL := superlinear_cap_pieces hN hρ hρ1.le hτ.le hη.le hs0.le hcfr hHn hρH hregT
    hcap1 hl (hab.le.trans hbH)
  have hcapR := superlinear_cap_pieces hN hρ hρ1.le hτ.le hη.le hs0.le hcfr hHn hρH hregT
    hcap1 hr le_rfl
  have hnR : (n : ℝ) ≤ H + 3 := by exact_mod_cast hnH
  have hE₀ : η * n + (d * Real.log 2 + Real.log 9) / ((N : ℝ) * Real.log 2) ≤
      η * (H + 3) + (d * Real.log 2 + Real.log 9) / ((N : ℝ) * Real.log 2) := by
    have := mul_le_mul_of_nonneg_left hnR hη.le
    linarith only [this]
  have hEcap := cap_error_le (τ := τ) (η := η) (s := s) hN hρ (by linarith only [hτ, hη])
    hscale hnH
  have hbudget : η / 2 + 2 * (g / 16) + g / 8 / 2 + ((K + K : ℕ) : ℝ) / 2 * (τ + η) +
      3 * ((K + K + 1 : ℕ) : ℝ) * ℓ ≤ g₀ * δ / 2 := by
    rw [hℓJ, ← hgdef]
    have hKK : ((K + K : ℕ) : ℝ) / 2 * (τ + η) ≤ g / 16 := by
      have h1 : ((K + K : ℕ) : ℝ) / 2 = K := by push_cast; ring
      rw [h1]
      have h2 : (K : ℝ) * (τ + η) ≤ (τ + η) * (K + 1) := by
        have h3 : (τ + η) * (K + 1) - K * (τ + η) = τ + η := by ring
        linarith only [h3, hτ, hη]
      linarith only [h2, hτη2]
    have hη2 : η ≤ g / 32 := by
      have h1 : g / (32 * (K + 1)) ≤ g / 32 :=
        div_le_div_of_nonneg_left hg.le (by norm_num)
          (by have := Nat.cast_nonneg (α := ℝ) K; linarith only [this])
      linarith only [h1, hηK]
    linarith only [hKK, hη2, hg]
  have hsum := joined_long_rate_sum_with_gain hl hr hab (by positivity : (0 : ℝ) ≤ g / 8)
    hs0.le hs1' hγ.le hg₀.le (by linarith only [hg₀4] : g₀ ≤ 1) hℓ.le hE0 hv2 hprofile horigin
    hoω hlenδ
    hcapL hcapR hE₀ hEcap hbudget
  have hL : (0 : ℝ) < ((P.biUnion T).card : ℝ) := by
    obtain ⟨x, hx⟩ := hcfr.1
    have hTx : (T x).Nonempty := by
      rw [← Finset.card_pos, (hcfr.2.2.2.2.2 x hx).1]; exact hcfr.2.2.2.2.1
    obtain ⟨l, hl'⟩ := hTx
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨l, Finset.mem_biUnion.mpr ⟨x, hx, hl'⟩⟩)
  have hloss : α' + 3 * β ≤ g₀ * δ / 2 / 2 := by
    rw [hβdef, ← hgdef]; linarith only [hα'g, hg]
  have hfinal := power_bound_of_active_product (N := N) (n := n) (J := K + K + 1) (H := H)
    (ρ := ρ) (M := (m : ℝ)) (L := ((P.biUnion T).card : ℝ)) (t := (d + s) / 2 - γ)
    (g := g₀ * δ / 2)
    hρ (Nat.cast_pos.mpr hcfr.2.2.2.2.1) hL (by linarith only [hgap, hs0]) (by positivity)
    hscale hnH lev
    hmonoJ hlast.le (fun i => ℓ * H < (lev (i + 1) : ℝ) - lev i)
    (fun i => joinedRate K (s + κ) (g / 8) vB s γ g₀ i) (fun _ => α')
    (fun i => badMass μ (wmesh N (lev i) (lev (i + 1))))
    (a := α') (B := 3) (β := β) hα'0 (by norm_num) hβ0.le
    (by rw [hβdef]; linarith only [hg4, hg])
    (fun _ _ _ => hα'0) (fun _ _ _ => le_rfl) hbα
    (fun i _ _ => joined_rate_le_three hv2 hs0.le hs1' hγ.le (by linarith only [hg₀4]))
    (fun i _ _ => by
      have hσ0 := wmesh_pos N (lev i) (lev (i + 1))
      have := Real.rpow_nonneg hσ0.le μ
      unfold badMass
      positivity)
    (fun i hi hact => by
      obtain ⟨hσ0, -, hσs'⟩ := hwin i hi hact
      exact (hparR _ hσ0 (hσs'.trans hσsR)).2.2)
    hloss hsum key
  exact hfinal


end Submission.Obl.br3_ren_wang.PlanarTransfer
