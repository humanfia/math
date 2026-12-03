/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/InteriorAux.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Active
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.RGrid
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ScalarGain
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ModelBridge
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ControlledFamily
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ControlledUniform
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.LowerPairedCap
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ActualDecomposition
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MainInterface

/-!
# Auxiliary estimates for the interior assembly

The thinning loss at small window meshes, the paired-cap error of every piece
of a superlinear partition, and the comparison of the cap error and of the
marked window mesh with the original scale.
-/

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (ExactProfile mesh mesh_pos mesh_mono log_mesh cell)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

/-- The thinning factor `17²` and half the tolerance are paid by a small mesh. -/
theorem exists_thin_loss {t : ℝ} (ht : 0 < t) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ →
      (17 : ℝ) ^ 2 * σ ^ (-(t / 2)) ≤ (8 * σ) ^ (-t) := by
  obtain ⟨D, hD, h⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (t := t / 2) (C := (17 : ℝ) ^ 2 * 8 ^ t) (by positivity) (by positivity)
  refine ⟨D, hD, fun σ hσ hσD => ?_⟩
  have hs := h σ hσ hσD
  rw [Real.mul_rpow (by norm_num) hσ.le]
  have e1 : σ ^ (-(t / 2)) = σ ^ (t / 2) * σ ^ (-t) := by
    rw [← Real.rpow_add hσ]; ring_nf
  have e2 : (8 : ℝ) ^ (-t) * (8 : ℝ) ^ t = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have h8 : 0 < (8 : ℝ) ^ (-t) := by positivity
  have hkey : (17 : ℝ) ^ 2 * σ ^ (t / 2) ≤ (8 : ℝ) ^ (-t) :=
    calc (17 : ℝ) ^ 2 * σ ^ (t / 2) =
          ((8 : ℝ) ^ (-t) * (8 : ℝ) ^ t) * ((17 : ℝ) ^ 2 * σ ^ (t / 2)) := by
          rw [e2, one_mul]
      _ = (8 : ℝ) ^ (-t) * ((17 : ℝ) ^ 2 * 8 ^ t * σ ^ (t / 2)) := by ring
      _ ≤ (8 : ℝ) ^ (-t) * 1 := mul_le_mul_of_nonneg_left hs h8.le
      _ = _ := mul_one _
  rw [e1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hkey (Real.rpow_pos_of_pos hσ _).le

/-- The paired-cap error is at most a fixed multiple of the horizon. -/
theorem cap_error_le {N n H : ℕ} (hN : 0 < N) {ρ τ η s : ℝ} (hρ : 0 < ρ)
    (hτη : 0 ≤ τ + η) (hscale : mesh N n ≤ ρ) (hnH : n ≤ H + 3) :
    ((τ + η) * Real.log (1 / ρ) + Real.log 9 + s * Real.log 2) / ((N : ℝ) * Real.log 2) ≤
      (τ + η) * (H + 3) + (Real.log 9 + s * Real.log 2) / ((N : ℝ) * Real.log 2) := by
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hlog := Real.log_le_log (mesh_pos N n) hscale
  rw [log_mesh] at hlog
  have hprec : Real.log (1 / ρ) ≤ ((N : ℝ) * Real.log 2) * n := by
    rw [one_div, Real.log_inv]; nlinarith only [hlog]
  have hn : (n : ℝ) ≤ H + 3 := by exact_mod_cast hnH
  have h1 : (τ + η) * Real.log (1 / ρ) ≤ ((N : ℝ) * Real.log 2) * ((τ + η) * (H + 3)) := by
    have := mul_le_mul_of_nonneg_left hprec hτη
    have h2 := mul_le_mul_of_nonneg_left hn (mul_nonneg hA.le hτη)
    nlinarith only [this, h2]
  have : (τ + η) * Real.log (1 / ρ) / ((N : ℝ) * Real.log 2) ≤ (τ + η) * (H + 3) := by
    rw [div_le_iff₀ hA]; linarith only [h1]
  rw [add_assoc, add_div]
  linarith only [this]

/-- A window of relative length `ℓ` has mesh at most `ρ ^ ℓ`. -/
theorem mesh_le_rpow_of_relative_length {N n a b : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ) (hscale : mesh N n ≤ ρ)
    (hlength : ℓ * n ≤ (b - a : ℕ)) : mesh N (b - a) ≤ ρ ^ ℓ := by
  have hlog := Real.log_le_log (mesh_pos N n) hscale
  rw [log_mesh] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hℓ
  have hA : 0 ≤ (N : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hlen := mul_le_mul_of_nonneg_left hlength hA
  apply (Real.log_le_log_iff (mesh_pos _ _) (Real.rpow_pos_of_pos hρ _)).mp
  rw [log_mesh, Real.log_rpow hρ]
  nlinarith only [hmul, hlen]

/-- Reserving at most three terminal blocks halves the relative length. -/
theorem mesh_le_rpow_of_reserved_length {N n H a b : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ) (hH : 3 ≤ H) (hnH : n ≤ H + 3)
    (hscale : mesh N n ≤ ρ) (hlength : ℓ * H ≤ (b - a : ℕ)) :
    mesh N (b - a) ≤ ρ ^ (ℓ / 2) := by
  apply mesh_le_rpow_of_relative_length hρ (by positivity) hscale
  have hnH' : (n : ℝ) ≤ H + 3 := by exact_mod_cast hnH
  have hH' : (3 : ℝ) ≤ H := by exact_mod_cast hH
  have hcompare := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ 2 * H by linarith) hℓ
  nlinarith only [hcompare, hlength]

/-- The first paired cap bounds the chord excess of every window of length
at most the horizon. -/
theorem chord_cap_upper {N n H : ℕ} (hN : 0 < N) {ρ τ η s d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s)
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hcfg : CFrozen ρ η s d P m T) (hHn : H ≤ n) (hρH : ρ ≤ mesh N H)
    (hregT : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card =
        ((T y).filter (fun z => blockGrid N k z = blockGrid N k l')).card)
    (hcap : ∀ a b : ℕ, a < b → b ≤ n → ∀ x ∈ P,
      ((P.image (blockGrid N b)).card : ℝ) * (((T x).image (blockGrid N (b - a))).card : ℝ) ≤
        ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 * ((P.image (blockGrid N a)).card : ℝ) *
          (((T x).image (blockGrid N 0)).card : ℝ))
    {a b : ℕ} (hab : a < b) (hbn : b ≤ n) (hlen : b - a ≤ H) :
    (chordSlope (gridLogProfile N P) a b - (2 - s)) * ((b : ℝ) - a) ≤
      ((τ + η) * Real.log (1 / ρ) + Real.log 9 + s * Real.log 2) / ((N : ℝ) * Real.log 2) := by
  obtain ⟨x, hx⟩ := hcfg.1
  obtain ⟨hTcard, hTbox, -, hTnc, -⟩ := hcfg.2.2.2.2.2 x hx
  have hTne : (T x).Nonempty := by
    rw [← Finset.card_pos, hTcard]; exact hcfg.2.2.2.2.1
  exact paired_cap_chord_upper N hN hρ hρ1 hη hs P (T x) ⟨x, hx⟩ hTne hTbox
    ((nonconcentrated_iff _ _ _ _).mpr (by
      intro z r hr hr1
      have := hTnc z r hr hr1
      rw [hTcard] at this ⊢; exact this))
    hab (hρH.trans (mesh_mono N hlen))
    (fun l hl' l' hl'' => hregT _ (hlen.trans hHn) x hx x hx l hl' l' hl'')
    (hcap _ _ hab hbn x hx)

/-- The first paired cap bounds the clamping excess of every piece of a
superlinear partition of the coarse profile. -/
theorem superlinear_cap_pieces {N n H : ℕ} (hN : 0 < N) {ρ τ η s d c ε : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hs : 0 ≤ s)
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hcfg : CFrozen ρ η s d P m T) (hHn : H ≤ n) (hρH : ρ ≤ mesh N H)
    (hregT : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card =
        ((T y).filter (fun z => blockGrid N k z = blockGrid N k l')).card)
    (hcap : ∀ a b : ℕ, a < b → b ≤ n → ∀ x ∈ P,
      ((P.image (blockGrid N b)).card : ℝ) * (((T x).image (blockGrid N (b - a))).card : ℝ) ≤
        ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 * ((P.image (blockGrid N a)).card : ℝ) *
          (((T x).image (blockGrid N 0)).card : ℝ))
    {o a K : ℕ} (hl : SuperlinearPartition (gridLogProfile N P) o a K c ε) (haH : a ≤ H) :
    ∀ i : ℕ, i < K → ((c + ε * i) - (2 - s)) * ((hl.cut (i + 1) : ℝ) - hl.cut i) ≤
      ((τ + η) * Real.log (1 / ρ) + Real.log 9 + s * Real.log 2) / ((N : ℝ) * Real.log 2) := by
  intro i hi
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hlogρ : 0 ≤ Real.log (1 / ρ) := by
    rw [one_div, Real.log_inv]; exact neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1)
  have hE0 : 0 ≤ ((τ + η) * Real.log (1 / ρ) + Real.log 9 + s * Real.log 2) /
      ((N : ℝ) * Real.log 2) := by
    apply div_nonneg _ hA.le
    have h9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ s * Real.log 2 := mul_nonneg hs (Real.log_nonneg (by norm_num))
    have h3 : 0 ≤ (τ + η) * Real.log (1 / ρ) := mul_nonneg (by linarith) hlogρ
    linarith
  have hmono := hl.mono i (i + 1) (by omega) (by omega)
  rcases eq_or_lt_of_le hmono with heq | hlt
  · rw [heq, sub_self, mul_zero]; exact hE0
  · have hb'n : hl.cut (i + 1) ≤ n :=
      ((hl.bounds (i + 1) (by omega)).2.trans haH).trans hHn
    have hlen : hl.cut (i + 1) - hl.cut i ≤ H := by
      have := (hl.bounds (i + 1) (by omega)).2
      omega
    have hupper := chord_cap_upper hN hρ hρ1 hη hs hcfg hHn hρH hregT hcap hlt hb'n hlen
    have hlow := hl.lower i hi (hl.cut (i + 1)) hmono le_rfl
    have hpos : (0 : ℝ) < (hl.cut (i + 1) : ℝ) - hl.cut i :=
      sub_pos.mpr (Nat.cast_lt.mpr hlt)
    have hchord : chordSlope (gridLogProfile N P) (hl.cut i) (hl.cut (i + 1)) *
        ((hl.cut (i + 1) : ℝ) - hl.cut i) =
        gridLogProfile N P (hl.cut (i + 1)) - gridLogProfile N P (hl.cut i) := by
      dsimp [chordSlope]; field_simp
    nlinarith only [hupper, hlow, hchord]

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
