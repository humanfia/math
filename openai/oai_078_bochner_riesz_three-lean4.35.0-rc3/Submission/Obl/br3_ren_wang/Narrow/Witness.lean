-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Witness.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Witness.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Model
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Witness
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ScalarGain

/-!
The actual supercritical window has common pencil counts and positive
logarithmic length. The count equalities and grid estimates are imported
from accepted obligations o203 and o207.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

/-- A supercritical window belongs to every original pencil, with no
selection or retention loss. Exact regularity supplies the count equality. -/
theorem Supercritical.common_witness {ρ τ η s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (h : Supercritical ρ τ N n P T) (hsrc : Source ρ η s d N n P m T) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ ∀ x ∈ P,
      ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 *
          ((P.image (blockGrid N a)).card : ℝ) *
          (((T x).image (blockGrid N 0)).card : ℝ) <
        ((P.image (blockGrid N b)).card : ℝ) *
          (((T x).image (blockGrid N (b - a))).card : ℝ) := by
  obtain ⟨a, b, hab, hbn, x, hx, hsuper⟩ := h
  refine ⟨a, b, hab, hbn, ?_⟩
  intro y hy
  have hcounts (k : ℕ) (hk : k ≤ n) :
      ((T x).image (blockGrid N k)).card = ((T y).image (blockGrid N k)).card :=
    Submission.Obl.br3_rw_sharp_joint_reverse_pruning.fibre_image_card_eq
      hsrc.cfg.2.2.2.2.1 (fun z hz => (hsrc.cfg.2.2.2.2.2 z hz).1)
      (hsrc.pencil_regular k hk) hx hy
  rw [← hcounts 0 (Nat.zero_le _), ← hcounts (b - a) (by omega)]
  exact hsuper

/-- The strict logarithmic excess keeps both original root populations. -/
theorem log_supercritical {ρ τ scale H₀ H₁ F₀ F₁ : ℝ}
    (hρ : 0 < ρ) (hscale : 0 < scale)
    (hH₀ : 0 < H₀) (hH₁ : 0 < H₁) (hF₀ : 0 < F₀) (hF₁ : 0 < F₁)
    (h : ρ ^ (-τ) * scale ^ 2 * H₀ * F₀ < H₁ * F₁) :
    τ * Real.log (1 / ρ) + 2 * Real.log scale <
      (Real.log H₁ - Real.log H₀) + (Real.log F₁ - Real.log F₀) := by
  have hh := Real.log_lt_log (by positivity : 0 < ρ ^ (-τ) * scale ^ 2 * H₀ * F₀) h
  repeat rw [Real.log_mul (by positivity) (by positivity)] at hh
  rw [Real.log_rpow hρ, Real.log_pow] at hh
  rw [one_div, Real.log_inv]
  norm_num at hh
  nlinarith only [hh]

/-- The frozen witness is exactly an excess of the joint point-window
and pencil-prefix logarithmic profiles over ambient dimension two. -/
theorem supercritical_profile {N a b : ℕ} {ρ τ : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hab : a < b)
    (P L : Finset Plane) (hP : P.Nonempty) (hL : L.Nonempty)
    (h : ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 *
        ((P.image (blockGrid N a)).card : ℝ) *
        ((L.image (blockGrid N 0)).card : ℝ) <
      ((P.image (blockGrid N b)).card : ℝ) *
        ((L.image (blockGrid N (b - a))).card : ℝ)) :
    τ * Real.log (1 / ρ) / ((N : ℝ) * Real.log 2) + 2 * ((b : ℝ) - a) <
      (gridLogProfile N P b - gridLogProfile N P a) +
        (gridLogProfile N L (b - a) - gridLogProfile N L 0) := by
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hh := log_supercritical hρ (by positivity : 0 < (2 : ℝ) ^ (N * (b - a)))
    (Nat.cast_pos.mpr (hP.image _).card_pos)
    (Nat.cast_pos.mpr (hP.image _).card_pos)
    (Nat.cast_pos.mpr (hL.image _).card_pos)
    (Nat.cast_pos.mpr (hL.image _).card_pos) h
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_sub hab.le] at hh
  unfold gridLogProfile
  apply (lt_of_mul_lt_mul_right (a := (N : ℝ) * Real.log 2) ?_ hA.le)
  field_simp
  nlinarith only [hh]

/-- The supercritical window has macroscopic logarithmic length. The
bound has no root error because both exact profiles have slope at most two. -/
theorem supercritical_length {N n a b : ℕ} {ρ τ η s d : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hN : 0 < N) (hρ : 0 < ρ)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hsrc : Source ρ η s d N n P m T) (hab : a < b) (hbn : b ≤ n)
    {x : Plane} (hx : x ∈ P)
    (h : ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 *
        ((P.image (blockGrid N a)).card : ℝ) *
        (((T x).image (blockGrid N 0)).card : ℝ) <
      ((P.image (blockGrid N b)).card : ℝ) *
        (((T x).image (blockGrid N (b - a))).card : ℝ)) :
    τ / 2 * Real.log (1 / ρ) <
      ((N : ℝ) * Real.log 2) * ((b : ℝ) - a) := by
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hL : (T x).Nonempty := card_pos.mp (by
    rw [(hsrc.cfg.2.2.2.2.2 x hx).1]
    exact hsrc.cfg.2.2.2.2.1)
  obtain ⟨hp⟩ := MI.exact_profile_of_frozen_regularity hρ hscale hsrc.cfg
    (blockGrid N) (fun _ _ _ => rfl) hsrc.point_regular
  obtain ⟨hf⟩ := Submission.Obl.br3_rw_multiscale_of_expansion.exists_grid_exactProfile
    N n hρ hscale (T x) hL (hsrc.cfg.2.2.2.2.2 x hx).2.1
    (hsrc.cfg.2.2.2.2.2 x hx).2.2.1
    (fun k hk => hsrc.pencil_regular k hk x hx x hx)
  have hpoint := (le_abs_self _).trans
    (gridLogProfile_lipschitz hN hp hsrc.cfg.1 a b hab.le hbn)
  have hpencil := (le_abs_self _).trans
    (gridLogProfile_lipschitz hN hf hL 0 (b - a) (Nat.zero_le _) (by omega))
  rw [Nat.cast_sub hab.le, Nat.cast_zero, sub_zero] at hpencil
  have hjoint := supercritical_profile hN hρ hab P (T x) hsrc.cfg.1 hL h
  have hratio : τ * Real.log (1 / ρ) / ((N : ℝ) * Real.log 2) <
      2 * ((b : ℝ) - a) := by linarith only [hjoint, hpoint, hpencil]
  have hmul := (div_lt_iff₀ hA).mp hratio
  nlinarith only [hmul]

/-- The two sparse cardinality caps bound the other side of the witness
length. No additive root constant is needed. -/
theorem supercritical_length_upper {N n a b : ℕ} {ρ τ η s d : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hρ : 0 < ρ) (hsrc : Source ρ η s d N n P m T) (hab : a < b)
    {x : Plane} (hx : x ∈ P)
    (h : ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 *
        ((P.image (blockGrid N a)).card : ℝ) *
        (((T x).image (blockGrid N 0)).card : ℝ) <
      ((P.image (blockGrid N b)).card : ℝ) *
        (((T x).image (blockGrid N (b - a))).card : ℝ)) :
    ((N : ℝ) * Real.log 2) * ((b : ℝ) - a) <
      ((d + s - τ) / 2 + η) * Real.log (1 / ρ) := by
  have hP := hsrc.cfg.1
  have hL : (T x).Nonempty := card_pos.mp (by
    rw [(hsrc.cfg.2.2.2.2.2 x hx).1]
    exact hsrc.cfg.2.2.2.2.1)
  have hp (k : ℕ) : (0 : ℝ) < (P.image (blockGrid N k)).card :=
    Nat.cast_pos.mpr (hP.image _).card_pos
  have hf (k : ℕ) : (0 : ℝ) < ((T x).image (blockGrid N k)).card :=
    Nat.cast_pos.mpr (hL.image _).card_pos
  have hpoint := Real.log_le_log (Nat.cast_pos.mpr hP.card_pos) hsrc.point_cap
  have hpencil := Real.log_le_log
    (Nat.cast_pos.mpr (card_pos.mpr hL))
    (show ((T x).card : ℝ) ≤ ρ ^ (-s - η) by
      rw [(hsrc.cfg.2.2.2.2.2 x hx).1]
      exact hsrc.pencil_cap)
  have hpb := Real.log_le_log (hp b)
    (Nat.cast_le.mpr (card_image_le : (P.image (blockGrid N b)).card ≤ P.card))
  have hfb := Real.log_le_log (hf (b - a))
    (Nat.cast_le.mpr (card_image_le :
      ((T x).image (blockGrid N (b - a))).card ≤ (T x).card))
  have hrootP : 0 ≤ Real.log ((P.image (blockGrid N a)).card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hP.image _).card_pos)
  have hrootF : 0 ≤ Real.log (((T x).image (blockGrid N 0)).card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hL.image _).card_pos)
  have hjoint := log_supercritical hρ (by positivity : 0 < (2 : ℝ) ^ (N * (b - a)))
    (hp a) (hp b) (hf 0) (hf (b - a)) h
  rw [Real.log_rpow hρ] at hpoint hpencil
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_sub hab.le] at hjoint
  rw [one_div, Real.log_inv] at hjoint ⊢
  nlinarith only [hjoint, hpoint, hpencil, hpb, hfb, hrootP, hrootF]

/-- A common actual window with both scale bounds, ready for the geometric
chart estimates. The exponents depend only on the original parameters. -/
theorem Supercritical.window_mesh {N n : ℕ} {ρ τ η s d : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (h : Supercritical ρ τ N n P T) (hN : 0 < N) (hρ : 0 < ρ)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hsrc : Source ρ η s d N n P m T) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧
      ρ ^ ((d + s - τ) / 2 + η) <
        Submission.Obl.br3_rw_multiscale_of_expansion.mesh N (b - a) ∧
      Submission.Obl.br3_rw_multiscale_of_expansion.mesh N (b - a) < ρ ^ (τ / 2) ∧
      ∀ x ∈ P,
        ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 *
            ((P.image (blockGrid N a)).card : ℝ) *
            (((T x).image (blockGrid N 0)).card : ℝ) <
          ((P.image (blockGrid N b)).card : ℝ) *
            (((T x).image (blockGrid N (b - a))).card : ℝ) := by
  obtain ⟨a, b, hab, hbn, hall⟩ := h.common_witness hsrc
  obtain ⟨x, hx⟩ := hsrc.cfg.1
  have hlo := supercritical_length hN hρ hscale hsrc hab hbn hx (hall x hx)
  have hhi := supercritical_length_upper hρ hsrc hab hx (hall x hx)
  rw [one_div, Real.log_inv] at hlo hhi
  refine ⟨a, b, hab, hbn, ?_, ?_, hall⟩
  · apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hρ _)
      (Submission.Obl.br3_rw_multiscale_of_expansion.mesh_pos _ _)).mp
    rw [Real.log_rpow hρ, Submission.Obl.br3_rw_multiscale_of_expansion.log_mesh,
      Nat.cast_sub hab.le]
    nlinarith only [hhi]
  · apply (Real.log_lt_log_iff
      (Submission.Obl.br3_rw_multiscale_of_expansion.mesh_pos _ _)
      (Real.rpow_pos_of_pos hρ _)).mp
    rw [Real.log_rpow hρ, Submission.Obl.br3_rw_multiscale_of_expansion.log_mesh,
      Nat.cast_sub hab.le]
    nlinarith only [hlo]

/-- The point-excess scale is separated from both ends of the original
depth interval. This is the planar-dimension version of o203's pencil
witness estimate, using its accepted general logarithmic inequalities. -/
theorem PointExcess.interior {N n : ℕ} {ρ θ η s d : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (h : PointExcess ρ θ d N n P) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hd : 0 < d) (hd2 : d ≤ 2) (hθ : 0 < θ) (hη : η ≤ θ / 2)
    (hsmall : Real.log 16 < θ / 2 * Real.log (1 / ρ))
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hsrc : Source ρ η s d N n P m T) :
    ∃ k : ℕ, k ≤ n ∧
      ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ d < ((P.image (blockGrid N k)).card : ℝ) ∧
      θ / 4 * Real.log (1 / ρ) < (N : ℝ) * k * Real.log 2 ∧
      θ / 4 * Real.log (1 / ρ) < (N : ℝ) * (n - k : ℕ) * Real.log 2 := by
  obtain ⟨k, hk, hexc⟩ := h
  obtain ⟨hleft, hright⟩ :=
    Submission.Obl.br3_rw_sharp_joint_reverse_pruning.fibre_excess_log_bounds
      N k hρ P hsrc.cfg.2.1 hsrc.point_cap hexc
  have hL : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hH : 0 ≤ (N : ℝ) * k * Real.log 2 := by positivity
  have hdepth := MI.original_precision_le_depth (N := N) (n := n) hρ
    (show Submission.Obl.br3_rw_multiscale_of_expansion.mesh N n ≤ ρ by
      change 1 / (2 : ℝ) ^ (N * n) ≤ ρ
      linarith only [hscale, hρ])
  have hright' : θ / 2 * Real.log (1 / ρ) <
      d * (Real.log (1 / ρ) - (N : ℝ) * k * Real.log 2) := by
    nlinarith only [hright, hη, hL]
  have hdiff : 0 < Real.log (1 / ρ) - (N : ℝ) * k * Real.log 2 := by
    apply (mul_pos_iff_of_pos_left hd).mp
    exact (mul_pos (by positivity : 0 < θ / 2) hL).trans hright'
  have hmul := mul_nonneg (sub_nonneg.mpr hd2) hdiff.le
  have htail : (N : ℝ) * (n - k : ℕ) * Real.log 2 =
      (N : ℝ) * n * Real.log 2 - (N : ℝ) * k * Real.log 2 := by
    rw [Nat.cast_sub hk]
    ring
  refine ⟨k, hk, hexc, ?_, ?_⟩
  · nlinarith only [hleft, hsmall, hH, hd]
  · rw [htail]
    nlinarith only [hright', hmul, hdepth]

end Submission.Obl.br3_ren_wang.Narrow
