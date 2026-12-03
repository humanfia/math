-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/OriginalProfiles.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/OriginalProfiles.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.PencilProfiles
import Submission.Obl.br3_ren_wang.Narrow.PencilSlope
import Submission.Obl.br3_ren_wang.Narrow.Witness
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ActualDecomposition

/-!
Finite scalar data from the actual frozen source. Original occupied
root counts are subtracted, and all mesh errors are explicit bounded
numbers of blocks. The error is not accumulated at each scale.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (ExactProfile mesh mesh_pos mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI

/-- Refining the actual dyadic grid cannot decrease its occupied count. -/
theorem prefix_card_mono (N : ℕ) (S : Finset Plane) {a b : ℕ} (hab : a ≤ b) :
    (S.image (blockGrid N a)).card ≤ (S.image (blockGrid N b)).card := by
  classical
  let q : (Fin 2 → ℤ) → Fin 2 → ℤ :=
    fun c i => c i / ((2 ^ (N * (b - a)) : ℕ) : ℤ)
  have he : (S.image (blockGrid N b)).image q = S.image (blockGrid N a) := by
    rw [image_image]
    apply image_congr
    intro x hx
    funext i
    exact Submission.Obl.br3_rw_regularize.blockGrid_div N a b hab x i
  rw [← he]
  exact card_image_le

/-- This monotonicity uses only dyadic nesting; exact regularity is
needed later for the quantitative Frostman and Lipschitz estimates. -/
theorem gridLogProfile_mono (N : ℕ) (S : Finset Plane) (hS : S.Nonempty) :
    Monotone (gridLogProfile N S) := by
  intro a b hab
  apply div_le_div_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr (hS.image _).card_pos)
      (Nat.cast_le.mpr (prefix_card_mono N S hab)))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))

/-- The coarse Frostman lower bound extends through every fine level,
losing at most three blocks. -/
theorem gridLogProfile_full_prefix_lower {N n : ℕ} {ρ η d : ℝ}
    {S : Finset Plane} (hN : 0 < N)
    (hp : ExactProfile n (2 ^ (2 * N)) 9 S (blockGrid N)) (hS : S.Nonempty)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hscale : mesh N n ≤ ρ / 4) (hprevious : ρ / 4 < mesh N (n - 1))
    (hnc : Nonconcentrated ρ d (ρ ^ (-η)) S) {k : ℕ} (hk : k ≤ n) :
    d * k - (η * n + 3 * d +
      (d * Real.log 2 + Real.log 9) / ((N : ℝ) * Real.log 2)) ≤
      gridLogProfile N S k - gridLogProfile N S 0 := by
  let j := min k (n - 3)
  have hjk : j ≤ k := min_le_left _ _
  have hjn : j ≤ n := hjk.trans hk
  have hρj : ρ ≤ 2 * mesh N j := by
    by_cases hn : 3 ≤ n
    · have hh := (incidence_width_le_reserved_mesh hN hn hprevious).trans
        (mesh_mono N (min_le_right k (n - 3)))
      change ρ ≤ 2 * mesh N (min k (n - 3))
      linarith only [hh, mesh_pos N (min k (n - 3))]
    · have hj0 : j = 0 := by dsimp only [j]; omega
      rw [hj0]
      norm_num [mesh]
      linarith only [hρ1]
  have hh := gridLogProfile_coarse_prefix_lower hN hp hS hρ hρ1.le hη hd
    hscale hnc hjn hρj
  have hm := gridLogProfile_mono N S hS hjk
  have hdist : (k : ℝ) - j ≤ 3 := by
    have : k - j ≤ 3 := by dsimp only [j]; omega
    exact_mod_cast this
  have hdist' := mul_le_mul_of_nonneg_left hdist hd
  linarith only [hh, hm, hdist']

/-- Sparse original cardinality caps bound the terminal relative
profile in the same block units, with no root-count error. -/
theorem gridLogProfile_terminal_cap {N n : ℕ} {ρ η d : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hdη : 0 ≤ d + η)
    (hscale : mesh N n ≤ ρ / 4) (S : Finset Plane) (hS : S.Nonempty)
    (hcap : (S.card : ℝ) ≤ ρ ^ (-d - η)) :
    gridLogProfile N S n - gridLogProfile N S 0 ≤ (d + η) * n := by
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hcount := Real.log_le_log (Nat.cast_pos.mpr hS.card_pos) hcap
  rw [Real.log_rpow hρ] at hcount
  have hfin := Real.log_le_log (Nat.cast_pos.mpr (hS.image _).card_pos)
    (Nat.cast_le.mpr (card_image_le : (S.image (blockGrid N n)).card ≤ S.card))
  have hroot : 0 ≤ Real.log ((S.image (blockGrid N 0)).card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hS.image _).card_pos)
  have hdepth := original_precision_le_depth hρ
    (show mesh N n ≤ ρ by linarith only [hscale, hρ])
  have hscaled := mul_le_mul_of_nonneg_left hdepth hdη
  rw [one_div, Real.log_inv] at hscaled
  unfold gridLogProfile
  rw [← sub_div, div_le_iff₀ hA]
  nlinarith only [hcount, hfin, hroot, hscaled]

/-- Relative original occupied counts, in canonical block units. -/
noncomputable def relativeGridProfile (N : ℕ) (S : Finset Plane) (k : ℕ) : ℝ :=
  gridLogProfile N S k - gridLogProfile N S 0

/-- A bounded grid error, depending on the block length alone. -/
noncomputable def profileGridError (N : ℕ) : ℝ :=
  6 + (2 * Real.log 2 + Real.log 9 + Real.log 121) / ((N : ℝ) * Real.log 2)

theorem profileGridError_nonneg (N : ℕ) : 0 ≤ profileGridError N := by
  unfold profileGridError
  positivity

/-- Finite numerical data supplied by an actual original source. The
pencil slope error is charged once for an arbitrary interval. -/
structure FiniteOriginalProfiles (s d η E : ℝ) (n : ℕ) (h f : ℕ → ℝ) : Prop where
  point_zero : h 0 = 0
  pencil_zero : f 0 = 0
  point_mono : ∀ a b : ℕ, a ≤ b → b ≤ n → h a ≤ h b
  pencil_mono : ∀ a b : ℕ, a ≤ b → b ≤ n → f a ≤ f b
  point_growth : ∀ a b : ℕ, a ≤ b → b ≤ n → h b - h a ≤ 2 * ((b : ℝ) - a)
  pencil_growth : ∀ a b : ℕ, a ≤ b → b ≤ n → f b - f a ≤ ((b : ℝ) - a) + E
  point_lower : ∀ k ≤ n, d * k - η * n - E ≤ h k
  pencil_lower : ∀ k ≤ n, s * k - η * n - E ≤ f k
  point_terminal : h n ≤ (d + η) * n
  pencil_terminal : f n ≤ (s + η) * n

/-- All the finite scalar profile conditions follow from the frozen
configuration and its ACTUAL regularity/caps. No profile certificate
or linearity of the pencil profile is assumed. -/
theorem Source.finite_original_profiles {ρ η s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hsrc : Source ρ η s d N n P m T) (hN : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hscale : mesh N n ≤ ρ / 4) (hprevious : ρ / 4 < mesh N (n - 1))
    {x₀ : Plane} (hx₀ : x₀ ∈ P) :
    FiniteOriginalProfiles s d η (profileGridError N) n
      (relativeGridProfile N P) (relativeGridProfile N (T x₀)) := by
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hL : (T x₀).Nonempty := card_pos.mp (by
    rw [(hsrc.cfg.2.2.2.2.2 x₀ hx₀).1]
    exact hsrc.cfg.2.2.2.2.1)
  obtain ⟨hp⟩ := exact_profile_of_frozen_regularity hρ hscale hsrc.cfg
    (blockGrid N) (fun _ _ _ => rfl) hsrc.point_regular
  obtain ⟨hf⟩ := Submission.Obl.br3_rw_multiscale_of_expansion.exists_grid_exactProfile
    N n hρ hscale (T x₀) hL (hsrc.cfg.2.2.2.2.2 x₀ hx₀).2.1
    (hsrc.cfg.2.2.2.2.2 x₀ hx₀).2.2.1
    (fun k hk => hsrc.pencil_regular k hk x₀ hx₀ x₀ hx₀)
  have hcfg := cfg_of_cfrozen hsrc.cfg
  have herr (v : ℝ) (hv : v ≤ 2) :
      3 * v + (v * Real.log 2 + Real.log 9) / ((N : ℝ) * Real.log 2) ≤
        profileGridError N := by
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hl121 : 0 ≤ Real.log 121 := Real.log_nonneg (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hv hl2
    have hdiv := div_le_div_of_nonneg_right hmul hA.le
    have hdiv121 : 0 ≤ Real.log 121 / ((N : ℝ) * Real.log 2) := div_nonneg hl121 hA.le
    unfold profileGridError
    rw [add_div, add_div]
    rw [add_div]
    linarith only [hv, hdiv, hdiv121]
  have hpc : (T x₀).card = m := (hsrc.cfg.2.2.2.2.2 x₀ hx₀).1
  refine ⟨by simp [relativeGridProfile], by simp [relativeGridProfile],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab hb
    exact sub_le_sub_right (gridLogProfile_mono N P hsrc.cfg.1 hab) _
  · intro a b hab hb
    exact sub_le_sub_right (gridLogProfile_mono N (T x₀) hL hab) _
  · intro a b hab hb
    have hh := (le_abs_self _).trans (gridLogProfile_lipschitz hN hp hsrc.cfg.1 a b hab hb)
    simpa only [relativeGridProfile, sub_sub_sub_cancel_right] using hh
  · intro a b hab hb
    have hh := hsrc.pencil_profile_terminal_growth_le hN hρ hscale hprevious hab hb hx₀
    have hmore : 3 + Real.log 121 / ((N : ℝ) * Real.log 2) ≤ profileGridError N := by
      unfold profileGridError
      rw [add_div, add_div]
      have h2 : 0 ≤ 2 * Real.log 2 / ((N : ℝ) * Real.log 2) := by positivity
      have h9 : 0 ≤ Real.log 9 / ((N : ℝ) * Real.log 2) := by positivity
      linarith
    dsimp only [relativeGridProfile]
    linarith only [hh, hmore]
  · intro k hk
    have hh := gridLogProfile_full_prefix_lower hN hp hsrc.cfg.1 hρ hρ1 hη hd
      hscale hprevious hcfg.2.2.2.1 hk
    have he := herr d hd2
    dsimp only [relativeGridProfile]
    linarith only [hh, he]
  · intro k hk
    have hh := gridLogProfile_full_prefix_lower hN hf hL hρ hρ1 hη hs
      hscale hprevious (hcfg.2.2.2.2.2 x₀ hx₀).2.2.2.1 hk
    have he := herr s (hs1.trans (by norm_num))
    dsimp only [relativeGridProfile]
    linarith only [hh, he]
  · exact gridLogProfile_terminal_cap hN hρ (add_nonneg hd hη) hscale P hsrc.cfg.1 hsrc.point_cap
  · apply gridLogProfile_terminal_cap hN hρ (add_nonneg hs hη) hscale (T x₀) hL
    rw [hpc]
    exact hsrc.pencil_cap

/-- The original root count is bounded, before selecting a root cell. -/
theorem gridLogProfile_root_le {N : ℕ} (_hN : 0 < N) (S : Finset Plane)
    (hS : S.Nonempty) (hbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    gridLogProfile N S 0 ≤ Real.log 9 / ((N : ℝ) * Real.log 2) := by
  have hh := Real.log_le_log (Nat.cast_pos.mpr (hS.image _).card_pos)
    (Nat.cast_le.mpr (Submission.Obl.br3_rw_regularize.blockGrid_roots N S hbox))
  exact div_le_div_of_nonneg_right hh
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))

/-- Point excess is strict excess of the actual relative count profile,
with just the original bounded-root correction. -/
theorem PointExcess.relative_log_excess {ρ η s d θ : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (he : PointExcess ρ θ d N n P) (hsrc : Source ρ η s d N n P m T)
    (hN : 0 < N) (hρ : 0 < ρ) :
    ∃ k ≤ n, d * k + θ * Real.log (1 / ρ) / ((N : ℝ) * Real.log 2) -
        Real.log 9 / ((N : ℝ) * Real.log 2) < relativeGridProfile N P k := by
  obtain ⟨k, hk, hexcess⟩ := he
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hlog := Real.log_lt_log (by positivity :
    0 < ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ d) hexcess
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hρ,
    Real.log_rpow (by positivity), Real.log_pow, Nat.cast_mul] at hlog
  have hraw : d * k + θ * Real.log (1 / ρ) / ((N : ℝ) * Real.log 2) <
      gridLogProfile N P k := by
    have heq : d * k + θ * Real.log (1 / ρ) / ((N : ℝ) * Real.log 2) =
        (d * k * ((N : ℝ) * Real.log 2) + θ * Real.log (1 / ρ)) /
          ((N : ℝ) * Real.log 2) := by field_simp
    unfold gridLogProfile
    rw [heq, div_lt_div_iff_of_pos_right hA]
    rw [one_div, Real.log_inv]
    nlinarith only [hlog]
  have hr := gridLogProfile_root_le hN P hsrc.cfg.1 hsrc.cfg.2.1
  refine ⟨k, hk, ?_⟩
  dsimp only [relativeGridProfile]
  linarith only [hraw, hr]

/-- The physical precision lies within three blocks of the terminal
depth, in the direction used to retain strict witness margins. -/
theorem precision_ge_depth_sub_three {ρ : ℝ} {N n : ℕ}
    (hN : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hprevious : ρ / 4 < mesh N (n - 1)) :
    ((N : ℝ) * Real.log 2) * ((n : ℝ) - 3) ≤ Real.log (1 / ρ) := by
  by_cases hn : 3 ≤ n
  · have hh := Real.log_le_log hρ (incidence_width_le_reserved_mesh hN hn hprevious)
    rw [Submission.Obl.br3_rw_multiscale_of_expansion.log_mesh, Nat.cast_sub hn] at hh
    norm_num only [Nat.cast_ofNat] at hh
    rw [one_div, Real.log_inv]
    nlinarith only [hh]
  · have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    have hA : 0 ≤ (N : ℝ) * Real.log 2 := by positivity
    have hzero : 0 ≤ Real.log (1 / ρ) :=
      Real.log_nonneg ((one_le_div hρ).mpr hρ1.le)
    nlinarith only [hn', hA, hzero]

/-- At sufficiently many blocks, the point witness gives a fixed
fraction of its stated excess in terminal-depth units. -/
theorem PointExcess.relative_depth_excess {ρ η s d θ : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (he : PointExcess ρ θ d N n P) (hsrc : Source ρ η s d N n P m T)
    (hN : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hθ : 0 < θ)
    (hprevious : ρ / 4 < mesh N (n - 1))
    (hlarge : 3 * θ + Real.log 9 / ((N : ℝ) * Real.log 2) ≤ θ / 2 * n) :
    ∃ k ≤ n, d * k + θ / 2 * n < relativeGridProfile N P k := by
  obtain ⟨k, hk, hraw⟩ := he.relative_log_excess hsrc hN hρ
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hdepth := precision_ge_depth_sub_three hN hρ hρ1 hprevious
  have hdepth' : (n : ℝ) - 3 ≤ Real.log (1 / ρ) / ((N : ℝ) * Real.log 2) :=
    (le_div_iff₀ hA).mpr (by nlinarith only [hdepth])
  have hθdepth := mul_le_mul_of_nonneg_left hdepth' hθ.le
  rw [← mul_div_assoc] at hθdepth
  refine ⟨k, hk, ?_⟩
  nlinarith only [hraw, hlarge, hθdepth]

/-- The supercritical witness is a strict joint-profile excess, on the
same original pencils and point prefixes. -/
theorem Supercritical.relative_depth_excess {ρ η s d τ : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (he : Supercritical ρ τ N n P T) (hsrc : Source ρ η s d N n P m T)
    (hN : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hτ : 0 < τ) (hn : 6 ≤ n)
    (hprevious : ρ / 4 < mesh N (n - 1)) {x₀ : Plane} (hx₀ : x₀ ∈ P) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧
      2 * ((b : ℝ) - a) + τ / 2 * n <
        (relativeGridProfile N P b - relativeGridProfile N P a) +
          relativeGridProfile N (T x₀) (b - a) := by
  obtain ⟨a, b, hab, hb, hexcess⟩ := he.common_witness hsrc
  have hL : (T x₀).Nonempty := card_pos.mp (by
    rw [(hsrc.cfg.2.2.2.2.2 x₀ hx₀).1]
    exact hsrc.cfg.2.2.2.2.1)
  have hraw := supercritical_profile hN hρ hab P (T x₀) hsrc.cfg.1 hL (hexcess x₀ hx₀)
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hdepth := precision_ge_depth_sub_three hN hρ hρ1 hprevious
  have hdepth' : (n : ℝ) - 3 ≤ Real.log (1 / ρ) / ((N : ℝ) * Real.log 2) :=
    (le_div_iff₀ hA).mpr (by nlinarith only [hdepth])
  have hτdepth := mul_le_mul_of_nonneg_left hdepth' hτ.le
  rw [← mul_div_assoc] at hτdepth
  have hn' : (6 : ℝ) ≤ n := Nat.cast_le.mpr hn
  refine ⟨a, b, hab, hb, ?_⟩
  dsimp only [relativeGridProfile]
  nlinarith only [hraw, hτdepth, hτ, hn']

end Submission.Obl.br3_ren_wang.Narrow
