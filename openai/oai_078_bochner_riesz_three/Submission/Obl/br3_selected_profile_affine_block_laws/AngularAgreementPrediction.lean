/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AngularAgreementPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit5b45db2.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AngularAgreementPrediction.lean. Written in this workspace by x0559.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoherenceEntropy
import Submission.Obl.br3_selected_profile_affine_block_laws.AnglePrefixAlphabet
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsCongruence

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open Submission.Obl.br3_particle_predictable_angle_localization
open scoped Classical

theorem unit_sine_swap_div {r v : ℂ} (hr : ‖r‖ = 1) :
    |(r * star v).im| = |(v / r).im| := by
  have heq : (r * star v).im = -(v / r).im := by
    rw [div_eq_mul_inv, Complex.inv_eq_conj hr]
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [heq, abs_neg]

/-- Projective angular agreement predicts the actual later normal grid
from the earlier raw label. Only the grid alphabet is charged on the
exceptional event, never the raw aperture alphabet. -/
theorem angular_prefix_recovery_of_agreement
    {Ω J : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, DecidableEq (J n)]
    (m : ℕ → ℕ) (p : ∀ n, Ω n → ℝ)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (left : ∀ n, Ω n → J n) (right : ∀ n, Ω n → Fin (m n))
    (r : ∀ n, J n → ℂ) (v : ∀ n, Fin (m n) → ℂ)
    (hr : ∀ n j, ‖r n j‖ = 1) (hv : ∀ n j, ‖v n j‖ = 1)
    (ρ d : ℕ → ℝ) {K : ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hd : ∀ n, 0 ≤ d n) (hdK : ∀ n, d n ≤ K)
    (hbad : Tendsto (fun n => ∑ ω,
      if (ρ n) ^ (d n) ≤ |(v n (right n ω) / r n (left n ω)).im| then p n ω else 0)
      atTop (𝓝 0)) :
    Tendsto (fun n => Obs.condEnt (p n)
      (fun ω => gridIndex (16 * (ρ n) ^ (d n)) (v n (right n ω))) (left n) /
        Real.log (1 / ρ n)) atTop (𝓝 0) := by
  letI : ∀ n, Nonempty (Fin (m n)) := fun n => by
    have hpos : 0 < ∑ ω, p n ω := by rw [hp1 n]; norm_num
    obtain ⟨ω, _, _⟩ := (sum_pos_iff_of_nonneg (fun ω _ => hp n ω)).mp hpos
    exact ⟨right n ω⟩
  let s := fun n => (ρ n) ^ (d n)
  let child := fun n ω => anglePrefixValue (s n) (v n) (right n ω)
  let bad := fun n ω => if s n ≤ |(v n (right n ω) / r n (left n ω)).im| then true else false
  let list := fun n j => univ.filter
    (fun q : AnglePrefixAlphabet (s n) (v n) => q.val ∈ angleMenu (s n) (r n j))
  have hcard (n : ℕ) (j : J n) : (list n j).card ≤ 242 := by
    have hinj : Function.Injective (Subtype.val : AnglePrefixAlphabet (s n) (v n) → ℤ × ℤ) :=
      Subtype.val_injective
    rw [← card_image_of_injective (list n j) hinj]
    apply le_trans _ (angleMenu_card (s n) (r n j))
    apply card_le_card
    intro q hq
    obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hq').2
  have hlist (n : ℕ) (ω : Ω n) (_hω : 0 < p n ω) (hfalse : bad n ω = false) :
      child n ω ∈ list n (left n ω) := by
    have hnear : |(v n (right n ω) / r n (left n ω)).im| < s n := by
      by_contra! hh
      simp only [bad, hh, ite_true, Bool.true_eq_false] at hfalse
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    apply gridIndex_mem_angleMenu (Real.rpow_pos_of_pos (hρ n) (d n)) (hr n _) (hv n _)
    rw [unit_sine_swap_div (hr n _)]
    have hs : 0 < s n := Real.rpow_pos_of_pos (hρ n) (d n)
    linarith only [hnear, hs]
  have heq (n : ℕ) : Obs.condEnt (p n) (child n) (left n) =
      Obs.condEnt (p n) (fun ω => gridIndex (16 * (ρ n) ^ (d n)) (v n (right n ω))) (left n) := by
    apply Obs.condEnt_congr
    · intro ω ω'
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · intro _ _
      rfl
  let ell := fun n => Real.log (1 / ρ n)
  have hell (n : ℕ) : 0 < ell n := Real.log_pos ((one_lt_div (hρ n)).mpr (hρ1 n))
  have helllim := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim
  let A := Real.log 16 + 2 * K
  have hnonneg (n : ℕ) : 0 ≤ ∑ ω, if bad n ω then p n ω else 0 := by
    apply sum_nonneg
    intro ω _
    split_ifs
    · exact hp n ω
    · exact le_rfl
  have hbad' : Tendsto (fun n => ∑ ω, if bad n ω then p n ω else 0) atTop (𝓝 0) := by
    convert hbad using 1
    funext n
    apply sum_congr rfl
    intro ω _
    by_cases hh : (ρ n) ^ (d n) ≤ |(v n (right n ω) / r n (left n ω)).im|
    · simp only [bad, s, hh, ite_true, ↓reduceIte]
    · simp only [bad, s, hh, ite_false, Bool.false_eq_true, ↓reduceIte]
  have hup : ∀ᶠ n in atTop,
      Obs.condEnt (p n) (child n) (left n) / ell n ≤
        (Real.log 2 + Real.log 242) / ell n + (∑ ω, if bad n ω then p n ω else 0) * A := by
    filter_upwards [helllim.eventually_ge_atTop 1] with n hn
    have hf := conditional_entropy_le_list_error (p n) (hp n) (hp1 n)
      (child n) (left n) (bad n) (list n) 242 (by norm_num) (hcard n) (hlist n)
    have ha := anglePrefixAlphabet_log_card (hρ n) (hρ1 n) (hd n) (hdK n) hn (v n) (hv n)
    have hdiv := div_le_div_of_nonneg_right hf (hell n).le
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hell n)).mpr ha) (hnonneg n)
    calc
      _ ≤ (Real.log 2 + Real.log 242 +
          (∑ ω, if bad n ω then p n ω else 0) * Real.log (Fintype.card (AnglePrefixAlphabet (s n) (v n)))) /
          ell n := hdiv
      _ = (Real.log 2 + Real.log 242) / ell n + (∑ ω, if bad n ω then p n ω else 0) *
          (Real.log (Fintype.card (AnglePrefixAlphabet (s n) (v n))) / ell n) := by ring
      _ ≤ _ := add_le_add le_rfl hmul
  have hlimit : Tendsto (fun n => Obs.condEnt (p n) (child n) (left n) / ell n) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg (Obs.condEnt_nonneg (hp n) _ _) (hell n).le) hup
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds.div_atTop helllim).add (hbad'.mul (tendsto_const_nhds (x := A)))
  exact hlimit.congr' (Eventually.of_forall fun n => congrArg (fun x => x / ell n) (heq n))

end Submission.Obl.br3_selected_profile_affine_block_laws
