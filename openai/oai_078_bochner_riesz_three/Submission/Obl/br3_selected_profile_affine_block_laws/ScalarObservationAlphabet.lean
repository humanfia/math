/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarObservationAlphabet.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalAlphabetLimits
import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

noncomputable abbrev scalarGridCode (ρ d : ℝ) (value : Ω → ℝ) : Ω → Fin 1 → ℤ :=
  dataDepthGrid ρ (fun _ => d) (fun ω _ => value ω)

noncomputable abbrev ScalarGridAlphabet (ρ d : ℝ) (value : Ω → ℝ) :=
  univ.image (scalarGridCode ρ d value)

noncomputable abbrev scalarGridObservation (ρ d : ℝ) (value : Ω → ℝ)
    (ω : Ω) : ScalarGridAlphabet ρ d value := finiteGridTag (scalarGridCode ρ d value) ω

theorem scalarGridObservation_eq_iff (ρ d : ℝ) (value : Ω → ℝ) (ω ω' : Ω) :
    scalarGridObservation ρ d value ω' = scalarGridObservation ρ d value ω ↔
      scalarDepthBin ρ d (value ω') = scalarDepthBin ρ d (value ω) := by
  simp only [scalarGridObservation, finiteGridTag, Subtype.mk.injEq,
    scalarGridCode, dataDepthGrid, funext_iff, Fin.forall_fin_one]

theorem scalarGridAlphabet_log_card_bound [Nonempty Ω] {ρ d B : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 0 ≤ B) (hd : d ≤ B)
    (value : Ω → ℝ) (hvalue : ∀ ω, |value ω| ≤ 1) :
    Real.log (Fintype.card (ScalarGridAlphabet ρ d value)) ≤
      B * Real.log (1 / ρ) + Real.log 2 + Real.log 3 := by
  have hh := dataDepthGrid_log_card_bound hρ hρ1 hB (fun _ : Fin 1 => d)
    (fun _ => hd) (fun ω _ => value ω) 1 (fun ω _ => by simpa only [Nat.cast_one] using hvalue ω)
  simpa only [ScalarGridAlphabet, scalarGridCode, Fintype.card_coe,
    Nat.cast_one, one_mul, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, add_assoc] using hh

theorem scalarGridAlphabet_eventually_power_bound {Ω : ℕ → Type*}
    [∀ l, Fintype (Ω l)] [∀ l, Nonempty (Ω l)] {ρ : ℕ → ℝ} {d B : ℝ}
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hlim : Tendsto ρ atTop (𝓝 0))
    (hB : 0 ≤ B) (hd : d ≤ B) (value : ∀ l, Ω l → ℝ)
    (hvalue : ∀ l ω, |value l ω| ≤ 1) :
    ∀ᶠ l in atTop, (Fintype.card (ScalarGridAlphabet (ρ l) d (value l)) : ℝ) ≤
      (ρ l) ^ (-(B + 1)) := by
  have he := (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim).eventually
    (eventually_ge_atTop (Real.log 2 + Real.log 3))
  filter_upwards [he] with l hl
  have hcap := scalarGridAlphabet_log_card_bound (hρ l) (hρ1 l).le hB hd (value l) (hvalue l)
  haveI : Nonempty (ScalarGridAlphabet (ρ l) d (value l)) :=
    ⟨scalarGridObservation (ρ l) d (value l) (Classical.choice inferInstance)⟩
  have hcard : (0 : ℝ) < Fintype.card (ScalarGridAlphabet (ρ l) d (value l)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  apply (Real.log_le_log_iff hcard (Real.rpow_pos_of_pos (hρ l) _)).mp
  rw [Real.log_rpow (hρ l)]
  simp only [one_div, Real.log_inv] at hl hcap
  nlinarith only [hl, hcap]

theorem scalarGrid_zero_entropy_bound [Nonempty Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (value : Ω → ℝ) (hvalue : ∀ ω, |value ω| ≤ 1) :
    Obs.ent p (scalarGridObservation ρ 0 value) ≤ Real.log 2 + Real.log 3 := by
  have heq : Obs.ent p (scalarGridObservation ρ 0 value) = Obs.ent p (scalarGridCode ρ 0 value) := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [scalarGridObservation, finiteGridTag, Subtype.mk.injEq]
  rw [heq]
  have hh := scalarGridAlphabet_log_card_bound hρ hρ1 (B := 0) le_rfl le_rfl value hvalue
  simp only [zero_mul, zero_add, Fintype.card_coe, ScalarGridAlphabet] at hh
  exact (Obs.ent_le_log_card hp hp1 _).trans hh

theorem scalarGrid_zero_entropy_tendsto_zero {Ω : ℕ → Type*}
    [∀ l, Fintype (Ω l)] [∀ l, Nonempty (Ω l)] {ρ : ℕ → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hlim : Tendsto ρ atTop (𝓝 0))
    (p : ∀ l, Ω l → ℝ) (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (value : ∀ l, Ω l → ℝ) (hvalue : ∀ l ω, |value l ω| ≤ 1) :
    Tendsto (fun l => Obs.ent (p l) (scalarGridObservation (ρ l) 0 (value l)) /
      Real.log (1 / ρ l)) atTop (𝓝 0) := by
  exact squeeze_zero
    (fun l => div_nonneg (Obs.ent_nonneg (hp l) (hp1 l) _)
      (Real.log_pos ((one_lt_div (hρ l)).mpr (hρ1 l))).le)
    (fun l => div_le_div_of_nonneg_right
      (scalarGrid_zero_entropy_bound (p l) (hp l) (hp1 l) (hρ l) (hρ1 l).le (value l) (hvalue l))
      (Real.log_pos ((one_lt_div (hρ l)).mpr (hρ1 l))).le)
    (tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim))

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
