/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarParameterSurprise.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1f58462985d4b9d2b58c676ecedd552b60e057fd.
Source: Submission/Obl/br3_transport_of_cap_bounds/ScalarParameterSurprise.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarParameterPrefixes
import Submission.Obl.br3_selected_profile_affine_block_laws.NegatedGridRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationSurpriseDecoding
import Submission.Obl.br3_selected_profile_affine_block_laws.CanonicalPrefixSurprise

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization.FiniteObservations (surprise)
open scoped Classical

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- The normalized parameter's ORIGINAL sampled surprises are close to
the original scalar real-depth surprises on the SAME law and parent. -/
theorem scalarParameter_prefix_surprise_difference_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → P) (decode : P → ℤ) (raw : Ω → ℝ)
    {ε d fine sign h a : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hd : 0 ≤ d) (hh : 0 ≤ h) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hf : d + h ≤ fine) (hsign : |sign| = 1)
    (hdecode : ∀ ω, decode (parent ω) = scalarDepthBin ε d (raw ω)) :
    (∑ ω, p ω * |rawObservationSurprise ε p parent
      (fun v => (⌊scalarPrefixBlockParameter ε d fine sign (raw v) / ε ^ (h * a)⌋ : ℤ)) ω -
      rawObservationSurprise ε p parent (fun v => scalarDepthBin ε (d + h * a) (sign * raw v)) ω|) ≤
        (Real.log 5 + Real.log 33) / Real.log (1 / ε) := by
  haveI := tableMeasure_probability p hp hp1
  have hell : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hrec := scalarParameter_prefix_recovery_entropy (tableMeasure p) parent decode raw
    hε hε1.le hd hh ha hf hsign hdecode
  simp_rw [rawObservationSurprise_scalarGridTag]
  exact (normalized_surprise_same_parent_difference_le p hp hp1 parent _ _ hell).trans
    (div_le_div_of_nonneg_right (add_le_add hrec.1 hrec.2) hell.le)

theorem negatedScalar_prefix_surprise_difference_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → P) (raw : Ω → ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (d : ℝ) :
    (∑ ω, p ω * |rawObservationSurprise ε p parent (fun v => scalarDepthBin ε d (-raw v)) ω -
      rawObservationSurprise ε p parent (fun v => scalarDepthBin ε d (raw v)) ω|) ≤
      (2 * Real.log 3) / Real.log (1 / ε) := by
  haveI := tableMeasure_probability p hp hp1
  have hell : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  let R := fun ω (_ : Fin 1) => (2 : ℝ) ^ parameterDepthLevel ε d * raw ω
  have hrec := negatedGrid_recovery_entropy (tableMeasure p) parent R
  have hneg : (fun ω (j : Fin 1) => (⌊-R ω j⌋ : ℤ)) =
      (fun ω (_ : Fin 1) => scalarDepthBin ε d (-raw ω)) := by
    funext ω j
    simp only [R, scalarDepthBin, mul_neg]
  have hpos : (fun ω (j : Fin 1) => (⌊R ω j⌋ : ℤ)) =
      (fun ω (_ : Fin 1) => scalarDepthBin ε d (raw ω)) := rfl
  dsimp only at hrec
  rw [hneg, hpos] at hrec
  norm_num only [Nat.cast_ofNat, one_mul] at hrec
  simp_rw [rawObservationSurprise_scalarGridTag]
  have h := (normalized_surprise_same_parent_difference_le p hp hp1 parent _ _ hell).trans
    (div_le_div_of_nonneg_right (add_le_add hrec.1 hrec.2) hell.le)
  convert h using 1 <;> ring

/-- In particular, the normal parameter with its required MINUS sign
inherits the positive original-normal scalar profile. Sign reversal
has only a fixed ambiguity, including all dyadic boundary atoms. -/
theorem negative_scalarParameter_prefix_surprise_difference_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → P) (decode : P → ℤ) (raw : Ω → ℝ)
    {ε d fine h a : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hd : 0 ≤ d) (hh : 0 ≤ h) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hf : d + h ≤ fine)
    (hdecode : ∀ ω, decode (parent ω) = scalarDepthBin ε d (raw ω)) :
    (∑ ω, p ω * |rawObservationSurprise ε p parent
      (fun v => (⌊scalarPrefixBlockParameter ε d fine (-1) (raw v) / ε ^ (h * a)⌋ : ℤ)) ω -
      rawObservationSurprise ε p parent (fun v => scalarDepthBin ε (d + h * a) (raw v)) ω|) ≤
        (Real.log 5 + Real.log 33 + 2 * Real.log 3) / Real.log (1 / ε) := by
  have hs := scalarParameter_prefix_surprise_difference_le p hp hp1 parent decode raw
    hε hε1 hd hh ha hf (by norm_num : |(-1 : ℝ)| = 1) hdecode
  have hn := negatedScalar_prefix_surprise_difference_le p hp hp1 parent raw hε hε1 (d + h * a)
  simp only [neg_one_mul] at hs
  let f := fun ω => rawObservationSurprise ε p parent
    (fun v => (⌊scalarPrefixBlockParameter ε d fine (-1) (raw v) / ε ^ (h * a)⌋ : ℤ)) ω
  let g := fun ω => rawObservationSurprise ε p parent (fun v => scalarDepthBin ε (d + h * a) (-raw v)) ω
  let z := fun ω => rawObservationSurprise ε p parent (fun v => scalarDepthBin ε (d + h * a) (raw v)) ω
  calc
    _ ≤ ∑ ω, p ω * (|f ω - g ω| + |g ω - z ω|) :=
      sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (abs_sub_le (f ω) (g ω) (z ω)) (hp ω))
    _ = (∑ ω, p ω * |f ω - g ω|) + ∑ ω, p ω * |g ω - z ω| := by simp only [mul_add, sum_add_distrib]
    _ ≤ (Real.log 5 + Real.log 33) / Real.log (1 / ε) + (2 * Real.log 3) / Real.log (1 / ε) :=
      add_le_add hs hn
    _ = _ := by ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
