/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/TiedParameterSurprise.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 09247aba8a53bc8a95d11450f9fefc0e4d1fc9f0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/TiedParameterSurprise.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 15145930e5d939eca14954e20d72b27aa0c3a011.
Source: Submission/Obl/br3_transport_of_cap_bounds/TiedParameterSurprise.lean. Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.TiedParameterRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.NestedSurpriseComparison

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization.FiniteObservations (surprise)
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- The ORIGINAL sampled conditional surprise of Theta_b given E,Theta_a
is the original full time-normal prefix surprise at clocks v+h*a,v+h*b,
up to a uniform O(1)/ell error. Both prefixes use the SAME dyadic clock;
the actual original coarse parent E is kept throughout. -/
theorem tiedParameter_conditional_surprise_difference_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → P) (decode : P → Fin 2 → ℤ) (time normal : Ω → ℝ)
    {ε v w h a b : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hadvance : v + h ≤ w)
    (hdecode : ∀ ω, decode (parent ω) = matchedLabelGrid ε 1 v time normal ω) :
    let value := matchedBlockParameterValues ε 1 v w time normal
    let theta := fun d => finiteGridTag
      (matchedLabelGrid (ε ^ h) 1 d (fun ω => value ω 0) (fun ω => value ω 1))
    let original := fun d => finiteGridTag (matchedLabelGrid ε 1 (v + h * d) time normal)
    (∑ ω, p ω * |surprise ε p (fun z => (parent z, theta a z)) (theta b) ω -
      surprise ε p (fun z => (parent z, original a z)) (original b) ω|) ≤
        (4 * (Real.log 7 + Real.log 49 + 2 * Real.log 3)) / Real.log (1 / ε) := by
  intro value theta original
  haveI := tableMeasure_probability p hp hp1
  let μ := tableMeasure p
  have hell : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hρ : 0 < ε ^ h := Real.rpow_pos_of_pos hε _
  have hρ1 : ε ^ h ≤ 1 := Real.rpow_le_one hε.le hε1.le hh
  have hθ : Function.FactorsThrough (theta a) (theta b) := matchedLabelGrid_factors
    hρ hρ1 (by norm_num : (0 : ℝ) ≤ 1) hab (fun ω => value ω 0) (fun ω => value ω 1)
  have ho : Function.FactorsThrough (original a) (original b) := matchedLabelGrid_factors
    hε hε1.le (by norm_num : (0 : ℝ) ≤ 1)
    (by nlinarith only [hh, hab] : v + h * a ≤ v + h * b) time normal
  have hrec (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
      conditional μ (fun ω => (parent ω, theta d ω)) (fun ω => (parent ω, original d ω)) ≤
          2 * (Real.log 7 + Real.log 3) ∧
        conditional μ (fun ω => (parent ω, original d ω)) (fun ω => (parent ω, theta d ω)) ≤
          2 * (Real.log 49 + Real.log 3) :=
    tiedParameter_prefix_recovery_entropy μ parent decode time normal hε hε1.le hv hh hd hadvance hdecode
  have hnum :
      conditional μ (fun ω => (parent ω, theta b ω)) (fun ω => (parent ω, original b ω)) +
        conditional μ (fun ω => (parent ω, original b ω)) (fun ω => (parent ω, theta b ω)) +
        (conditional μ (fun ω => (parent ω, theta a ω)) (fun ω => (parent ω, original a ω)) +
          conditional μ (fun ω => (parent ω, original a ω)) (fun ω => (parent ω, theta a ω))) ≤
        4 * (Real.log 7 + Real.log 49 + 2 * Real.log 3) := by
    linarith only [(hrec b hb).1, (hrec b hb).2, (hrec a ha).1, (hrec a ha).2]
  have hnum' := hnum
  simp only [μ, conditional_tableMeasure_eq_obs p hp hp1] at hnum'
  have hbound := normalized_nested_surprise_mean_difference_le p hp parent (theta a) (theta b)
    (original a) (original b) hθ ho hell
  simp only [obsConditional_canonical] at hbound hnum'
  exact hbound.trans (div_le_div_of_nonneg_right hnum' hell.le)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
