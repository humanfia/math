/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockParameterPrefixes.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1f58462985d4b9d2b58c676ecedd552b60e057fd.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockParameterPrefixes.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarParameterSurprise
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockCoordinates

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open scoped Classical

noncomputable def matchedBlockParameterLabelValues (ε m v w : ℝ) (label : Fin 2 → ℤ) : Fin 2 → ℝ :=
  ![matchedPrefixTimeStep ε v w label / (4 * ε ^ v),
    matchedPrefixSlopeStep ε m v w label / (4 * ε ^ (m * v))]

noncomputable def matchedBlockParameterValues {Ω : Type*} (ε m v w : ℝ)
    (time normal : Ω → ℝ) (ω : Ω) : Fin 2 → ℝ :=
  matchedBlockParameterLabelValues ε m v w (matchedLabelGrid ε m w time normal ω)

lemma matchedBlockParameterValues_time_eq {Ω : Type*} {ε v w : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hvw : v ≤ w) (m : ℝ)
    (time normal : Ω → ℝ) (ω : Ω) :
    matchedBlockParameterValues ε m v w time normal ω 0 = scalarPrefixBlockParameter ε v w 1 (time ω) := by
  change matchedPrefixTimeStep ε v w (matchedLabelGrid ε m w time normal ω) / (4 * ε ^ v) = _
  simp only [matchedPrefixTimeStep, matchedLabelTime_grid,
    scalarDepthRepresentative_nested hε hε1 hvw, scalarPrefixBlockParameter, one_mul]

lemma matchedBlockParameterValues_normal_eq {Ω : Type*} {ε m v w : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (ω : Ω) :
    matchedBlockParameterValues ε m v w time normal ω 1 = scalarPrefixBlockParameter ε (m * v) (m * w) (-1) (normal ω) := by
  change matchedPrefixSlopeStep ε m v w (matchedLabelGrid ε m w time normal ω) / (4 * ε ^ (m * v)) = _
  simp only [matchedPrefixSlopeStep, matchedLabelSlope_grid,
    scalarDepthRepresentative_nested hε hε1 (mul_le_mul_of_nonneg_left hvw hm), scalarPrefixBlockParameter]
  ring

lemma matchedBlockParameterValues_bound {Ω : Type*} {ε m v w : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hv : 0 ≤ v) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (ω : Ω) :
    ∀ j, |matchedBlockParameterValues ε m v w time normal ω j| ≤ 1 / 4 := by
  obtain ⟨hc, hr⟩ := matchedBlockLabel_bounds hε hε1 hm hv hvw time normal ω
  intro j
  fin_cases j
  · exact hc
  · exact hr

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- The actual normalized time parameter's raw prefix surprises are
those of the original scalar time at depth v+h*a, up to O(1)/ell. -/
theorem matchedBlock_time_parameter_surprise_difference_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → P) (decode : P → Fin 2 → ℤ) (time normal : Ω → ℝ)
    {ε m v w h a : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hv : 0 ≤ v) (hh : 0 ≤ h) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hadvance : v + h ≤ w)
    (hdecode : ∀ ω, decode (parent ω) = matchedLabelGrid ε m v time normal ω) :
    (∑ ω, p ω * |rawObservationSurprise ε p parent
      (fun z => (⌊matchedBlockParameterValues ε m v w time normal z 0 / ε ^ (h * a)⌋ : ℤ)) ω -
      rawObservationSurprise ε p parent (fun z => scalarDepthBin ε (v + h * a) (time z)) ω|) ≤
        (Real.log 5 + Real.log 33) / Real.log (1 / ε) := by
  have hvw : v ≤ w := (le_add_of_nonneg_right hh).trans hadvance
  have hs := scalarParameter_prefix_surprise_difference_le p hp hp1 parent (fun q => decode q 0) time
    hε hε1 hv hh ha hadvance (by norm_num : |(1 : ℝ)| = 1)
    (fun ω => congrFun (hdecode ω) 0)
  simpa only [matchedBlockParameterValues_time_eq hε hε1.le hvw, one_mul] using hs

/-- The actual normal parameter includes its geometric minus sign. Its
prefix surprises still inherit the POSITIVE original normal profile at
depth m*v+h*a, with a fixed boundary-ambiguity cost. -/
theorem matchedBlock_normal_parameter_surprise_difference_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → P) (decode : P → Fin 2 → ℤ) (time normal : Ω → ℝ)
    {ε m v w h a : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 ≤ m)
    (hv : 0 ≤ v) (hh : 0 ≤ h) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hvw : v ≤ w)
    (hadvance : m * v + h ≤ m * w)
    (hdecode : ∀ ω, decode (parent ω) = matchedLabelGrid ε m v time normal ω) :
    (∑ ω, p ω * |rawObservationSurprise ε p parent
      (fun z => (⌊matchedBlockParameterValues ε m v w time normal z 1 / ε ^ (h * a)⌋ : ℤ)) ω -
      rawObservationSurprise ε p parent (fun z => scalarDepthBin ε (m * v + h * a) (normal z)) ω|) ≤
        (Real.log 5 + Real.log 33 + 2 * Real.log 3) / Real.log (1 / ε) := by
  have hs := negative_scalarParameter_prefix_surprise_difference_le p hp hp1 parent
    (fun q => decode q 1) normal hε hε1 (mul_nonneg hm hv) hh ha hadvance
    (fun ω => congrFun (hdecode ω) 1)
  simpa only [matchedBlockParameterValues_normal_eq hε hε1.le hm hvw] using hs

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
