/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/TiedParameterGrowth.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 09247aba8a53bc8a95d11450f9fefc0e4d1fc9f0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/TiedParameterGrowth.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 15145930e5d939eca14954e20d72b27aa0c3a011.
Source: Submission/Obl/br3_transport_of_cap_bounds/TiedParameterGrowth.lean. Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.TiedParameterSurprise
import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalSurpriseMean
import Submission.Obl.br3_selected_profile_affine_block_laws.OriginalFullLabelGrowth
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockCoarseParent

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] {n : ℕ}

/-- Joint block-parameter entropy grows at least as fast as the original
conditional time profile. The only finite errors are the ACTUAL original
normal uncertainty and the uniform prefix-recovery cost. -/
theorem tiedParameter_entropy_growth_lower
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → Fin n) (parent : Ω → P) (decode : P → Fin 2 → ℤ) (time normal : Ω → ℝ)
    {ε v w h a b : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hadvance : v + h ≤ w)
    (hdecode : ∀ ω, decode (parent ω) = matchedLabelGrid ε 1 v time normal ω)
    (hparent : Function.FactorsThrough parent (fun ω => (particle ω,
      finiteGridTag (matchedLabelGrid ε 1 (v + h * a) time normal) ω))) :
    let μ := tableMeasure p
    let value := matchedBlockParameterValues ε 1 v w time normal
    let theta := fun d => finiteGridTag
      (matchedLabelGrid (ε ^ h) 1 d (fun ω => value ω 0) (fun ω => value ω 1))
    let timeA := finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ε (v + h * a) (time ω))
    let normalA := finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ε (v + h * a) (normal ω))
    finiteTimeProfile μ particle ε time (v + h * b) - finiteTimeProfile μ particle ε time (v + h * a) -
      conditional μ normalA (fun ω => (timeA ω, particle ω)) / Real.log (1 / ε) -
      (4 * (Real.log 7 + Real.log 49 + 2 * Real.log 3)) / Real.log (1 / ε) ≤
        conditional μ (theta b) (fun ω => (parent ω, theta a ω)) / Real.log (1 / ε) := by
  intro μ value theta timeA normalA
  haveI := tableMeasure_probability p hp hp1
  let original := fun d => finiteGridTag (matchedLabelGrid ε 1 (v + h * d) time normal)
  have hmean := conditional_entropy_difference_le_mean_surprise_difference p hp hp1
    (fun ω => (parent ω, theta a ω)) (theta b)
    (fun ω => (parent ω, original a ω)) (original b) ε
  have hscore := tiedParameter_conditional_surprise_difference_le p hp hp1 parent decode time normal
    hε hε1 hv hh ha hb hab hadvance hdecode
  have hcompare := abs_le.mp (hmean.trans hscore)
  have hfull := originalFullLabel_entropy_growth_lower μ particle parent time normal hε hε1
    (by nlinarith only [hh, hab] : v + h * a ≤ v + h * b) hparent
  linarith only [hfull, hcompare.1]

/-- The previous growth inequality with the ACTUAL original coarse
data-label parent. Both its decoding and particle/full-label determinism
are proved internally from the matched frame definitions. -/
theorem matchedBlock_tied_parameter_entropy_growth_lower
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) (time normal : Ω → ℝ)
    {ε i v w h a b : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) (hadvance : v + h ≤ w) :
    let μ := tableMeasure p
    let base := finiteGridTag (dataDepthGrid ε (matchedApertureDepths 1 i v)
      (matchedPrefixData ε 1 v time normal (V ∘ particle) (A ∘ particle)))
    let label := finiteGridTag (matchedLabelGrid ε 1 v time normal)
    let value := matchedBlockParameterValues ε 1 v w time normal
    let theta := fun d => finiteGridTag
      (matchedLabelGrid (ε ^ h) 1 d (fun ω => value ω 0) (fun ω => value ω 1))
    let timeA := finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ε (v + h * a) (time ω))
    let normalA := finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ε (v + h * a) (normal ω))
    finiteTimeProfile μ particle ε time (v + h * b) - finiteTimeProfile μ particle ε time (v + h * a) -
      conditional μ normalA (fun ω => (timeA ω, particle ω)) / Real.log (1 / ε) -
      (4 * (Real.log 7 + Real.log 49 + 2 * Real.log 3)) / Real.log (1 / ε) ≤
        conditional μ (theta b) (fun ω => ((base ω, label ω), theta a ω)) / Real.log (1 / ε) := by
  intro μ base label value theta timeA normalA
  exact tiedParameter_entropy_growth_lower p hp hp1 particle (fun ω => (base ω, label ω))
    (fun q => q.2.val) time normal hε hε1 hv hh ha hb hab hadvance (fun _ => rfl)
    (matchedBlock_coarse_parent_factors particle V A time normal hε hε1.le (by norm_num : (0 : ℝ) ≤ 1)
      (le_add_of_nonneg_right (mul_nonneg hh ha.1)) (matchedApertureDepths 1 i v))

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
