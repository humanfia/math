/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/OriginalFullLabelGrowth.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 09247aba8a53bc8a95d11450f9fefc0e4d1fc9f0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/OriginalFullLabelGrowth.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 15145930e5d939eca14954e20d72b27aa0c3a011.
Source: Submission/Obl/br3_transport_of_cap_bounds/OriginalFullLabelGrowth.lean. Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationEntropyProcessing
import Submission.Obl.br3_selected_profile_affine_block_laws.TimeProfile
import Submission.Obl.br3_selected_profile_affine_block_laws.LabelPrefixes

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] {n : ℕ}

/-- Revealing the full original label loses only the actual uncertainty
of its normal given the original particle and time. No prediction or
entropy certificate is assumed; its finite cost is displayed explicitly. -/
theorem originalFullLabel_entropy_growth_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → Fin n) (parent : Ω → P) (time normal : Ω → ℝ)
    {ε a b : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hab : a ≤ b)
    (hparent : Function.FactorsThrough parent (fun ω =>
      (particle ω, finiteGridTag (matchedLabelGrid ε 1 a time normal) ω))) :
    let fullA := finiteGridTag (matchedLabelGrid ε 1 a time normal)
    let fullB := finiteGridTag (matchedLabelGrid ε 1 b time normal)
    let timeA := finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ε a (time ω))
    let normalA := finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ε a (normal ω))
    finiteTimeProfile μ particle ε time b - finiteTimeProfile μ particle ε time a -
      conditional μ normalA (fun ω => (timeA ω, particle ω)) / Real.log (1 / ε) ≤
        conditional μ fullB (fun ω => (parent ω, fullA ω)) / Real.log (1 / ε) := by
  intro fullA fullB timeA normalA
  let timeB := finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ε b (time ω))
  let old := fun ω => (timeA ω, particle ω)
  let new := fun ω => (parent ω, fullA ω)
  have hfull : Function.FactorsThrough fullA (fun ω => (timeA ω, normalA ω)) := by
    intro ω ω' h
    apply Subtype.ext
    change matchedLabelGrid ε 1 a time normal ω = matchedLabelGrid ε 1 a time normal ω'
    funext j
    fin_cases j
    · have ht := congrFun (congrArg Subtype.val (congrArg Prod.fst h)) (0 : Fin 1)
      change scalarDepthBin ε a (time ω) = scalarDepthBin ε a (time ω') at ht
      exact ht
    · have hn := congrFun (congrArg Subtype.val (congrArg Prod.snd h)) (0 : Fin 1)
      change scalarDepthBin ε a (normal ω) = scalarDepthBin ε a (normal ω') at hn
      change scalarDepthBin ε (1 * a) (normal ω) = scalarDepthBin ε (1 * a) (normal ω')
      simpa only [one_mul] using hn
  have hnew : Function.FactorsThrough new (fun ω => (normalA ω, old ω)) := by
    intro ω ω' h
    have ht := congrArg (fun q => q.2.1) h
    have hn := congrArg Prod.fst h
    have hT := congrArg (fun q => q.2.2) h
    have hf := hfull (Prod.ext ht hn)
    exact Prod.ext (hparent (Prod.ext hT hf)) hf
  have hchild : Function.FactorsThrough timeB (fun ω => (fullB ω, new ω)) := by
    intro ω ω' h
    apply Subtype.ext
    funext j
    have ht := congrFun (congrArg Subtype.val (congrArg Prod.fst h)) (0 : Fin 2)
    change scalarDepthBin ε b (time ω) = scalarDepthBin ε b (time ω') at ht
    exact ht
  have hdata := conditional_le_of_factorsThrough μ timeB fullB new hchild
  have hcost := conditional_le_of_factorsThrough μ new normalA old hnew
  have hchange := conditional_change_parent_le μ timeB old new
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hineq : conditional μ timeB old - conditional μ normalA old ≤ conditional μ fullB new := by
    linarith only [hdata, hcost, hchange]
  rw [finiteTimeProfile_increment_eq_conditional μ particle hε hε1.le hab time, ← sub_div]
  exact div_le_div_of_nonneg_right hineq (Real.log_pos ((one_lt_div hε).mpr hε1)).le

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
