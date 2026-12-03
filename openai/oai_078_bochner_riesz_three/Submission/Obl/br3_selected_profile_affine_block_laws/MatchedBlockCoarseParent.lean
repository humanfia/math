/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockCoarseParent.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 09247aba8a53bc8a95d11450f9fefc0e4d1fc9f0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedBlockCoarseParent.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 15145930e5d939eca14954e20d72b27aa0c3a011.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockCoarseParent.lean. Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedPrefixData

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open scoped Classical

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

/-- The ACTUAL original coarse data-label parent is determined by the
original particle and any finer original full time-normal label. This
uses exact determinism only, without a particle-entropy estimate. -/
theorem matchedBlock_coarse_parent_factors
    (particle : Ω → Fin n) (V A : Fin n → ℂ) (time normal : Ω → ℝ)
    {ε m v u : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hvu : v ≤ u)
    (L : Fin 4 → ℝ) :
    let data0 := matchedPrefixData ε m v time normal (V ∘ particle) (A ∘ particle)
    let base := finiteGridTag (dataDepthGrid ε L data0)
    let label := finiteGridTag (matchedLabelGrid ε m v time normal)
    Function.FactorsThrough (fun ω => (base ω, label ω))
      (fun ω => (particle ω, finiteGridTag (matchedLabelGrid ε m u time normal) ω)) := by
  intro data0 base label
  have hl := matchedLabelGrid_factors hε hε1 hm hvu time normal
  have hd := matchedPrefixData_factors ε m v particle V A time normal
  intro ω ω' h
  have hT := congrArg Prod.fst h
  have hlabel := hl (congrArg Prod.snd h)
  have hdata := hd (Prod.ext hT hlabel)
  apply Prod.ext _ hlabel
  apply Subtype.ext
  change dataDepthGrid ε L data0 ω = dataDepthGrid ε L data0 ω'
  funext j
  change scalarDepthBin ε (L j) (data0 ω j) = scalarDepthBin ε (L j) (data0 ω' j)
  exact congrArg (scalarDepthBin ε (L j)) (congrFun hdata j)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
