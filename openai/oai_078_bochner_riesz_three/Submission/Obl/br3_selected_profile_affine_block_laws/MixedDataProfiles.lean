/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MixedDataProfiles.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MixedDataProfiles.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/MixedDataProfiles.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DataProfiles
import Submission.Obl.br3_selected_profile_affine_block_laws.MixedInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

section

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- Coarsening any collection of coordinates is deterministic. This also
covers refining the two grouped middle coordinates together. -/
lemma dataDepthGrid_monotone_factors {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L L' : Fin d → ℝ) (hL : ∀ k, L k ≤ L' k)
    (data : Ω → Fin d → ℝ) :
    Function.FactorsThrough (finiteGridTag (dataDepthGrid ρ L data))
      (finiteGridTag (dataDepthGrid ρ L' data)) := by
  intro ω ω' h
  have hg := congrArg Subtype.val h
  change dataDepthGrid ρ L' data ω = dataDepthGrid ρ L' data ω' at hg
  apply Subtype.ext
  funext k
  exact scalarDepthBin_nesting hρ hρ1 (hL k) (congrFun hg k)

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- Coarsening one data coordinate is deterministic on the actual grid
alphabets, even though those alphabets depend on the depths. -/
lemma dataDepthGrid_coarsening_factors {d : ℕ} {ρ b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : Fin d → ℝ) (i : Fin d) (hb : L i ≤ b)
    (data : Ω → Fin d → ℝ) :
    Function.FactorsThrough (finiteGridTag (dataDepthGrid ρ L data))
      (finiteGridTag (dataDepthGrid ρ (Function.update L i b) data)) := by
  intro ω ω' h
  apply Subtype.ext
  have hg := congrArg Subtype.val h
  change dataDepthGrid ρ (Function.update L i b) data ω =
    dataDepthGrid ρ (Function.update L i b) data ω' at hg
  change dataDepthGrid ρ L data ω = dataDepthGrid ρ L data ω'
  rw [dataDepthGrid_coordinate_quotient hρ hρ1 L i hb data ω,
    dataDepthGrid_coordinate_quotient hρ hρ1 L i hb data ω', hg]

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- Two singly refined coordinate grids determine the jointly refined
grid exactly. No approximation of cells or exceptional set is needed. -/
lemma dataDepthGrid_join_factors {d : ℕ} (ρ : ℝ) (L : Fin d → ℝ)
    (i j : Fin d) (b c : ℝ) (data : Ω → Fin d → ℝ) :
    Function.FactorsThrough
      (finiteGridTag (dataDepthGrid ρ (Function.update (Function.update L i b) j c) data))
      (fun ω => (finiteGridTag (dataDepthGrid ρ (Function.update L i b) data) ω,
        finiteGridTag (dataDepthGrid ρ (Function.update L j c) data) ω)) := by
  intro ω ω' h
  obtain ⟨hi, hj⟩ := Prod.mk.inj h
  have hi' := congrArg Subtype.val hi
  have hj' := congrArg Subtype.val hj
  change dataDepthGrid ρ (Function.update L i b) data ω =
    dataDepthGrid ρ (Function.update L i b) data ω' at hi'
  change dataDepthGrid ρ (Function.update L j c) data ω =
    dataDepthGrid ρ (Function.update L j c) data ω' at hj'
  apply Subtype.ext
  change dataDepthGrid ρ (Function.update (Function.update L i b) j c) data ω =
    dataDepthGrid ρ (Function.update (Function.update L i b) j c) data ω'
  funext k
  by_cases hkj : k = j
  · subst k
    simpa [dataDepthGrid] using congrFun hj' j
  · simpa [dataDepthGrid, hkj] using congrFun hi' k

/-- Actual finite depth profiles have the data/data mixed sign whenever
the data are determined by the particle and fixed labels. There is no
cardinality assumption on the particle or label alphabet. -/
lemma dataDepthGrid_information_mixed_nonpos (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ b c : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : Fin d → ℝ)
    (i j : Fin d) (hb : L i ≤ b) (hc : L j ≤ c) (data : Ω → Fin d → ℝ)
    (hdata : Function.FactorsThrough data (fun ω => (particle ω, Z ω))) :
    gridInformation μ particle Z
        (dataDepthGrid ρ (Function.update (Function.update L i b) j c) data) -
      gridInformation μ particle Z (dataDepthGrid ρ (Function.update L i b) data) -
      gridInformation μ particle Z (dataDepthGrid ρ (Function.update L j c) data) +
      gridInformation μ particle Z (dataDepthGrid ρ L data) ≤ 0 := by
  apply mixed_information_le_of_factorsThrough μ particle Z
    (finiteGridTag (dataDepthGrid ρ L data))
    (finiteGridTag (dataDepthGrid ρ (Function.update L i b) data))
    (finiteGridTag (dataDepthGrid ρ (Function.update L j c) data))
    (finiteGridTag (dataDepthGrid ρ (Function.update (Function.update L i b) j c) data))
    (dataDepthGrid_coarsening_factors hρ hρ1 L i hb data)
    (dataDepthGrid_coarsening_factors hρ hρ1 L j hc data)
    (dataDepthGrid_join_factors ρ L i j b c data)
  intro ω ω' h
  obtain ⟨hp, hrest⟩ := Prod.mk.inj h
  obtain ⟨_, hZ⟩ := Prod.mk.inj hrest
  apply Subtype.ext
  exact congrArg (fun q => fun k => scalarDepthBin ρ ((Function.update L i b) k) (q k))
    (hdata (Prod.ext hp hZ))

/-- Normalizing by log(1/rho) preserves the mixed rectangle sign. -/
lemma finiteDataDepthProfile_mixed_nonpos (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ b c : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : Fin d → ℝ)
    (i j : Fin d) (hb : L i ≤ b) (hc : L j ≤ c) (data : Ω → Fin d → ℝ)
    (hdata : Function.FactorsThrough data (fun ω => (particle ω, Z ω))) :
    finiteDataDepthProfile μ particle Z ρ data (Function.update (Function.update L i b) j c) -
      finiteDataDepthProfile μ particle Z ρ data (Function.update L i b) -
      finiteDataDepthProfile μ particle Z ρ data (Function.update L j c) +
      finiteDataDepthProfile μ particle Z ρ data L ≤ 0 := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have h := dataDepthGrid_information_mixed_nonpos μ particle Z hρ hρ1.le L i j hb hc data hdata
  simpa only [finiteDataDepthProfile, ← sub_div, ← add_div] using
    div_nonpos_of_nonpos_of_nonneg h hℓ.le

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- Two depth observations determine their coordinatewise common refinement,
even when each refines several coordinates at once. -/
lemma dataDepthGrid_max_factors {d : ℕ} (ρ : ℝ) (L M : Fin d → ℝ)
    (data : Ω → Fin d → ℝ) :
    Function.FactorsThrough
      (finiteGridTag (dataDepthGrid ρ (fun k => max (L k) (M k)) data))
      (fun ω => (finiteGridTag (dataDepthGrid ρ L data) ω,
        finiteGridTag (dataDepthGrid ρ M data) ω)) := by
  intro ω ω' h
  obtain ⟨hL, hM⟩ := Prod.mk.inj h
  have hL' := congrArg Subtype.val hL
  have hM' := congrArg Subtype.val hM
  apply Subtype.ext
  funext k
  by_cases hLM : L k ≤ M k
  · simpa only [finiteGridTag, dataDepthGrid, max_eq_right hLM] using congrFun hM' k
  · simpa only [finiteGridTag, dataDepthGrid, max_eq_left (le_of_not_ge hLM)] using
      congrFun hL' k

/-- Submodularity on the entire depth lattice. It includes mixed signs
for grouped data, such as the joint middle coordinate at aspect one. -/
lemma dataDepthGrid_information_submodular (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L M : Fin d → ℝ) (data : Ω → Fin d → ℝ)
    (hdata : Function.FactorsThrough data (fun ω => (particle ω, Z ω))) :
    gridInformation μ particle Z (dataDepthGrid ρ (fun k => max (L k) (M k)) data) -
      gridInformation μ particle Z (dataDepthGrid ρ L data) -
      gridInformation μ particle Z (dataDepthGrid ρ M data) +
      gridInformation μ particle Z (dataDepthGrid ρ (fun k => min (L k) (M k)) data) ≤ 0 := by
  apply mixed_information_le_of_factorsThrough μ particle Z
    (finiteGridTag (dataDepthGrid ρ (fun k => min (L k) (M k)) data))
    (finiteGridTag (dataDepthGrid ρ L data)) (finiteGridTag (dataDepthGrid ρ M data))
    (finiteGridTag (dataDepthGrid ρ (fun k => max (L k) (M k)) data))
    (dataDepthGrid_monotone_factors hρ hρ1 _ L (fun _ => min_le_left _ _) data)
    (dataDepthGrid_monotone_factors hρ hρ1 _ M (fun _ => min_le_right _ _) data)
    (dataDepthGrid_max_factors ρ L M data)
  intro ω ω' h
  obtain ⟨hp, hrest⟩ := Prod.mk.inj h
  obtain ⟨_, hZ⟩ := Prod.mk.inj hrest
  apply Subtype.ext
  exact congrArg (fun q => fun k => scalarDepthBin ρ (L k) (q k)) (hdata (Prod.ext hp hZ))

lemma finiteDataDepthProfile_submodular (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (L M : Fin d → ℝ) (data : Ω → Fin d → ℝ)
    (hdata : Function.FactorsThrough data (fun ω => (particle ω, Z ω))) :
    finiteDataDepthProfile μ particle Z ρ data (fun k => max (L k) (M k)) -
      finiteDataDepthProfile μ particle Z ρ data L -
      finiteDataDepthProfile μ particle Z ρ data M +
      finiteDataDepthProfile μ particle Z ρ data (fun k => min (L k) (M k)) ≤ 0 := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have h := dataDepthGrid_information_submodular μ particle Z hρ hρ1.le L M data hdata
  simpa only [finiteDataDepthProfile, ← sub_div, ← add_div] using
    div_nonpos_of_nonpos_of_nonneg h hℓ.le

end

end Submission.Obl.br3_selected_profile_affine_block_laws
