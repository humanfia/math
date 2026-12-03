/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DataProfiles.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/DataProfiles.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/DataProfiles.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarPrefixes
import Submission.Obl.br3_selected_profile_affine_block_laws.GridConditional

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory
open scoped Classical

/-- Coarsen one integer coordinate and retain every other observation. -/
def coordinateQuotient {d : ℕ} (i : Fin d) (N : ℕ) (q : Fin d → ℤ) : Fin d → ℤ :=
  fun k => if k = i then q k / (N : ℤ) else q k

lemma coordinateQuotient_fiber_card_le {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → Fin d → ℤ) (i : Fin d) (N : ℕ) (hN : 0 < N)
    (hcomp : ∀ ω ∈ E, g ω = coordinateQuotient i N (f ω)) (q : Fin d → ℤ) :
    ((E.filter (fun ω => g ω = q)).image f).card ≤ N := by
  let F := (E.filter (fun ω => g ω = q)).image f
  have hpoint : ∀ z ∈ F, z i ∈ Finset.Ico ((N : ℤ) * q i) ((N : ℤ) * q i + N) := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hωE, hωq⟩ := Finset.mem_filter.mp hω
    have hdiv : f ω i / (N : ℤ) = q i := by
      have hh := congrFun (hcomp ω hωE) i
      simp only [coordinateQuotient, ite_true] at hh
      exact hh.symm.trans (congrFun hωq i)
    have hNz : 0 < (N : ℤ) := by exact_mod_cast hN
    have hlo := Int.ediv_mul_le (f ω i) hNz.ne'
    have hhi := Int.emod_lt_of_pos (f ω i) hNz
    have hsum := Int.emod_add_mul_ediv (f ω i) (N : ℤ)
    rw [hdiv] at hlo hsum
    exact Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩
  have hinj : Set.InjOn (fun z : Fin d → ℤ => z i) F := by
    intro a ha b hb hab
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨ω', hω', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hωE, hωq⟩ := Finset.mem_filter.mp hω
    obtain ⟨hω'E, hω'q⟩ := Finset.mem_filter.mp hω'
    funext k
    by_cases hki : k = i
    · simpa only [hki] using hab
    · have h1 := congrFun (hcomp ω hωE) k
      have h2 := congrFun (hcomp ω' hω'E) k
      simp only [coordinateQuotient, ite_eq_right hki] at h1 h2
      exact h1.symm.trans ((congrFun hωq k).trans ((congrFun hω'q k).symm.trans h2))
  have hsub : F.image (fun z => z i) ⊆ Finset.Ico ((N : ℤ) * q i) ((N : ℤ) * q i + N) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hpoint a ha
  calc
    _ = (F.image (fun z => z i)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico ((N : ℤ) * q i) ((N : ℤ) * q i + N)).card := Finset.card_le_card hsub
    _ = N := by simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

lemma coordinateQuotient_coarse_fiber_card_le_one {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → Fin d → ℤ) (i : Fin d) (N : ℕ)
    (hcomp : ∀ ω ∈ E, g ω = coordinateQuotient i N (f ω)) (q : Fin d → ℤ) :
    ((E.filter (fun ω => f ω = q)).image g).card ≤ 1 := by
  have hsub : (E.filter (fun ω => f ω = q)).image g ⊆ {coordinateQuotient i N q} := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hωE, hωq⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_singleton.mpr ((hcomp ω hωE).trans (congrArg (coordinateQuotient i N) hωq))
  simpa only [Finset.card_singleton] using Finset.card_le_card hsub

/-- The concrete finite data-grid observation at an arbitrary depth tuple. -/
noncomputable def dataDepthGrid {Ω : Type*} {d : ℕ} (ρ : ℝ) (L : Fin d → ℝ)
    (data : Ω → Fin d → ℝ) (ω : Ω) : Fin d → ℤ :=
  fun k => scalarDepthBin ρ (L k) (data ω k)

lemma dataDepthGrid_coordinate_quotient {Ω : Type*} {d : ℕ} {ρ b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : Fin d → ℝ) (i : Fin d) (hb : L i ≤ b)
    (data : Ω → Fin d → ℝ) (ω : Ω) :
    dataDepthGrid ρ L data ω = coordinateQuotient i
      (2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ (L i)))
      (dataDepthGrid ρ (Function.update L i b) data ω) := by
  funext k
  by_cases hki : k = i
  · subst k
    simpa [dataDepthGrid, coordinateQuotient] using
      (scalarDepthBin_div hρ hρ1 hb (data ω i)).symm
  · simp [dataDepthGrid, coordinateQuotient, hki]

section Information

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

lemma gridInformation_difference_le_gridConditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d e : ℕ}
    (f : Ω → Fin d → ℤ) (g : Ω → Fin e → ℤ) :
    gridInformation μ particle Z f - gridInformation μ particle Z g ≤ gridConditional μ f g := by
  have hh := Submission.Lib.BR3PacketFinite.Information.information_comparison μ
    (Measurable.of_discrete : Measurable particle)
    (Measurable.of_discrete : Measurable (finiteGridTag f))
    (Measurable.of_discrete : Measurable (finiteGridTag g))
    (Measurable.of_discrete : Measurable Z)
  have hm := Submission.Lib.BR3PacketFinite.Information.conditional_monotone μ
    (Measurable.of_discrete : Measurable (finiteGridTag f))
    (Measurable.of_discrete : Measurable Z)
    (Measurable.of_discrete : Measurable (finiteGridTag g))
  have hs := Submission.Lib.BR3PacketFinite.Information.conditional_comp_injective μ
    (Measurable.of_discrete : Measurable (finiteGridTag f))
    (Measurable.of_discrete : Measurable (fun ω => (finiteGridTag g ω, Z ω)))
    Prod.swap Prod.swap_injective
  change Submission.Lib.BR3PacketFinite.Information.conditional μ (finiteGridTag f)
    (fun ω => (Z ω, finiteGridTag g ω)) =
    Submission.Lib.BR3PacketFinite.Information.conditional μ (finiteGridTag f)
      (fun ω => (finiteGridTag g ω, Z ω)) at hs
  rw [hs] at hm
  exact hh.trans hm

lemma dataDepthGrid_information_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : Fin d → ℝ) (i : Fin d) (hb : L i ≤ b)
    (data : Ω → Fin d → ℝ) :
    0 ≤ gridInformation μ particle Z (dataDepthGrid ρ (Function.update L i b) data) -
      gridInformation μ particle Z (dataDepthGrid ρ L data) ∧
    gridInformation μ particle Z (dataDepthGrid ρ (Function.update L i b) data) -
      gridInformation μ particle Z (dataDepthGrid ρ L data) ≤
      (b - L i) * Real.log (1 / ρ) + Real.log 2 := by
  let f := dataDepthGrid ρ (Function.update L i b) data
  let g := dataDepthGrid ρ L data
  let N : ℕ := 2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ (L i))
  have hcomp : ∀ ω, g ω = coordinateQuotient i N (f ω) :=
    dataDepthGrid_coordinate_quotient hρ hρ1 L i hb data
  have hupper : gridConditional μ f g ≤ Real.log (N : ℝ) := by
    apply gridConditional_le_log_of_fiber_card μ f g N
    intro q
    exact coordinateQuotient_fiber_card_le Finset.univ f g i N (by dsimp [N]; positivity)
      (fun ω _ => hcomp ω) q.val
  have hlower : gridConditional μ g f ≤ 0 := by
    have hh := gridConditional_le_log_of_fiber_card μ g f 1 (fun q =>
      coordinateQuotient_coarse_fiber_card_le_one Finset.univ f g i N
        (fun ω _ => hcomp ω) q.val)
    simpa only [Nat.cast_one, Real.log_one] using hh
  constructor
  · have hh := (gridInformation_difference_le_gridConditional μ particle Z g f).trans hlower
    linarith
  · exact ((gridInformation_difference_le_gridConditional μ particle Z f g).trans hupper).trans
      (scalarDepthBin_log_capacity hρ hρ1 hb)

/-- Normalized concrete data information has coordinate capacities one, with
one vanishing dyadic error and no bound on the exact particle alphabet. -/
noncomputable def finiteDataDepthProfile (μ : Measure Ω) (particle : Ω → I) (Z : Ω → J)
    {d : ℕ} (ρ : ℝ) (data : Ω → Fin d → ℝ) (L : Fin d → ℝ) : ℝ :=
  gridInformation μ particle Z (dataDepthGrid ρ L data) / Real.log (1 / ρ)

lemma finiteDataDepthProfile_coordinate_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : Fin d → ℝ) (i : Fin d) (hb : L i ≤ b)
    (data : Ω → Fin d → ℝ) :
    0 ≤ finiteDataDepthProfile μ particle Z ρ data (Function.update L i b) -
      finiteDataDepthProfile μ particle Z ρ data L ∧
    finiteDataDepthProfile μ particle Z ρ data (Function.update L i b) -
      finiteDataDepthProfile μ particle Z ρ data L ≤
      b - L i + Real.log 2 / Real.log (1 / ρ) := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hh := dataDepthGrid_information_increment μ particle Z hρ hρ1.le L i hb data
  simp only [finiteDataDepthProfile, ← sub_div]
  constructor
  · exact div_nonneg hh.1 hℓ.le
  · apply (div_le_iff₀ hℓ).mpr
    calc
      _ ≤ (b - L i) * Real.log (1 / ρ) + Real.log 2 := hh.2
      _ = _ := by field_simp

/-- The full observation keeps the coarse label as well as the data grid. -/
noncomputable def finiteObservationDepthProfile (μ : Measure Ω)
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} (ρ : ℝ)
    (data : Ω → Fin d → ℝ) (L : Fin d → ℝ) : ℝ :=
  Submission.Lib.BR3PacketFinite.Information.mutualInformation μ particle
    (fun ω => (finiteGridTag (dataDepthGrid ρ L data) ω, Z ω)) / Real.log (1 / ρ)

/-- At fixed labels the full profile and its conditional data part differ
by exactly the particle information of the labels. -/
lemma finiteObservationDepthProfile_eq (μ : Measure Ω)
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} (ρ : ℝ)
    (data : Ω → Fin d → ℝ) (L : Fin d → ℝ) :
    finiteObservationDepthProfile μ particle Z ρ data L =
      finiteDataDepthProfile μ particle Z ρ data L +
        Submission.Lib.BR3PacketFinite.Information.mutualInformation μ particle Z /
          Real.log (1 / ρ) := by
  unfold finiteObservationDepthProfile finiteDataDepthProfile gridInformation
    Submission.Lib.BR3PacketFinite.Information.mutualInformation
    Submission.Lib.BR3PacketFinite.Information.information
  ring

lemma finiteObservationDepthProfile_coordinate_increment (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : Fin d → ℝ) (i : Fin d) (hb : L i ≤ b)
    (data : Ω → Fin d → ℝ) :
    0 ≤ finiteObservationDepthProfile μ particle Z ρ data (Function.update L i b) -
      finiteObservationDepthProfile μ particle Z ρ data L ∧
    finiteObservationDepthProfile μ particle Z ρ data (Function.update L i b) -
      finiteObservationDepthProfile μ particle Z ρ data L ≤
      b - L i + Real.log 2 / Real.log (1 / ρ) := by
  simp only [finiteObservationDepthProfile_eq, add_sub_add_right_eq_sub]
  exact finiteDataDepthProfile_coordinate_increment μ particle Z hρ hρ1 L i hb data

end Information

end Submission.Obl.br3_selected_profile_affine_block_laws
