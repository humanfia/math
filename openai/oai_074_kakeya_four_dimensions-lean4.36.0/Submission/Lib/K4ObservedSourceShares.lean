/- Adapted from: here:o289
   Original source-share/observed-law bounds by session x1051,
   Submission/Obl/k4_profile_adapted_potential_completion/CoherentObservedShares.lean.
   Only accepted library modules are imported. -/
import Submission.Lib.K4PotentialStripAtlas.OriginalSharePruning

/-! An original conditional-share cutoff yields an actual lower observed
law for the SAME retained source. This keeps the distinction between an
original density floor and a selected-source density floor explicit. -/

noncomputable section

namespace Submission.Lib.K4ObservedSourceShares

open Set MeasureTheory
open Submission.Lib.K4AngularCharge

variable {X O : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace O] [MeasurableEq O]

def observationWeight (μ : Measure X) [IsFiniteMeasure μ] (obs : X → O) (F : Set X)
    (o : O) : ENNReal :=
  (μ.map (fun z => (obs z, z))).condKernel o F

theorem measurable_observationWeight (μ : Measure X) [IsFiniteMeasure μ]
    (obs : X → O) (F : Set X) (hF : MeasurableSet F) :
    Measurable (observationWeight μ obs F) :=
  ProbabilityTheory.Kernel.measurable_coe _ hF

/-- The observed law of the actual source has its original conditional
share as density with respect to the original observed law. -/
theorem map_source_eq_withDensity (μ : Measure X) [IsFiniteMeasure μ]
    (obs : X → O) (hobs : Measurable obs) (F : Set X) (hF : MeasurableSet F) :
    (μ.restrict F).map obs = (μ.map obs).withDensity (observationWeight μ obs F) := by
  ext U hU
  rw [Measure.map_apply hobs hU, Measure.restrict_apply (hobs hU),
    disint_apply μ obs hobs ((hobs hU).inter hF), withDensity_apply _ hU,
    ← lintegral_indicator hU]
  apply lintegral_congr_ae
  filter_upwards [disint_fiber μ obs hobs] with o ho
  have hfib : ∀ᵐ z ∂(μ.map (fun z => (obs z, z))).condKernel o, obs z = o := by
    rw [ae_iff]
    exact ho
  by_cases hou : o ∈ U
  · rw [Set.indicator_of_mem hou]
    apply measure_congr
    filter_upwards [hfib] with z hz
    simp only [mem_inter_iff, mem_preimage, hz, hou, true_and]
  · rw [Set.indicator_of_notMem hou]
    rw [← measure_empty (μ := ((μ.map (fun z => (obs z, z))).condKernel o))]
    apply measure_congr
    filter_upwards [hfib] with z hz
    simp only [mem_inter_iff, mem_preimage, hz, hou, false_and, mem_empty_iff_false]

/-- Observation-readable source cuts preserve the exact observed density. -/
theorem map_source_observed_cut (μ : Measure X) [IsFiniteMeasure μ]
    (obs : X → O) (hobs : Measurable obs) (F : Set X) (hF : MeasurableSet F)
    (C : Set O) (hC : MeasurableSet C) :
    (μ.restrict (F ∩ obs ⁻¹' C)).map obs =
      (μ.map obs).withDensity (C.indicator (observationWeight μ obs F)) := by
  have heq : (μ.restrict (F ∩ obs ⁻¹' C)).map obs = ((μ.restrict F).map obs).restrict C := by
    ext U hU
    rw [Measure.map_apply hobs hU, Measure.restrict_apply (hobs hU),
      Measure.restrict_apply hU, Measure.map_apply hobs (hU.inter hC),
      Measure.restrict_apply (hobs (hU.inter hC))]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_preimage]
    tauto
  rw [heq, map_source_eq_withDensity μ obs hobs F hF, restrict_withDensity hC,
    ← withDensity_indicator hC]

/-- The share floor becomes a LOWER bound on the retained observed law,
with no division by its total group mass. -/
theorem observed_lower_of_share_cut (μ : Measure X) [IsFiniteMeasure μ]
    (obs : X → O) (hobs : Measurable obs) (F : Set X) (hF : MeasurableSet F)
    (C : Set O) (hC : MeasurableSet C) (θ : ENNReal)
    (hshare : ∀ o ∈ C, θ ≤ observationWeight μ obs F o) :
    θ • (μ.map obs).restrict C ≤ (μ.restrict (F ∩ obs ⁻¹' C)).map obs := by
  rw [map_source_observed_cut μ obs hobs F hF C hC,
    ← withDensity_const θ, ← withDensity_indicator hC]
  apply withDensity_mono
  exact Filter.Eventually.of_forall (fun o => by
    by_cases ho : o ∈ C
    · simpa only [Set.indicator_of_mem ho] using hshare o ho
    · simp only [Set.indicator_of_notMem ho, le_refl])

/-- Combining a true original query density floor with the share floor
produces a true selected-source observation floor on that SAME final cut. -/
theorem original_density_to_source_lower (μ : Measure X) [IsFiniteMeasure μ]
    (obs : X → O) (hobs : Measurable obs) (F : Set X) (hF : MeasurableSet F)
    (lam : Measure O) (g : O → ENNReal) (hg : Measurable g)
    (hlaw : μ.map obs = lam.withDensity g)
    (C : Set O) (hC : MeasurableSet C) (θ β : ENNReal)
    (hshare : ∀ o ∈ C, θ ≤ observationWeight μ obs F o)
    (hdensity : ∀ o ∈ C, β ≤ g o) :
    (θ * β) • lam.restrict C ≤ (μ.restrict (F ∩ obs ⁻¹' C)).map obs := by
  have hlower : β • lam.restrict C ≤ (μ.map obs).restrict C := by
    rw [hlaw, restrict_withDensity hC, ← withDensity_const β]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hC] with o ho
    exact hdensity o ho
  calc
    _ = θ • (β • lam.restrict C) := by rw [smul_smul]
    _ ≤ θ • (μ.map obs).restrict C := by
      apply Measure.le_iff.mpr
      intro U hU
      simpa only [Measure.smul_apply, smul_eq_mul] using
        mul_le_mul' (le_refl θ) (hlower U)
    _ ≤ _ := observed_lower_of_share_cut μ obs hobs F hF C hC θ hshare

/-- Bases with at least one retained original hidden bin. -/
def codeFootprint {Y : Type*} (C : Set (Y × ℤ)) : Set Y :=
  ⋃ g : ℤ, {y | (y, g) ∈ C}

theorem measurableSet_codeFootprint {Y : Type*} [MeasurableSpace Y]
    {C : Set (Y × ℤ)} (hC : MeasurableSet C) : MeasurableSet (codeFootprint C) :=
  MeasurableSet.iUnion (fun g => hC.preimage (measurable_id.prodMk measurable_const))

/-- Counting the original hidden bins gives at least one unit of base
measure on the actual retained footprint. No lower bound on the number
of bins, or on a conditional selected-group probability, is assumed. -/
theorem footprint_measure_lower {Y : Type*} [MeasurableSpace Y]
    (lam : Measure Y) [SFinite lam] (C : Set (Y × ℤ)) (hC : MeasurableSet C) :
    lam.restrict (codeFootprint C) ≤ ((lam.prod Measure.count).restrict C).map Prod.fst := by
  apply Measure.le_iff.mpr
  intro U hU
  rw [Measure.restrict_apply hU, Measure.map_apply measurable_fst hU,
    Measure.restrict_apply (measurable_fst hU),
    Measure.prod_apply ((measurable_fst hU).inter hC),
    ← lintegral_indicator_one (hU.inter (measurableSet_codeFootprint hC))]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ U ∩ codeFootprint C
  · rw [Set.indicator_of_mem hy]
    obtain ⟨g, hg⟩ := mem_iUnion.mp hy.2
    calc
      (1 : ENNReal) = Measure.count ({g} : Set ℤ) := (Measure.count_singleton g).symm
      _ ≤ _ := measure_mono (by
        intro z hz
        have hz' : z = g := hz
        subst z
        exact ⟨hy.1, hg⟩)
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

/-- A lower original observed law gives a true base-density floor on the
same source's actual hidden-bin footprint. -/
theorem base_lower_of_observation_lower {Y : Type*} [MeasurableSpace Y]
    (lam : Measure Y) [SFinite lam] (C : Set (Y × ℤ)) (hC : MeasurableSet C)
    (ρ : Measure (Y × ℤ)) (A : ENNReal)
    (hρ : A • (lam.prod Measure.count).restrict C ≤ ρ) :
    A • lam.restrict (codeFootprint C) ≤ ρ.map Prod.fst := by
  have hmap := Measure.map_mono hρ measurable_fst
  rw [Measure.map_smul] at hmap
  · apply le_trans ?_ hmap
    apply Measure.le_iff.mpr
    intro U hU
    simpa only [Measure.smul_apply, smul_eq_mul] using
      mul_le_mul' (le_refl A) (footprint_measure_lower lam C hC U)
  · exact measurable_fst.aemeasurable

/-- Original query density and actual source share together manufacture
this source's physical base LOWER cap, on its retained footprint. -/
theorem original_density_to_source_base_lower {Y : Type*} [MeasurableSpace Y] [MeasurableEq (Y × ℤ)]
    (μ : Measure X) [IsFiniteMeasure μ] (obs : X → Y × ℤ) (hobs : Measurable obs)
    (F : Set X) (hF : MeasurableSet F) (lam : Measure Y) [SFinite lam]
    (g : Y × ℤ → ENNReal) (hg : Measurable g)
    (hlaw : μ.map obs = (lam.prod Measure.count).withDensity g)
    (C : Set (Y × ℤ)) (hC : MeasurableSet C) (θ β : ENNReal)
    (hshare : ∀ o ∈ C, θ ≤ observationWeight μ obs F o)
    (hdensity : ∀ o ∈ C, β ≤ g o) :
    (θ * β) • lam.restrict (codeFootprint C) ≤
      (μ.restrict (F ∩ obs ⁻¹' C)).map (fun z => (obs z).1) := by
  have hh := original_density_to_source_lower μ obs hobs F hF (lam.prod Measure.count)
    g hg hlaw C hC θ β hshare hdensity
  have hb := base_lower_of_observation_lower lam C hC
    ((μ.restrict (F ∩ obs ⁻¹' C)).map obs) (θ * β) hh
  rwa [Measure.map_map measurable_fst hobs] at hb

/-- A single original-observation cut supplies the share and BOTH density
bounds, before any later geometric argument. -/
def goodObservations (μ : Measure X) [IsFiniteMeasure μ] (obs : X → O)
    (F : Set X) (g : O → ENNReal) (θ β ceiling : ENNReal) : Set O :=
  {o | θ ≤ observationWeight μ obs F o ∧ β ≤ g o ∧ g o ≤ ceiling}

theorem measurableSet_goodObservations (μ : Measure X) [IsFiniteMeasure μ]
    (obs : X → O) (F : Set X) (hF : MeasurableSet F)
    (g : O → ENNReal) (hg : Measurable g) (θ β ceiling : ENNReal) :
    MeasurableSet (goodObservations μ obs F g θ β ceiling) :=
  (measurableSet_le measurable_const (measurable_observationWeight μ obs F hF)).inter
    ((measurableSet_le measurable_const hg).inter (measurableSet_le hg measurable_const))

/-- The retained source itself keeps its original conditional-share floor
almost everywhere. The share is not a reference to an earlier, larger source. -/
theorem good_source_self_share (μ : Measure X) [IsFiniteMeasure μ]
    (obs : X → O) (hobs : Measurable obs) (F : Set X) (hF : MeasurableSet F)
    (g : O → ENNReal) (hg : Measurable g) (θ β ceiling : ENNReal) :
    let C := goodObservations μ obs F g θ β ceiling
    ∀ᵐ z ∂μ.restrict (F ∩ obs ⁻¹' C),
      θ ≤ labelShare μ obs (F ∩ obs ⁻¹' C) z := by
  let C := goodObservations μ obs F g θ β ceiling
  have hC := measurableSet_goodObservations μ obs F hF g hg θ β ceiling
  have hsame := Submission.Lib.K4PotentialStripAtlas.labelShare_inter_observation_ae
    μ obs hobs F C
  filter_upwards [ae_restrict_mem (hF.inter (hobs hC)),
    hsame.filter_mono (ae_mono Measure.restrict_le_self)] with z hz heq
  rw [heq hz.2]
  exact hz.2.1

/-- With the original query law, this explicit single cut manufactures
an actual selected-group base lower bound on its own retained footprint. -/
theorem good_source_base_lower {Y : Type*} [MeasurableSpace Y] [MeasurableEq (Y × ℤ)]
    (μ : Measure X) [IsFiniteMeasure μ] (obs : X → Y × ℤ) (hobs : Measurable obs)
    (F : Set X) (hF : MeasurableSet F) (lam : Measure Y) [SFinite lam]
    (g : Y × ℤ → ENNReal) (hg : Measurable g)
    (hlaw : μ.map obs = (lam.prod Measure.count).withDensity g)
    (θ β ceiling : ENNReal) :
    let C := goodObservations μ obs F g θ β ceiling
    (θ * β) • lam.restrict (codeFootprint C) ≤
      (μ.restrict (F ∩ obs ⁻¹' C)).map (fun z => (obs z).1) := by
  apply original_density_to_source_base_lower μ obs hobs F hF lam g hg hlaw _
    (measurableSet_goodObservations μ obs F hF g hg θ β ceiling) θ β
  · exact fun _ ho => ho.1
  · exact fun _ ho => ho.2.1

end Submission.Lib.K4ObservedSourceShares
