import Submission.Obl.k4_profile_adapted_degree_reduction.NativeObservation
import Submission.Obl.k4_profile_adapted_degree_reduction.ObservedCompactCensus

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4ObservedSourceShares

noncomputable section

namespace OriginalQueryCensus

/-- Original query shares and density floors manufacture the native
compact census. Only an arbitrarily small actual source deletion is paid. -/
theorem exists_compact_census (μ : Measure Ev) [IsFiniteMeasure μ]
    (O : Ev → Ob) (hO : Measurable O) (Source : Set Ev) (hS : MeasurableSet Source)
    (g : Ob → ENNReal) (hg : Measurable g)
    (hmap : μ.map O = (volume.prod Measure.count).withDensity g)
    (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det)
    {θ β ceiling loss : ENNReal} (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤)
    (hβ0 : β ≠ 0) (hβt : β ≠ ⊤) (hloss : loss ≠ 0) :
    let C := goodObservations μ O Source g θ β ceiling
    let Query := NativeObservation.transform Fr ∘ O
    ∃ K : Set CompactGridCensus.Observation,
      K ⊆ NativeObservation.transform Fr '' C ∧ IsCompact K ∧
      μ ((Source ∩ O ⁻¹' C) \ Query ⁻¹' K) ≤ loss ∧
      ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
        ∃ cells : Finset CompactGridCensus.Code,
          (↑cells : Set CompactGridCensus.Code) = CompactGridCensus.code mesh '' K ∧
          ((θ*β)*ENNReal.ofReal (|Fr.q| * |Fr.D.det|))*
            ENNReal.ofReal ((cells.card : ℝ)*mesh^3) ≤ 2*μ Source := by
  classical
  dsimp only
  let C := goodObservations μ O Source g θ β ceiling
  let Tr := NativeObservation.transform Fr
  let Query := Tr ∘ O
  let ρ := (μ.restrict Source).map O
  let ρn := ρ.map Tr
  have hC : MeasurableSet C := measurableSet_goodObservations μ O Source hS g hg θ β ceiling
  have hTr := (NativeObservation.continuous_transform Fr).measurableEmbedding
    (NativeObservation.injective_transform Fr hq hD)
  have hCn : MeasurableSet (Tr '' C) := hTr.measurableSet_image.mpr hC
  have hlow0 := original_density_to_source_lower μ O hO Source hS
    (volume.prod Measure.count) g hg hmap C hC θ β
    (fun o ho => ho.1) (fun o ho => ho.2.1)
  have hsource : (μ.restrict (Source ∩ O ⁻¹' C)).map O ≤ ρ :=
    Measure.map_mono (Measure.restrict_mono inter_subset_left le_rfl) hO
  have hlow := NativeObservation.lower_on_image Fr hq hD ρ C hC (θ*β) (hlow0.trans hsource)
  have hJ0 : ENNReal.ofReal (|Fr.q| * |Fr.D.det|) ≠ 0 := by
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    exact mul_pos (abs_pos.mpr hq) (abs_pos.mpr hD.ne_zero)
  have hd0 : (θ*β)*ENNReal.ofReal (|Fr.q| * |Fr.D.det|) ≠ 0 := mul_ne_zero (mul_ne_zero hθ0 hβ0) hJ0
  have hdt : (θ*β)*ENNReal.ofReal (|Fr.q| * |Fr.D.det|) ≠ ⊤ := by finiteness
  obtain ⟨K,hKC,hK,hLoss,meshMax,hmax,hgrid⟩ :=
    ObservedCompactCensus.exists_compact_census ρn (Tr '' C) hCn hd0 hdt hloss hlow
  have hρn : ρn = (μ.restrict Source).map Query := by
    exact Measure.map_map hTr.measurable hO
  have hmass : ρn univ = μ Source := by
    rw [hρn,Measure.map_apply (hTr.measurable.comp hO) MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ]
  have hcharge : μ ((Source ∩ O ⁻¹' C) \ Query ⁻¹' K) ≤ ρn (Tr '' C \ K) := by
    rw [hρn,Measure.map_apply (hTr.measurable.comp hO) (hCn.diff hK.measurableSet),
      Measure.restrict_apply ((hCn.diff hK.measurableSet).preimage (hTr.measurable.comp hO))]
    apply measure_mono
    rintro p ⟨⟨hps,hpc⟩,hpk⟩
    exact ⟨⟨⟨O p,hpc,rfl⟩,hpk⟩,hps⟩
  refine ⟨K,hKC,hK,hcharge.trans hLoss,meshMax,hmax,?_⟩
  intro mesh hm hsmall
  obtain ⟨cells,hcells,hcount⟩ := hgrid mesh hm hsmall
  exact ⟨cells,hcells,by simpa only [hmass] using hcount⟩

end OriginalQueryCensus

end
end Submission.Obl.k4_profile_adapted_degree_reduction
