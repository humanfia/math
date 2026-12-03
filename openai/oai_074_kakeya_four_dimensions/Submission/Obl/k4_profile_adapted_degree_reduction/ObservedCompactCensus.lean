import Submission.Obl.k4_profile_adapted_degree_reduction.CompactGridCensus
import Submission.Lib.K4ObservedSourceShares

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory

noncomputable section

namespace ObservedCompactCensus

open CompactGridCensus

/-- A true density floor supplies a compact joint census after an
arbitrarily small ACTUAL observed-mass deletion. The charge is the earlier
source mass, including when that mass vanishes. -/
theorem exists_compact_census (ρ : Measure Observation) [IsFiniteMeasure ρ]
    (C : Set Observation) (hC : MeasurableSet C)
    {density loss : ENNReal} (hd0 : density ≠ 0) (hdt : density ≠ ⊤) (hloss : loss ≠ 0)
    (hlower : density • (volume.prod Measure.count).restrict C ≤ ρ) :
    ∃ K : Set Observation, K ⊆ C ∧ IsCompact K ∧ ρ (C \ K) ≤ loss ∧
      ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
        ∃ cells : Finset Code, (↑cells : Set Code) = code mesh '' K ∧
          density*ENNReal.ofReal ((cells.card : ℝ)*mesh^3) ≤ 2*ρ univ := by
  classical
  by_cases hz : ρ univ = 0
  · refine ⟨∅,empty_subset _,isCompact_empty,?_,1,by norm_num,?_⟩
    · simpa only [sdiff_empty] using (measure_mono (subset_univ C)).trans (by rw [hz]; exact zero_le)
    · intro mesh hm hsmall
      refine ⟨∅,by simp,?_⟩
      simp
  obtain ⟨K,hKC,hK,hLoss⟩ := hC.exists_isCompact_sdiff_lt (measure_ne_top ρ C) hloss
  let budget := ρ univ/density
  have hb0 : budget ≠ 0 := by simp only [budget,ne_eq,ENNReal.div_eq_zero_iff]; tauto
  obtain ⟨meshMax,hmax,hgrid⟩ := compact_census hK hb0
  have hRef : density*(volume.prod Measure.count) K ≤ ρ univ := by
    have hh := hlower K
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hK.measurableSet,
      inter_eq_left.mpr hKC] at hh
    exact hh.trans (measure_mono (subset_univ K))
  have hbudget : density*budget = ρ univ := by
    dsimp only [budget]
    rw [div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel hd0 hdt,mul_one]
  refine ⟨K,hKC,hK,hLoss.le,meshMax,hmax,?_⟩
  intro mesh hm hsmall
  obtain ⟨cells,hcells,hvol⟩ := hgrid mesh hm hsmall
  refine ⟨cells,hcells,?_⟩
  calc
    _ ≤ density*((volume.prod Measure.count) K+budget) := mul_le_mul' le_rfl hvol
    _ = density*(volume.prod Measure.count) K+density*budget := mul_add _ _ _
    _ ≤ ρ univ+ρ univ := add_le_add hRef hbudget.le
    _ = _ := (two_mul _).symm

end ObservedCompactCensus

end
end Submission.Obl.k4_profile_adapted_degree_reduction
