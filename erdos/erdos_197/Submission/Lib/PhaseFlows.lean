-- Adapted from: here:o012
import Submission.Lib.PhaseFlows.Fourier

/-! Continuous real flows in the countable phase torus. For every closed subgroup,
the identity component is the closure of one real flow. Finite character relations
determine the subgroup and its translation-invariant probability measures. -/

namespace Submission.Lib.PhaseFlows

open Submission.Lib.RankedDilation MeasureTheory Set Filter

private abbrev Angle := AddCircle (1 : ℝ)

/-- Closed phase subgroups are intersections of the kernels of their finite characters. -/
theorem mem_of_annihilator (G : AddSubgroup Phase) (hG : IsClosed (G : Set Phase)) (z : Phase)
    (hz : ∀ γ : ℕ →₀ ℤ, (∀ p ∈ G, characterValue γ p = 0) → characterValue γ z = 0) : z ∈ G := by
  let : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
  let H := (Measure.addHaar : Measure G)
  let μ := H.map ((↑) : G → Phase)
  have hm : Measurable ((↑) : G → Phase) := measurable_subtype_coe
  let : NeZero μ := ⟨by
    intro hzero
    have hm₀ := congrArg (fun ν : Measure Phase ↦ ν univ) hzero
    change (H.map ((↑) : G → Phase)) univ = _ at hm₀
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at hm₀
    exact (isOpen_univ.measure_pos H Set.univ_nonempty).ne' hm₀⟩
  have hμ : ∀ᵐ p ∂μ, p ∈ G := (ae_map_iff hm.aemeasurable hG.measurableSet).mpr
    (Eventually.of_forall fun p : G ↦ p.2)
  have hinv (a : Phase) (ha : a ∈ G) : μ.map (fun p ↦ a + p) = μ := by
    let b : G := ⟨a,ha⟩
    change (H.map ((↑) : G → Phase)).map _ = H.map _
    rw [Measure.map_map (measurable_const_add _) hm]
    change H.map (((↑) : G → Phase) ∘ (fun p : G ↦ b + p)) = _
    rw [← Measure.map_map hm (measurable_const_add _), (measurePreserving_add_left H b).map_eq]
  have hp := preserving_of_annihilators G μ hinv z hz
  obtain ⟨p, hp₁, hp₂⟩ := (hμ.and (hp.quasiMeasurePreserving.ae hμ)).exists
  simpa using G.sub_mem hp₂ hp₁

/-- The identity component of each closed subgroup of the countable torus has a dense
real one-parameter subgroup. The real velocities can be chosen simultaneously for
all ambient characters. -/
theorem exists_dense_component_flow (G : AddSubgroup Phase) (hG : IsClosed (G : Set Phase)) :
    ∃ u : ℝ →+ Phase, Continuous u ∧ closure (range u) = connectedComponentIn (G : Set Phase) 0 := by
  obtain ⟨v, hv⟩ := exists_slopes_for_subgroup G
  let u := slopeFlow v
  refine ⟨u, continuous_slopeFlow v, ?_⟩
  have hzero (p : Phase) (γ : ℕ →₀ ℤ) (h : characterValue γ p = 0) :
      characterValue γ p ∈ range (fun q : ℚ ↦ ((q : ℝ) : Angle)) := ⟨0, by simp [h]⟩
  have hsub : range u ⊆ G := by
    rintro _ ⟨t,rfl⟩
    refine mem_of_annihilator G hG _ (fun γ hγ ↦ ?_)
    have hv0 := (hv γ).mpr fun p hp ↦ hzero p γ (hγ p hp)
    rw [characterValue_slopeFlow, hv0, mul_zero, AddCircle.coe_zero]
  have hu₀ : (0 : Phase) ∈ range u := ⟨0, u.map_zero⟩
  refine le_antisymm ((isPreconnected_range (continuous_slopeFlow v)).closure.subset_connectedComponentIn
    (subset_closure hu₀) (closure_minimal hsub hG)) ?_
  let H := u.range.topologicalClosure
  intro z hz
  change z ∈ H
  apply mem_of_annihilator H u.range.isClosed_topologicalClosure
  intro γ hγ
  have hline (t : ℝ) : characterValue γ (u t) = 0 :=
    hγ (u t) (subset_closure (mem_range_self t) : u t ∈ closure (range u))
  let r := γ.sum (fun i n ↦ n • v i)
  have hr : r = 0 := by
    by_contra hne
    have hhalf := hline ((1/2)/r)
    rw [characterValue_slopeFlow, show (1/2 / r) * γ.sum (fun i n ↦ n • v i) = 1/2 from
      div_mul_cancel₀ _ hne] at hhalf
    have hhalf' : (1/2 : ℝ) ∈ Ico (0:ℝ) (0+1) := by constructor <;> norm_num
    have hzero' : (0:ℝ) ∈ Ico (0:ℝ) (0+1) := by constructor <;> norm_num
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hhalf' hzero').mp hhalf
    norm_num at heq
  let S := connectedComponentIn (G : Set Phase) (0 : Phase)
  let R := range (fun q : ℚ ↦ ((q : ℝ) : Angle))
  have himg : characterValue γ '' S ⊆ R := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hv γ).mp hr p (connectedComponentIn_subset _ _ hp)
  have hconn : IsPreconnected (characterValue γ '' S) :=
    isPreconnected_connectedComponentIn.image _ (continuous_characterValue γ).continuousOn
  have huniq := (countable_range (fun q : ℚ ↦ ((q : ℝ) : Angle))).isTotallyDisconnected
    (characterValue γ '' S) himg hconn
  have hin₀ : (0 : Angle) ∈ characterValue γ '' S :=
    ⟨0, mem_connectedComponentIn G.zero_mem, by simp [characterValue, Finsupp.sum]⟩
  exact huniq (mem_image_of_mem _ hz) hin₀

end Submission.Lib.PhaseFlows
