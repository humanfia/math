import Submission.Obl.E197__stationary_half_arcs_null_on_band.KernelHalves

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open Function Filter Set MeasureTheory
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.PhaseFlows
open Submission.Lib.PhaseFibreGeometry Submission.Lib.StationaryArcKernels
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
open scoped Topology
noncomputable section

private theorem lift_on_subgroup {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {γ : Coeff} (L : AddSubgroup Phase) (hL : IsClosed (L : Set Phase)) (hle : L ≤ m.group)
    (hχ : ¬∀ p ∈ L, characterValue γ p ∈ range (fun q : ℚ ↦ ((q : ℝ) : Torus))) :
    ∃ u : ℝ →+ Phase, Continuous u ∧ (∀ t, u t ∈ L) ∧ (∀ t, u t ∈ ordinaryKernel m) ∧
      ∀ t : ℝ, characterValue γ (u t) = (t : Torus) := by
  obtain ⟨v,hv⟩ := exists_slopes_for_subgroup L
  let r := γ.sum (fun i n ↦ n • v i)
  have hr : r ≠ 0 := fun h ↦ hχ ((hv γ).mp h)
  let d : ℝ →+ ℝ := AddMonoidHom.mk' (fun t ↦ t/r) fun x y ↦ add_div x y r
  let u := (slopeFlow v).comp d
  have hsub (t : ℝ) : u t ∈ L := by
    apply mem_of_annihilator L hL
    intro η hη
    have hzero := (hv η).mpr fun p hp ↦
      (show characterValue η p ∈ range (fun q : ℚ ↦ ((q : ℝ) : Torus)) from
        ⟨0,by simp [hη p hp]⟩)
    change characterValue η (slopeFlow v (t/r)) = 0
    rw [characterValue_slopeFlow, hzero, mul_zero, AddCircle.coe_zero]
  refine ⟨u,(continuous_slopeFlow v).comp (continuous_id.div_const r),hsub,fun t ↦ ?_,fun t ↦ ?_⟩
  · refine ⟨hle (hsub t), funext fun i ↦ ?_⟩
    change u t (m.ordinaryCoordinate i) = 0
    let b := t / ((i+1 : ℕ) : ℝ)
    have hmul : (i+1) • b = t := by
      dsimp only [b]
      rw [nsmul_eq_mul]
      field_simp
    have h := ordinary_torsion hm i (u b) (hle (hsub b))
    rw [← hmul, map_nsmul]
    exact h
  · change characterValue γ (slopeFlow v (t/r)) = (t : Torus)
    rw [characterValue_slopeFlow, show γ.sum (fun i n ↦ n • v i) = r from rfl, div_mul_cancel₀ _ hr]

theorem exists_normalized_kernel_lift {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {γ : Coeff} (hγ : NontrivialOnConnected m γ) :
    ∃ u : ℝ →+ Phase, Continuous u ∧ (∀ t, u t ∈ ordinaryKernel m) ∧
      (∀ t : ℝ, characterValue γ (u t) = (t : Torus)) ∧
      (¬ IsOfFinAddOrder (characterValue γ m.shift) → ∀ t, u t ∈ shiftOrbit m) := by
  by_cases hinf : IsOfFinAddOrder (characterValue γ m.shift)
  · have hirr : ¬∀ p ∈ m.group, characterValue γ p ∈ range (fun q : ℚ ↦ ((q : ℝ) : Torus)) := by
      intro h
      let f (p : m.group) := characterValue γ (p : Phase)
      let B := connectedComponent (0 : m.group)
      have hc : IsPreconnected (f '' B) := isPreconnected_connectedComponent.image _
        ((continuous_evalChar γ).comp continuous_subtype_val).continuousOn
      have hsub : f '' B ⊆ range (fun q : ℚ ↦ ((q : ℝ) : Torus)) := by
        rintro _ ⟨p,_,rfl⟩
        exact h p p.property
      have hg := (countable_range (fun q : ℚ ↦ ((q : ℝ) : Torus))).isTotallyDisconnected _ hsub hc
      obtain ⟨p,hp,hne⟩ := hγ
      have eq := hg (mem_image_of_mem f hp) (mem_image_of_mem f (mem_connectedComponent (x := (0 : m.group))))
      exact hne (eq.trans (show f 0 = 0 from (evalChar γ).map_zero))
    obtain ⟨u,hu,_,hm,hχ⟩ := lift_on_subgroup hm m.group hm.2.2.1 le_rfl hirr
    exact ⟨u,hu,hm,hχ,fun hn ↦ (hn hinf).elim⟩
  · have hirr : ¬∀ p ∈ shiftGroup m, characterValue γ p ∈ range (fun q : ℚ ↦ ((q : ℝ) : Torus)) := by
      intro h
      obtain ⟨q,hq⟩ := h m.shift (AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples _))
      apply hinf
      rw [← hq]
      apply AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr
      exact ⟨q,by simp⟩
    obtain ⟨u,hu,hshift,hm,hχ⟩ := lift_on_subgroup hm (shiftGroup m)
      (AddSubgroup.isClosed_topologicalClosure _) (shiftGroup_le hm) hirr
    exact ⟨u,hu,hm,hχ,fun _ ↦ hshift⟩

/-- A kernel chart with the halving dichotomy and, for irrational shift angles,
a lift wholly in the fixed-anchor orbit. -/
theorem exists_stationary_kernel_chart {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {γ : Coeff} (hγ : NontrivialOnConnected m γ) :
    ∃ C : KernelChart m γ,
      (¬ IsOfFinAddOrder (characterValue γ m.shift) → ∀ t, C.lift t ∈ shiftOrbit m) ∧
      ∀ z : angleKernel m γ, project m.ordinaryCoordinate (z : Phase) = 0 →
        ∃ v : angleKernel m γ, project m.ordinaryCoordinate (v : Phase) = 0 ∧
          (z = v+v ∨ z = v+v+C.turn) := by
  obtain ⟨u,hu,hG,hχ,hshift⟩ := exists_normalized_kernel_lift hm hγ
  have hclosed : IsClosed (angleKernel m γ : Set Phase) :=
    hm.2.2.1.inter (isClosed_singleton.preimage (continuous_evalChar γ))
  let : CompactSpace (angleKernel m γ) := isCompact_iff_compactSpace.mp hclosed.isCompact
  let μ : Measure (angleKernel m γ) := Measure.addHaarMeasure ⊤
  let : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  let C : KernelChart m γ :=
    ⟨u,hu,hG,hχ,μ,inferInstance,measure_univ,nonsingular_angleKernel_double hm u hG hχ μ⟩
  refine ⟨C,hshift,fun z hz ↦ ?_⟩
  obtain ⟨v,hv,h | h⟩ := exists_angleKernel_half_or_turn hm u hG hχ z hz
  exacts [⟨v,hv,Or.inl (Subtype.ext h)⟩,⟨v,hv,Or.inr (Subtype.ext h)⟩]

end
end Submission.Obl.E197__stationary_half_arcs_null_on_band
