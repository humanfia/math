import Submission.Lib.PhaseFibreGeometry
import Submission.Obl.E197__half_arc_at_two_varying_ranks.FibreHaar
import Submission.Obl.E197__half_arc_at_two_varying_ranks.RankDisintegration
import Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles.ArcTests

namespace Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles
open MeasureTheory ProbabilityTheory Filter Set Function
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.PhaseFibreGeometry
open Submission.Lib.AngularTileGeometry (Angle)
open Submission.Lib.PhaseFlows (continuous_characterValue characterValue_add_phase)
open Submission.Obl.E197__half_arc_at_two_varying_ranks

noncomputable section

/-- Lift the prescribed dense line to the kernel of the ordinary projection. -/
theorem lift_to_kernel {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) (u : ℝ →+ Phase)
    (hu : Continuous u) (hd : closure (range u) = connectedComponentIn (m.group : Set Phase) 0) :
    ∃ v : ℝ →+ ordinaryKernel m, Continuous v ∧ DenseRange v ∧ ∀ t, (v t : Phase) = u t := by
  have he : (ordinaryKernel m : Set Phase) = connectedComponentIn (m.group : Set Phase) 0 := by
    rw [connectedComponentIn_eq_image m.group.zero_mem]
    ext z
    exact ⟨fun h ↦ ⟨⟨z,h.1⟩, mem_component_of_mem_ordinaryKernel hm.1 ⟨z,h⟩, rfl⟩,
      fun ⟨p,hp,he⟩ ↦ he ▸ mem_ordinaryKernel_of_mem_component hm.1 hp⟩
  rw [← he] at hd
  have hmem (t : ℝ) : u t ∈ ordinaryKernel m := by
    change u t ∈ (ordinaryKernel m : Set Phase)
    rw [← hd]
    exact subset_closure (mem_range_self t)
  let v := u.codRestrict (ordinaryKernel m) hmem
  refine ⟨v,hu.subtype_mk _,fun k ↦ closure_subtype.mpr ?_,fun _ ↦ rfl⟩
  rw [← range_comp, show Subtype.val ∘ v = u from rfl, hd]
  exact k.property

/-- Product-measure version of ordinary disintegration, for an arbitrary
almost-everywhere test on the real layer and the full phase. -/
theorem ae_fibre_prod {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) {P : ℝ × Phase → Prop}
    (h : ∀ᵐ z ∂(expMeasure 1).prod m.haar, P z) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ z ∂(expMeasure 1).prod (fibreLaw m s), P z := by
  classical
  obtain ⟨E,hs,hE,h0⟩ := exists_measurable_superset_of_null
    (show (expMeasure 1).prod m.haar {z | ¬ P z} = 0 from h)
  have he := ae_ordinary_fibre_of_ae_base hm (measure_eq_zero_iff_ae_notMem.mp h0)
  filter_upwards [he] with s h
  let : IsProbabilityMeasure (fibreLaw m s) := by delta fibreLaw; infer_instance
  have hn : ∀ᵐ z ∂(expMeasure 1).prod (fibreLaw m s), z ∉ E :=
    (Measure.ae_prod_iff_ae_ae hE.compl).mpr h
  exact hn.mono fun z hz ↦ by_contra (fun hbad ↦ hz (hs hbad))

theorem chart_preserves_flow {K : AddSubgroup Phase} (H : Measure K) [H.IsAddRightInvariant]
    {ν : Measure Phase} (a : Phase)
    (chart : MeasurePreserving (fun k : K ↦ a + (k : Phase)) H ν)
    {u : ℝ →+ Phase} {v : ℝ →+ K} (hv : ∀ t, (v t : Phase) = u t) (t : ℝ) :
    MeasurePreserving (fun p : Phase ↦ p+u t) ν ν := by
  refine ⟨measurable_add_const _, ?_⟩
  rw [← chart.map_eq, Measure.map_map (measurable_add_const _) chart.measurable]
  have he : (fun p : Phase ↦ p+u t) ∘ (fun k : K ↦ a+(k : Phase)) =
      (fun k : K ↦ a+(k : Phase)) ∘ (fun k : K ↦ k+v t) := by
    funext k
    simp only [comp_apply, AddSubgroup.coe_add, hv, add_assoc]
  rw [he, ← Measure.map_map chart.measurable (measurable_add_const _),
    (measurePreserving_add_right H _).map_eq]

/-- A positive-speed character sees uniform angle on a stationary fibre. -/
theorem character_marginal_of_velocity {ν : Measure Phase} [IsProbabilityMeasure ν]
    {u : ℝ →+ Phase} (hpres : ∀ t, MeasurePreserving (fun p : Phase ↦ p+u t) ν ν)
    {γ : ℕ →₀ ℤ} {w : ℝ} (hw : 0 < w)
    (hvel : ∀ t, characterValue γ (u t) = ((t/(2*w) : ℝ) : Angle)) :
    ν.map (characterValue γ) = volume := by
  let χ := characterValue γ
  have hχ := (continuous_characterValue γ).measurable
  let μ := ν.map χ
  let : IsProbabilityMeasure μ := ⟨by
    change ν.map χ univ = 1
    rw [Measure.map_apply hχ .univ, preimage_univ, measure_univ]⟩
  let : μ.IsAddLeftInvariant := ⟨fun a ↦ by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective a
    let t := r*(2*w)
    have hspeed : χ (u t) = (r : Angle) := by
      rw [show χ (u t) = _ from hvel t]
      exact congrArg (fun q : ℝ ↦ (q : Angle)) (mul_div_cancel_right₀ r (by positivity : 2*w ≠ 0))
    change (ν.map χ).map _ = ν.map χ
    rw [Measure.map_map (measurable_const_add _) hχ]
    have he : (fun z : Angle ↦ (r : Angle)+z) ∘ χ = χ ∘ (fun p : Phase ↦ p+u t) := by
      funext p
      change (r : Angle)+χ p = characterValue γ (p+_)
      rw [characterValue_add_phase, ← hspeed, add_comm]
    rw [he, ← Measure.map_map hχ (measurable_add_const _), (hpres t).map_eq]⟩
  let : μ.IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ univ
    isCompact_univ (by simp) (by simp) (measure_ne_top _ _)
  let : IsProbabilityMeasure (volume : Measure Angle) := ⟨by simp [AddCircle.measure_univ]⟩
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure μ volume

def admissibleCutsAt (m : Model) (s : Phase) (u : ℝ →+ Phase) (z : ℝ × Phase) : Prop :=
  ∀ (γ : ℕ →₀ ℤ) (θ : Angle) (w : ℝ), 0 < w →
    (∀ t, characterValue γ (u t) = ((t/(2*w) : ℝ) : Angle)) →
    ArcAt m s z.1 γ θ → arcSite m γ θ z

theorem ae_admissibleCutsAt (m : Model) (s : Phase) (μ : Measure ℝ) (u : ℝ →+ Phase)
    (hpres : ∀ t, MeasurePreserving (fun p : Phase ↦ p+u t) (fibreLaw m s) (fibreLaw m s)) :
    ∀ᵐ z ∂μ.prod (fibreLaw m s), admissibleCutsAt m s u z := by
  let : IsProbabilityMeasure (fibreLaw m s) := by delta fibreLaw; infer_instance
  apply ae_all_iff.mpr
  intro γ
  by_cases hex : ∃ w : ℝ, 0 < w ∧ ∀ t, characterValue γ (u t) = ((t/(2*w) : ℝ) : Angle)
  · obtain ⟨w,hw,hvel⟩ := hex
    filter_upwards [ae_arcSite m s μ γ (character_marginal_of_velocity hpres hw hvel)]
      with z hz θ _ _ _ h
    exact hz θ h
  · exact Eventually.of_forall fun _ _ w hw hvel ↦ (hex ⟨w,hw,hvel⟩).elim

end
end Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles
