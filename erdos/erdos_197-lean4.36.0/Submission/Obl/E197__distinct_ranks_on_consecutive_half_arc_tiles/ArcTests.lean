import Submission.Lib.AngularTileGeometry
import Submission.Lib.LayerHalfArcs
import Submission.Lib.LayerTileRanks
import Submission.Obl.E197__half_arc_at_two_varying_ranks.ConditionalRanks
import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Comparison

namespace Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles

open MeasureTheory Set Filter Function
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.LayerTileRanks
open Submission.Lib.AngularTileGeometry
open Submission.Lib.PhaseFlows (continuous_characterValue)
open Submission.Obl.E197__half_arc_at_two_varying_ranks (measurable_phaseWeight)
open Submission.Obl.E197__affine_complement_of_mixed_layer_ranks (measurableSet_ae_section)

noncomputable section

abbrev halfTurn : Angle := ((1 / 2 : ℝ) : Angle)

def colourOffset (c : Bool) : Angle := if c then halfTurn else 0

private theorem open_half : IsOpen openHalf :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

private theorem turn_bounds (z : Angle) : 0 ≤ turn z ∧ turn z < 1 := by
  simpa [turn] using (AddCircle.equivIco (1:ℝ) 0 z).property

private theorem disjoint_halves {z : Angle} (hz : z ∈ openHalf) :
    z - halfTurn ∉ openHalf := by
  obtain ⟨a,ha,rfl⟩ := hz
  rintro ⟨b,hb,he⟩
  have he' : (↑(b+1/2 : ℝ) : Angle) = ↑a := by
    rw [AddCircle.coe_add, he]
    exact sub_add_cancel _ _
  have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (show b+1/2 ∈ Ico (0:ℝ) (0+1) from ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    (show a ∈ Ico (0:ℝ) (0+1) from ⟨ha.1.le, by linarith [ha.2]⟩)).mp he'
  linarith [hb.1, ha.2]

private theorem other_half {z : Angle} (hz : z ≠ 0) (hh : z ≠ halfTurn) :
    z - halfTurn ∈ openHalf ↔ z ∉ openHalf := by
  refine ⟨fun h h' ↦ disjoint_halves h' h, fun h ↦ ?_⟩
  have hb := turn_bounds z
  have h₀ : turn z ≠ 0 := fun e ↦ hz (by rw [← coe_turn z,e,AddCircle.coe_zero])
  have h₁ : turn z ≠ 1/2 := fun e ↦ hh (by rw [← coe_turn z,e])
  have hl : 1/2 < turn z := by
    apply lt_of_le_of_ne _ h₁.symm
    exact le_of_not_gt fun lt ↦ h ⟨turn z, ⟨lt_of_le_of_ne hb.1 h₀.symm, lt⟩, coe_turn z⟩
  exact ⟨turn z - 1/2, ⟨by linarith, by linarith [hb.2]⟩, by rw [AddCircle.coe_sub,coe_turn]⟩

/-- Distinct cuts disagree on an open interval of angles. -/
private theorem overlap_other_half {a b : Angle} (hab : a ≠ b) :
    ({z : Angle | z-a ∈ openHalf ∧ z-b-halfTurn ∈ openHalf}).Nonempty := by
  let d := turn (b-a)
  have hb := turn_bounds (b-a)
  have hd : (d : Angle) = b-a := coe_turn _
  have hd₀ : 0 < d := by
    refine lt_of_le_of_ne hb.1 fun he ↦ hab ?_
    have hz : b-a = 0 := by rw [← hd, ← he, AddCircle.coe_zero]
    exact (sub_eq_zero.mp hz).symm
  have hd₁ : d < 1 := hb.2
  refine ⟨a + ↑(d/2), ⟨d/2, ⟨by linarith, by linarith⟩, by abel⟩,
    (1-d)/2, ⟨by linarith, by linarith⟩, ?_⟩
  have he : (1-d)/2 = d/2 - d - 1/2 + 1 := by ring
  rw [he, AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_sub, hd,
    AddCircle.coe_period, add_zero]
  change _ = _ - _ - ((1/2:ℝ) : Angle)
  abel

private theorem cut_unique {m : Model} {s : Phase} {γ : ℕ →₀ ℤ}
    (hmap : (fibreLaw m s).map (characterValue γ) = volume) {x : ℝ} {a b : Angle}
    (ha : ArcAt m s x γ a) (hb : ArcAt m s x γ b) : a = b := by
  classical
  by_contra hne
  let U := {z : Angle | z-a ∈ openHalf ∧ z-b-halfTurn ∈ openHalf}
  have hU : IsOpen U := (open_half.preimage (continuous_id.sub continuous_const)).inter
    (open_half.preimage ((continuous_id.sub continuous_const).sub continuous_const))
  have hnull : ∀ᵐ p ∂fibreLaw m s, characterValue γ p ∉ U := by
    filter_upwards [ha,hb] with p hp hq hmem
    change weight m.law m.haar false (x,p) = openHalf.indicator (fun _ ↦ (1:ℝ)) _ at hp hq
    have hi := hmem.1
    have ho : characterValue γ p - b ∉ openHalf := fun h ↦ disjoint_halves h hmem.2
    rw [indicator_of_mem hi] at hp
    rw [indicator_of_notMem ho] at hq
    linarith
  have h0 : fibreLaw m s (characterValue γ ⁻¹' U) = 0 := measure_eq_zero_iff_ae_notMem.mpr hnull
  rw [← Measure.map_apply (continuous_characterValue γ).measurable hU.measurableSet, hmap] at h0
  exact (hU.measure_pos _ (overlap_other_half hne)).ne' h0

/-- For a uniformly distributed character, the admissible cut is a measurable
function of the real layer on the set of layers admitting this character. -/
private theorem exists_cut_function (m : Model) (s : Phase) (γ : ℕ →₀ ℤ)
    [IsFiniteMeasure (fibreLaw m s)] (hmap : (fibreLaw m s).map (characterValue γ) = volume) :
    ∃ b : ℝ → Angle, Measurable b ∧ ∀ x θ, ArcAt m s x γ θ → b x = θ := by
  let graph := {z : ℝ × Angle | ArcAt m s z.1 γ z.2}
  have hgraph : MeasurableSet graph := by
    apply measurableSet_ae_section (μ := fibreLaw m s) (p := fun z : (ℝ × Angle) × Phase ↦
      weight m.law m.haar false (z.1.1,z.2) =
        openHalf.indicator (fun _ ↦ (1:ℝ)) (characterValue γ z.2 - z.1.2))
    exact measurableSet_eq_fun ((measurable_phaseWeight m false).comp
      (measurable_fst.fst.prodMk measurable_snd)) ((measurable_const.indicator open_half.measurableSet).comp
        (((continuous_characterValue γ).measurable.comp measurable_snd).sub measurable_fst.snd))
  let proj (z : graph) := z.val.1
  have inj : InjOn Prod.fst graph := by
    rintro ⟨x,a⟩ ha ⟨y,b⟩ hb (e : x=y)
    subst y
    exact Prod.ext rfl (cut_unique hmap ha hb)
  have emb : MeasurableEmbedding proj :=
    continuous_fst.continuousOn.measurableEmbedding hgraph inj
  obtain ⟨b,hb,he⟩ := emb.exists_measurable_extend (measurable_snd.comp measurable_subtype_coe)
    (fun _ ↦ inferInstance)
  exact ⟨b,hb,fun x θ h ↦ congrFun he (⟨(x,θ),h⟩ : graph)⟩

/-- The two simultaneous pointwise consequences of a half-arc description. -/
def arcSite (m : Model) (γ : ℕ →₀ ℤ) (θ : Angle) (z : ℝ × Phase) : Prop :=
  weight m.law m.haar false z =
    openHalf.indicator (fun _ ↦ (1:ℝ)) (characterValue γ z.2 - θ) ∧
  characterValue γ z.2 - θ ≠ 0 ∧ characterValue γ z.2 - θ ≠ halfTurn

theorem ae_arcSite (m : Model) (s : Phase) [IsFiniteMeasure (fibreLaw m s)]
    (μ : Measure ℝ) (γ : ℕ →₀ ℤ)
    (hmap : (fibreLaw m s).map (characterValue γ) = volume) :
    ∀ᵐ z ∂μ.prod (fibreLaw m s), ∀ θ, ArcAt m s z.1 γ θ → arcSite m γ θ z := by
  classical
  obtain ⟨b,hb,he⟩ := exists_cut_function m s γ hmap
  let angle (z : ℝ × Phase) := characterValue γ z.2 - b z.1
  have hangle : Measurable angle := ((continuous_characterValue γ).measurable.comp measurable_snd).sub
    (hb.comp measurable_fst)
  let E (z : ℝ × Phase) := weight m.law m.haar false z = openHalf.indicator (fun _ ↦ (1:ℝ)) (angle z)
  have hE : MeasurableSet {z | E z} := measurableSet_eq_fun (measurable_phaseWeight m false)
    ((measurable_const.indicator open_half.measurableSet).comp hangle)
  have hD : MeasurableSet {x | ArcAt m s x γ (b x)} :=
    measurableSet_ae_section (μ := fibreLaw m s) hE
  have hgood : ∀ᵐ z ∂μ.prod (fibreLaw m s), ArcAt m s z.1 γ (b z.1) →
      arcSite m γ (b z.1) z := by
    apply (Measure.ae_prod_iff_ae_ae ((measurable_fst hD).imp (hE.inter
      ((measurableSet_eq_fun hangle measurable_const).compl.inter
       (measurableSet_eq_fun hangle measurable_const).compl)))).mpr
    refine Eventually.of_forall fun x ↦ ?_
    by_cases h : ArcAt m s x γ (b x)
    · have avoid (q : Angle) : ∀ᵐ p ∂fibreLaw m s, characterValue γ p ≠ q := by
        apply (show MeasurePreserving (characterValue γ) (fibreLaw m s) volume from
          ⟨(continuous_characterValue γ).measurable,hmap⟩).quasiMeasurePreserving.ae
          (p := fun y ↦ y ≠ q) (volume.ae_ne q)
      filter_upwards [h, avoid (b x), avoid (halfTurn + b x)] with p hp h₀ h₁ _
      exact ⟨hp, sub_ne_zero.mpr h₀, fun e ↦ h₁ (sub_eq_iff_eq_add.mp e)⟩
    · exact Eventually.of_forall fun p hh ↦ (h hh).elim
  filter_upwards [hgood] with z hz θ h
  simpa only [he _ _ h] using hz (by rwa [he _ _ h])

theorem arcSite_colours {m : Model} {γ : ℕ →₀ ℤ} {θ : Angle} {z : ℝ × Phase}
    (h : arcSite m γ θ z)
    (hs : weight m.law m.haar false z + weight m.law m.haar true z = 1) (c : Bool) :
    (0 < weight m.law m.haar c z ↔ characterValue γ z.2 - θ - colourOffset c ∈ openHalf) ∧
    (c = presentColour m z.2 z.1 → 0 < weight m.law m.haar c z) := by
  classical
  rcases z with ⟨x,p⟩
  have he := h.1
  have hh := other_half h.2.1 h.2.2
  by_cases hin : characterValue γ p - θ ∈ openHalf
  · rw [indicator_of_mem hin] at he
    have ht : weight m.law m.haar true (x,p) = 0 := by linarith
    have ho := disjoint_halves hin
    cases c <;> norm_num [colourOffset, presentColour, he, ht, hin, ho]
  · rw [indicator_of_notMem hin] at he
    have ht : weight m.law m.haar true (x,p) = 1 := by linarith
    have ho := hh.mpr hin
    cases c <;> norm_num [colourOffset, presentColour, he, ht, hin, ho]

end
end Submission.Obl.E197__distinct_ranks_on_consecutive_half_arc_tiles
