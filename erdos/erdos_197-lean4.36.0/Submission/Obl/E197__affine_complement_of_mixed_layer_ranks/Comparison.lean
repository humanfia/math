import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Fibres
import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Ranks

namespace Submission.Obl.E197__affine_complement_of_mixed_layer_ranks

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.PhaseFibreGeometry

private theorem null_ordered_square {μ : Measure Phase} [IsFiniteMeasure μ] {B : Set Phase}
    (hB : MeasurableSet B) {r : Phase → ℝ} (hr : Measurable r)
    (hn : ∀ t, ∀ᵐ b ∂μ, b ∈ B → r b ≠ t)
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂μ, a ∈ B → b ∈ B → ¬ r a < r b) : ∀ᵐ a ∂μ, a ∉ B := by
  have hswap := (Measure.ae_ae_comm ((measurable_fst hB).imp ((measurable_snd hB).imp
    (measurableSet_lt (hr.comp measurable_fst) (hr.comp measurable_snd)).compl))).mp h
  by_contra hnon
  have hf : ∃ᵐ b ∂μ, b ∈ B := hnon
  obtain ⟨a, ha, h₁, h₂⟩ := (hf.and_eventually (h.and hswap)).exists
  obtain ⟨b, hb, hl, hg, hne⟩ := (hf.and_eventually (h₁.and (h₂.and (hn (r a))))).exists
  exact hne hb (le_antisymm (le_of_not_gt (hl ha hb)) (le_of_not_gt (hg hb ha)))

/-- Joint Haar samples drawn in the order shift, layer, kernel. -/
theorem SplitHaar.at_lifts {d : Model} (S : SplitHaar d) {B : ℝ × Phase → Prop}
    (h : ∀ᵐ u ∂axis.prod d.haar, B u) :
    ∀ᵐ a ∂S.shifts, ∀ᵐ x ∂axis, ∀ᵐ z ∂S.kernel, B (x, a+z) := by
  let := S.shifts_on.prob
  let := S.kernel_on.prob
  let : IsProbabilityMeasure axis := isProbabilityMeasure_expMeasure one_pos
  have e₁ := (measurePreserving_swap (μ := S.shifts) (ν := axis)).prod
    (MeasurePreserving.id S.kernel)
  have e₂ := measurePreserving_prodAssoc axis S.shifts S.kernel
  have e₃ := (MeasurePreserving.id axis).prod S.add
  exact Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod
    ((e₃.comp (e₂.comp e₁)).quasiMeasurePreserving.ae h))

/-- The anchor from two independent shift samples is 2a-b. Its conditional law
given the source is still Haar on the shift group. -/
private theorem SplitHaar.ordered_anchors {d : Model} {e : Bool → ℕ → ℕ} (S : SplitHaar d)
    (he : AvoidingPartition e) (hd : d.Full e) (c : Bool) {R : Phase → ℝ} (hR : Measurable R)
    (hgraph : ∀ᵐ u ∂(d.law : Measure Entry), u.2.1 = c →
      project d.ordinaryCoordinate u.1.2 ∈ commonDomain d c →
      u.2.2 = R (project d.ordinaryCoordinate u.1.2)) :
    ∀ᵐ x ∂axis, ∀ᵐ z ∂S.kernel, ∀ᵐ a ∂S.shifts, ∀ᵐ b ∂S.shifts,
      ordinaryProjection d a ∈ commonDomain d c → ordinaryProjection d b ∈ commonDomain d c →
      R (ordinaryProjection d a) < R (ordinaryProjection d b) →
        weight d.law d.haar c (x,a+z) + weight d.law d.haar c (2*x,b+(z+z)) ≤ 1 := by
  let μ := S.shifts
  let ν := S.kernel
  let : IsProbabilityMeasure μ := S.shifts_on.prob
  let : IsProbabilityMeasure ν := S.kernel_on.prob
  let : IsProbabilityMeasure d.haar := (model_haar hd.1).prob
  let : IsProbabilityMeasure axis := isProbabilityMeasure_expMeasure one_pos
  let r := ordinaryProjection d
  let D := commonDomain d c
  let W := weight d.law d.haar c
  let T (v : ℝ × Phase) (h : Phase) := (2*v.1, v.2+v.2-h)
  let test (v : ℝ × Phase) (h : Phase) := r v.2 ∈ D → r (T v h).2 ∈ D →
    R (r v.2) < R (r (T v h).2) → W v + W (T v h) ≤ 1
  have hD : MeasurableSet D := Submission.Lib.RankInheritance.measurableSet_common
  have hr : Measurable r := (continuous_ordinaryProjection d).measurable
  have hW : Measurable W := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hT : Measurable (fun p : (ℝ × Phase) × Phase ↦ T p.1 p.2) :=
    (measurable_fst.fst.const_mul 2).prodMk ((measurable_fst.snd.add measurable_fst.snd).sub measurable_snd)
  have htest : MeasurableSet {p : (ℝ × Phase) × Phase | test p.1 p.2} :=
    ((hr.comp measurable_fst.snd) hD).imp (((hr.comp hT.snd) hD).imp
      ((measurableSet_lt (hR.comp (hr.comp measurable_fst.snd)) (hR.comp (hr.comp hT.snd))).imp
        (measurableSet_le ((hW.comp measurable_fst).add (hW.comp hT)) measurable_const)))
  have h : ∀ᵐ p ∂(axis.prod d.haar).prod μ, test p.1 p.2 :=
    (Measure.ae_prod_iff_ae_ae htest).mpr ((Measure.ae_ae_comm htest).mpr
      (S.shifts_on.support.mono fun _ hh ↦ ordered_at_shift he hd hh hR hgraph))
  have hassoc := (measurePreserving_prodAssoc axis d.haar μ).symm MeasurableEquiv.prodAssoc
  have hx := Measure.ae_ae_of_ae_prod (hassoc.quasiMeasurePreserving.ae h)
  have hs : MeasurePreserving (fun p : (Phase × Phase) × Phase ↦
      (p.1.2 + p.1.1, p.1.2+p.1.2-p.2)) ((ν.prod μ).prod μ) (d.haar.prod μ) := by
    apply (S.add.comp measurePreserving_swap).skew_product (g := fun za b ↦ za.2+za.2-b)
      ((measurable_fst.snd.add measurable_fst.snd).sub measurable_snd)
    filter_upwards [(quasiMeasurePreserving_snd (μ := ν)).ae S.shifts_on.support] with za ha
    exact (S.shifts_on.sub_left (AddSubgroup.isClosed_topologicalClosure _).measurableSet
      ((shiftGroup d).add_mem ha ha)).map_eq
  filter_upwards [hx] with x h
  have h' := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae h))
  filter_upwards [h', S.kernel_on.support] with z hz hzK
  filter_upwards [hz] with a ha
  filter_upwards [ha] with b hb
  have he : a+z+(a+z)-(a+a-b) = b+(z+z) := by abel
  have hrz : r z = 0 := hzK.2
  change r (a+z) ∈ D → r (a+z+(a+z)-(a+a-b)) ∈ D →
    R (r (a+z)) < R (r (a+z+(a+z)-(a+a-b))) →
    W (x,a+z) + W (2*x,a+z+(a+z)-(a+a-b)) ≤ 1 at hb
  simpa only [he, map_add, hrz, add_zero] using hb

theorem measurableSet_ae_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} [SFinite μ] {p : α × β → Prop} (hp : MeasurableSet {v | p v}) :
    MeasurableSet {a | ∀ᵐ b ∂μ, p (a,b)} := by
  exact (measurable_measure_prodMk_left (ν := μ) hp.compl) (measurableSet_singleton 0)

/-- There is no overlap of pure common colour under doubling about a typical lift. -/
theorem SplitHaar.no_overlap {d : Model} {e : Bool → ℕ → ℕ} (S : SplitHaar d)
    (he : AvoidingPartition e) (hd : d.Full e) (c : Bool) :
    ∀ᵐ a ∂S.shifts, ∀ᵐ x ∂axis, ∀ᵐ z ∂S.kernel, ordinaryProjection d a ∈ commonDomain d c →
      ¬(weight d.law d.haar c (x,a+z) = 1 ∧ weight d.law d.haar c (2*x,a+(z+z)) = 1) := by
  let := S.shifts_on.prob
  let := S.kernel_on.prob
  let : IsProbabilityMeasure axis := isProbabilityMeasure_expMeasure one_pos
  let r := ordinaryProjection d
  let D := commonDomain d c
  let W := weight d.law d.haar c
  have hW : Measurable W := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hr : Measurable r := (continuous_ordinaryProjection _).measurable
  obtain ⟨R, hR, hD, hn, hgraph⟩ := common_rank_graph hd c
  have hi : IsFactor d d id := ⟨by change id '' _ = _; rw [image_id], rfl, fun _ _ _ ↦ rfl⟩
  have hRnull (t : ℝ) : ∀ᵐ a ∂S.shifts, r a ∈ D → R (r a) ≠ t := by
    have hn' := (ae_restrict_iff' hD).mp (measure_eq_zero_iff_ae_notMem.mp (hn t))
    exact (S.residue_preserving hd.1 hd.1 hi).quasiMeasurePreserving.ae hn'
  let test (xz : ℝ × Phase) (a : Phase) := r a ∈ D →
    ¬ (W (xz.1,a+xz.2) = 1 ∧ W (2*xz.1,a+(xz.2+xz.2)) = 1)
  have ht : MeasurableSet {p : (ℝ × Phase) × Phase | test p.1 p.2} := by
    apply ((hr.comp measurable_snd) hD).imp
    exact ((measurableSet_eq_fun (hW.comp (measurable_fst.fst.prodMk
      (measurable_snd.add measurable_fst.snd))) measurable_const).inter
      (measurableSet_eq_fun (hW.comp ((measurable_fst.fst.const_mul 2).prodMk
        (measurable_snd.add (measurable_fst.snd.add measurable_fst.snd)))) measurable_const)).compl
  suffices h : ∀ᵐ x ∂axis, ∀ᵐ z ∂S.kernel, ∀ᵐ a ∂S.shifts, test (x,z) a by
    have hflat := (Measure.ae_prod_iff_ae_ae (measurableSet_ae_section ht)).mpr h
    exact ((Measure.ae_ae_comm ht).mp hflat).mono (fun _ ↦ Measure.ae_ae_of_ae_prod)
  filter_upwards [S.ordered_anchors he hd c hR hgraph] with x hx
  filter_upwards [hx] with z hcomp
  let B := {a : Phase | r a ∈ D ∧ W (x,a+z) = 1 ∧ W (2*x,a+(z+z)) = 1}
  have hB : MeasurableSet B := (hr hD).inter ((measurableSet_eq_fun
    (hW.comp (measurable_const.prodMk (measurable_add_const z))) measurable_const).inter
    (measurableSet_eq_fun (hW.comp (measurable_const.prodMk (measurable_add_const (z+z)))) measurable_const))
  have hbad : ∀ᵐ a ∂S.shifts, a ∉ B := by
    apply null_ordered_square hB (hR.comp hr)
      (fun t ↦ (hRnull t).mono fun a ha hb ↦ ha hb.1)
    filter_upwards [hcomp] with a ha
    filter_upwards [ha] with b hab
    intro has hbs hord
    have hw₁ : W (x,a+z) = 1 := has.2.1
    have hw₂ : W (2*x,b+(z+z)) = 1 := hbs.2.2
    have hle := hab has.1 hbs.1 hord
    change W (x,a+z) + W (2*x,b+(z+z)) ≤ 1 at hle
    linarith
  exact hbad.mono fun a ha hD hw ↦ ha ⟨hD,hw⟩

end Submission.Obl.E197__affine_complement_of_mixed_layer_ranks
