import Submission.Lib.PhaseFibreGeometry
import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Model

namespace Submission.Obl.E197__affine_complement_of_mixed_layer_ranks

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open Submission.Lib.RankedDilation

variable {α β : Type*} [AddCommGroup α] [MeasurableSpace α] [MeasurableAdd₂ α]
  [AddCommGroup β] [MeasurableSpace β] [MeasurableAdd₂ β]

/-- Haar probability on a subgroup, regarded as a measure on the ambient space. -/
structure HaarOn (G : AddSubgroup α) (μ : Measure α) : Prop where
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ a ∂μ, a ∈ G
  translate : ∀ a ∈ G, μ.map (fun x ↦ a + x) = μ

theorem HaarOn.unique {G : AddSubgroup α} {μ ν : Measure α} (hμ : HaarOn G μ)
    (hν : HaarOn G ν) : μ = ν := by
  let := hμ.prob
  let := hν.prob
  have h₁ := (MeasurePreserving.id μ).skew_product (g := fun x y ↦ x + y)
    measurable_add (hμ.support.mono fun x hx ↦ hν.translate x hx)
  have h₂ := (MeasurePreserving.id ν).skew_product (g := fun x y ↦ x + y)
    measurable_add (hν.support.mono fun x hx ↦ hμ.translate x hx)
  have e₁ := (measurePreserving_snd.comp h₁).map_eq
  have e₂ := (measurePreserving_snd.comp (h₂.comp measurePreserving_swap)).map_eq
  change (μ.prod ν).map (fun p ↦ p.1 + p.2) = ν at e₁
  change (μ.prod ν).map (fun p ↦ p.2 + p.1) = μ at e₂
  simpa only [add_comm, e₁] using e₂.symm

theorem HaarOn.preserving {G : AddSubgroup α} {L : AddSubgroup β} {μ : Measure α}
    {ν : Measure β} (hμ : HaarOn G μ) (hν : HaarOn L ν)
    (f : α →+ β) (hf : Measurable f) (hL : MeasurableSet (L : Set β))
    (himage : f '' (G : Set α) = L) : MeasurePreserving f μ ν := by
  let := hμ.prob
  refine ⟨hf, HaarOn.unique (G := L) ⟨⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_, ?_⟩ hν⟩
  · refine (ae_map_iff hf.aemeasurable hL).mpr (hμ.support.mono ?_)
    intro a ha
    change f a ∈ (L : Set β)
    rw [← himage]
    exact mem_image_of_mem f ha
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := (show b ∈ f '' (G : Set α) from himage.symm ▸ hb)
    rw [Measure.map_map (measurable_const_add _) hf]
    change μ.map (fun x ↦ f a + f x) = _
    simp only [← map_add]
    change μ.map (f ∘ (a + ·)) = _
    rw [← Measure.map_map hf (measurable_const_add a), hμ.translate a ha]

theorem HaarOn.sub_left {G : AddSubgroup α} {μ : Measure α} [MeasurableNeg α]
    (hμ : HaarOn G μ) (hG : MeasurableSet (G : Set α)) {a : α} (ha : a ∈ G) :
    MeasurePreserving (fun z ↦ a-z) μ μ := by
  let negHom : α →+ α := -AddMonoidHom.id α
  have hi : negHom '' (G : Set α) = G := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact G.neg_mem hy
    · intro hz
      exact ⟨-z, G.neg_mem hz, neg_neg z⟩
  have hneg := hμ.preserving hμ negHom measurable_neg hG hi
  have htrans : MeasurePreserving (a + ·) μ μ := ⟨measurable_const_add _, hμ.translate _ ha⟩
  simpa [sub_eq_add_neg, Function.comp_def, negHom] using htrans.comp hneg

theorem HaarOn.prod {G : AddSubgroup α} {L : AddSubgroup β} {μ : Measure α}
    {ν : Measure β} (hμ : HaarOn G μ) (hν : HaarOn L ν) :
    HaarOn (G.prod L) (μ.prod ν) := by
  let := hμ.prob
  let := hν.prob
  refine ⟨inferInstance, ?_, ?_⟩
  · filter_upwards [quasiMeasurePreserving_fst.ae hμ.support,
      quasiMeasurePreserving_snd.ae hν.support] with p hp hq
    exact ⟨hp,hq⟩
  · rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact ((show MeasurePreserving (a + ·) μ μ from ⟨measurable_const_add _, hμ.translate a ha⟩).prod
      (show MeasurePreserving (b + ·) ν ν from ⟨measurable_const_add _, hν.translate b hb⟩)).map_eq

def projection (i : ℕ → ℕ) : Phase →+ Phase where
  toFun := project i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_projection (i : ℕ → ℕ) : Continuous (projection i) :=
  continuous_pi fun _ ↦ continuous_apply _

def shiftGroup (d : Model) : AddSubgroup Phase :=
  (AddSubgroup.zmultiples d.shift).topologicalClosure

theorem model_haar {d : Model} {e : Bool → ℕ → ℕ} (hd : d.Realizes e) : HaarOn d.group d.haar :=
  ⟨⟨hd.2.2.2.2.1⟩, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1⟩

theorem shiftGroup_le {d : Model} {e : Bool → ℕ → ℕ} (hd : d.Realizes e) :
    shiftGroup d ≤ d.group := by
  exact closure_minimal (AddSubgroup.zmultiples_le.mpr hd.2.2.2.1) hd.2.2.1

theorem factor_haar {d m : Model} {e : Bool → ℕ → ℕ} {i : ℕ → ℕ}
    (hd : d.Realizes e) (hm : m.Realizes e) (hi : IsFactor d m i) :
    MeasurePreserving (project i) d.haar m.haar :=
  (model_haar hd).preserving (model_haar hm) (projection i) (continuous_projection i).measurable
    hm.2.2.1.measurableSet hi.1

end Submission.Obl.E197__affine_complement_of_mixed_layer_ranks
