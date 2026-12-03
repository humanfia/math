import Submission.Obl.br3_ren_wang.PointReweighting
import Submission.Lib.BR3PacketFinite.InformationRepayment

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω A B : Type*} [Fintype Ω]

/-- Every finite observation of a uniform image law agrees with the
corresponding uniform law on the actual selected image. The old atom
space may contain arbitrary zero atoms outside that selected image. -/
theorem uniform_image_expectation (q : Ω → ℝ) (f : Ω → A) (E : Finset A)
    (himage : E ⊆ univ.image f)
    (hpush : ∀ a, fiberMass q f a = if a ∈ E then 1 / (E.card : ℝ) else 0)
    (g : A → ℝ) :
    (∑ ω, q ω * g (f ω)) = ∑ a ∈ E, (1 / (E.card : ℝ)) * g a := by
  let S := univ.image f
  let F : Ω → S := fun ω => ⟨f ω, mem_image_of_mem f (mem_univ ω)⟩
  have hfib (a : S) : fiberMass q F a = fiberMass q f a.1 := by
    unfold fiberMass
    apply sum_congr rfl
    intro ω _
    have he : F ω = a ↔ f ω = a.1 := by simp only [F, Subtype.ext_iff]
    simp only [he]
  have hh := fiber_sum_mul q F (fun a : S => g a.1)
  change (∑ a : S, fiberMass q F a * g a.1) = ∑ ω, q ω * g (f ω) at hh
  rw [← hh]
  simp_rw [hfib, hpush]
  have hs : (∑ a : S, (if a.1 ∈ E then 1 / (E.card : ℝ) else 0) * g a.1) =
      ∑ a ∈ S, (if a ∈ E then 1 / (E.card : ℝ) else 0) * g a :=
    sum_coe_sort S (fun a => (if a ∈ E then 1 / (E.card : ℝ) else 0) * g a)
  rw [hs]
  calc
    _ = ∑ a ∈ S.filter (fun a => a ∈ E), (1 / (E.card : ℝ)) * g a := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a ha
      split_ifs <;> simp
    _ = _ := by
      have he : S.filter (fun a => a ∈ E) = E :=
        filter_mem_eq_inter.trans (inter_eq_right.mpr himage)
      rw [he]

/-- The exact marginal identity for any later observation of the selected
geometric label, on its original and its new uniform sample spaces. -/
theorem uniform_image_fiberMass (q : Ω → ℝ) (f : Ω → A) (E : Finset A)
    (himage : E ⊆ univ.image f)
    (hpush : ∀ a, fiberMass q f a = if a ∈ E then 1 / (E.card : ℝ) else 0)
    (g : A → B) (b : B) :
    fiberMass q (g ∘ f) b =
      fiberMass (fun _ : E => 1 / (E.card : ℝ)) (fun a : E => g a.1) b := by
  have hh := uniform_image_expectation q f E himage hpush (fun a => if g a = b then 1 else 0)
  unfold fiberMass
  have he : (∑ a : E, if g a.1 = b then 1 / (E.card : ℝ) else 0) =
      ∑ a ∈ E, if g a = b then 1 / (E.card : ℝ) else 0 :=
    sum_coe_sort E (fun a => if g a = b then 1 / (E.card : ℝ) else 0)
  rw [he]
  simpa only [Function.comp_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul] using hh

section Measures

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace B] [Fintype B] [MeasurableSingletonClass B]

/-- Equal observed measures after the actual uniform pair pullback.
Only the finite observation alphabet needs to be a measurable space;
the geometric image labels themselves may form an infinite type. -/
theorem uniform_image_map (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (f : Ω → A) (E : Finset A) [MeasurableSpace E] [MeasurableSingletonClass E]
    (himage : E ⊆ univ.image f)
    (hpush : ∀ a, fiberMass q f a = if a ∈ E then 1 / (E.card : ℝ) else 0)
    (g : A → B) :
    (tableMeasure q).map (g ∘ f) =
      (tableMeasure (fun _ : E => 1 / (E.card : ℝ))).map (fun a : E => g a.1) := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton b),
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton b),
    tableMeasure_apply q hq,
    tableMeasure_apply (fun _ : E => 1 / (E.card : ℝ)) (fun _ => by positivity)]
  congr 1
  exact uniform_image_fiberMass q f E himage hpush g b

variable {C : Type*} [MeasurableSpace C] [Fintype C] [MeasurableSingletonClass C]

/-- Actual point--line information is unchanged under the uniform
geometric image law, including when the old atom law has zeros. -/
theorem uniform_image_mutualInformation (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (f : Ω → A) (E : Finset A) [MeasurableSpace E] [MeasurableSingletonClass E]
    (himage : E ⊆ univ.image f)
    (hpush : ∀ a, fiberMass q f a = if a ∈ E then 1 / (E.card : ℝ) else 0)
    (g : A → B) (h : A → C) :
    mutualInformation (tableMeasure q) (g ∘ f) (h ∘ f) =
      mutualInformation (tableMeasure (fun _ : E => 1 / (E.card : ℝ)))
        (fun a : E => g a.1) (fun a : E => h a.1) := by
  have h₁ := uniform_image_map q hq f E himage hpush g
  have h₂ := uniform_image_map q hq f E himage hpush h
  have h₃ := uniform_image_map q hq f E himage hpush (fun a => (g a, h a))
  unfold mutualInformation entropy
  simp only [Function.comp_def] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃]

end Measures

end Submission.Obl.br3_ren_wang.WeightedChart
