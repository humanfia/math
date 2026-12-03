import Submission.Obl.DeploymentSubdivision.FreeLocus
import Submission.Lib.GraphingTools.Families

namespace Submission.Obl.DeploymentSubdivision

open MeasureTheory Set
open Submission.Lib.GraphingTools

variable {Γ X A : Type} [Group Γ] [Countable Γ] [MeasurableSpace X]
  [MeasurableEq X] [MulAction Γ X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Fintype A]

/-- Translation restrictions on the invariant conull free locus. -/
noncomputable def freeFamily (hμ : FixedPrice.IsPMPAction Γ μ)
    (hf : FixedPrice.IsEssentiallyFree Γ μ) (F : A → FixedPrice.PartialPMPBij μ)
    (g : A → Γ) : A → FixedPrice.PartialPMPBij (freeMeasure (Γ := Γ) μ) := by
  letI := freeAction (Γ := Γ) (X := X)
  exact fun i => Partial.restrict (Partial.translation (freeMeasure_action hμ hf) (g i))
    (Subtype.val ⁻¹' (F i).dom) ((F i).measurableSet_dom.preimage measurable_subtype_coe)

theorem freeFamily_cost (hμ : FixedPrice.IsPMPAction Γ μ)
    (hf : FixedPrice.IsEssentiallyFree Γ μ) (F : A → FixedPrice.PartialPMPBij μ)
    (g : A → Γ) (i : A) :
    freeMeasure (Γ := Γ) μ (freeFamily hμ hf F g i).dom = μ (F i).dom := by
  change freeMeasure (Γ := Γ) μ (univ ∩ (Subtype.val ⁻¹' (F i).dom)) = _
  rw [univ_inter]
  exact (freeMeasure_coe hμ hf).measure_preimage (F i).measurableSet_dom.nullMeasurableSet

theorem freeFamily_translation (hμ : FixedPrice.IsPMPAction Γ μ)
    (hf : FixedPrice.IsEssentiallyFree Γ μ) (F : A → FixedPrice.PartialPMPBij μ)
    (g : A → Γ) :
    letI := freeAction (Γ := Γ) (X := X)
    ∀ i x, (freeFamily hμ hf F g i).toFun x = g i • x := by
  intro i x
  rfl

theorem freeFamily_generates (hμ : FixedPrice.IsPMPAction Γ μ)
    (hf : FixedPrice.IsEssentiallyFree Γ μ) (F : A → FixedPrice.PartialPMPBij μ)
    (g : A → Γ)
    (ht : ∀ i x, x ∈ (F i).dom → (F i).toFun x = g i • x)
    (hgen : ∀ (x : X) (a : Γ), FixedPrice.Graphing.Rel (Families.ofCountable F) x (a • x)) :
    letI := freeAction (Γ := Γ) (X := X)
    ∀ (x : (freeLocus Γ : Set X)) (a : Γ),
      FixedPrice.Graphing.Rel (Families.ofCountable (freeFamily hμ hf F g)) x (a • x) := by
  classical
  letI := freeAction (Γ := Γ) (X := X)
  let r := freeRetract hμ hf
  let G := Families.ofCountable (freeFamily hμ hf F g)
  have hs : ∀ x y, FixedPrice.Graphing.Step (Families.ofCountable F) x y →
      FixedPrice.Graphing.Rel G (r x) (r y) := by
    intro x y h
    obtain ⟨i, hx, he⟩ := (Families.step_ofCountable F x y).mp h
    have hy : y = g i • x := he.symm.trans (ht i x hx)
    by_cases hxf : x ∈ freeLocus Γ
    · have hyf : y ∈ freeLocus Γ := hy ▸ freeLocus_invariant hxf (g i)
      have hrx : r x = ⟨x, hxf⟩ := freeRetract_coe hμ hf ⟨x, hxf⟩
      have hry : r y = ⟨y, hyf⟩ := freeRetract_coe hμ hf ⟨y, hyf⟩
      rw [hrx, hry]
      refine Relation.EqvGen.rel _ _ ((Families.step_ofCountable _ _ _).mpr
        ⟨i, ⟨mem_univ _, hx⟩, ?_⟩)
      exact Subtype.ext hy.symm
    · have hyf : y ∉ freeLocus Γ := by
        intro hyf
        have hz := freeLocus_invariant hyf (g i)⁻¹
        rw [hy, inv_smul_smul] at hz
        exact hxf hz
      have hr : r x = r y := by
        apply Subtype.ext
        simp only [r, freeRetract, if_neg hxf, if_neg hyf]
      rw [hr]
      exact Relation.EqvGen.refl _
  have hp : ∀ x y, FixedPrice.Graphing.Rel (Families.ofCountable F) x y →
      FixedPrice.Graphing.Rel G (r x) (r y) := by
    intro x y h
    induction h with
    | rel x y h => exact hs x y h
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  intro x a
  have hh := hp x (a • (x : X)) (hgen x a)
  change FixedPrice.Graphing.Rel G (r (x : X)) (r ((a • x : (freeLocus Γ : Set X)) : X)) at hh
  simpa only [r, freeRetract_coe] using hh

end Submission.Obl.DeploymentSubdivision
