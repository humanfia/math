import Submission.Lib.GraphingTools.Partial
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Group

namespace Submission.Obl.DeploymentSubdivision

open MeasureTheory Set

variable {Γ X : Type} [Group Γ] [Countable Γ] [MeasurableSpace X]
  [MulAction Γ X] {μ : Measure X}

def freeLocus (Γ : Type) [Group Γ] {X : Type} [MulAction Γ X] : Set X :=
  {x | ∀ g : Γ, g • x = x → g = 1}

theorem freeLocus_invariant {x : X} (hx : x ∈ freeLocus Γ) (a : Γ) :
    a • x ∈ freeLocus Γ := by
  intro g hg
  have hc : (a⁻¹ * g * a) • x = x := by
    simpa only [mul_smul, hg, inv_smul_smul]
  have he := hx _ hc
  calc
    g = a * (a⁻¹ * g * a) * a⁻¹ := by group
    _ = 1 := by rw [he]; group

theorem measurableSet_freeLocus [MeasurableEq X] (hμ : FixedPrice.IsPMPAction Γ μ) :
    MeasurableSet (freeLocus Γ : Set X) := by
  have he : (freeLocus Γ : Set X) = ⋂ g : Γ, {x | g • x = x → g = 1} := by
    ext x
    simp only [freeLocus, mem_setOf_eq, mem_iInter]
  rw [he]
  apply MeasurableSet.iInter
  intro g
  by_cases hg : g = 1
  · simp [hg]
  · have hm := (measurableSet_eq_fun (hμ g).measurable measurable_id).compl
    convert hm using 1 <;> ext x <;> simp [hg]

/-- The action on its pointwise free invariant locus. -/
def freeAction : MulAction Γ (freeLocus Γ : Set X) where
  smul g x := ⟨g • x.1, freeLocus_invariant x.2 g⟩
  one_smul x := Subtype.ext (one_smul Γ x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

noncomputable def freeMeasure (μ : Measure X) : Measure (freeLocus Γ : Set X) :=
  μ.comap Subtype.val

theorem freeMeasure_probability [MeasurableEq X] [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) (hf : FixedPrice.IsEssentiallyFree Γ μ) :
    IsProbabilityMeasure (freeMeasure (Γ := Γ) μ) := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_freeLocus hμ)).isProbabilityMeasure_comap
  rw [Subtype.range_coe]
  exact hf

theorem freeMeasure_coe [MeasurableEq X] (hμ : FixedPrice.IsPMPAction Γ μ)
    (hf : FixedPrice.IsEssentiallyFree Γ μ) :
    MeasurePreserving (Subtype.val : ↥(freeLocus Γ : Set X) → X)
      (freeMeasure (Γ := Γ) μ) μ := by
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [freeMeasure, map_comap_subtype_coe (measurableSet_freeLocus hμ)]
  exact Measure.restrict_eq_self_of_ae_mem hf

theorem freeMeasure_action [MeasurableEq X] (hμ : FixedPrice.IsPMPAction Γ μ)
    (hf : FixedPrice.IsEssentiallyFree Γ μ) :
    letI := freeAction (Γ := Γ) (X := X)
    FixedPrice.IsPMPAction Γ (freeMeasure (Γ := Γ) μ) := by
  letI := freeAction (Γ := Γ) (X := X)
  intro g
  have hm : Measurable (fun x : (freeLocus Γ : Set X) => g • x) :=
    ((hμ g).measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hm, ?_⟩
  apply (MeasurableEmbedding.subtype_coe (measurableSet_freeLocus hμ)).map_injective
  rw [Measure.map_map measurable_subtype_coe hm]
  change Measure.map ((fun x : X => g • x) ∘ Subtype.val) _ = _
  rw [← Measure.map_map (hμ g).measurable measurable_subtype_coe,
    (freeMeasure_coe hμ hf).map_eq, (hμ g).map_eq]

/-- A measurable total extension of the inverse inclusion into the conull locus. -/
noncomputable def freeRetract [MeasurableEq X] [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) (hf : FixedPrice.IsEssentiallyFree Γ μ) :
    X → (freeLocus Γ : Set X) := by
  classical
  have hn : (freeLocus Γ : Set X).Nonempty := by
    obtain ⟨x, hx⟩ := hf.exists
    exact ⟨x, hx⟩
  exact fun x => ⟨if x ∈ freeLocus Γ then x else hn.choose, by
    split_ifs with hx
    · exact hx
    · exact hn.choose_spec⟩

theorem freeRetract_coe [MeasurableEq X] [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) (hf : FixedPrice.IsEssentiallyFree Γ μ)
    (x : (freeLocus Γ : Set X)) : freeRetract hμ hf x = x := by
  classical
  apply Subtype.ext
  simp only [freeRetract, if_pos x.property]

theorem measurable_freeRetract [MeasurableEq X] [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) (hf : FixedPrice.IsEssentiallyFree Γ μ) :
    Measurable (freeRetract hμ hf) := by
  classical
  apply Measurable.subtype_mk
  exact measurable_id.ite (measurableSet_freeLocus hμ) measurable_const

end Submission.Obl.DeploymentSubdivision
