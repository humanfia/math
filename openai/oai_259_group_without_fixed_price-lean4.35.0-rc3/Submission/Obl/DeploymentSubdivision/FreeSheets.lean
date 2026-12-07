import Submission.Obl.DeploymentSubdivision.FreeLocus
import Submission.Obl.DeploymentSubdivision.Sheets

namespace Submission.Obl.DeploymentSubdivision

open MeasureTheory Set

variable {Γ I X : Type} [Group Γ] [Countable Γ] [Fintype I]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace X] [MeasurableEq X] [MulAction Γ X]
  {μ : Measure X}

/-- Projection of finite free-locus sheets into the original action space. -/
def freeProjection (a : I → Γ) (z : I × (freeLocus Γ : Set X)) : X :=
  a z.1 • z.2.1

theorem measurable_freeProjection (hμ : FixedPrice.IsPMPAction Γ μ) (a : I → Γ) :
    Measurable (freeProjection (X := X) a) := by
  apply measurable_from_prod_countable_right
  intro r
  exact (hμ (a r)).measurable.comp measurable_subtype_coe

theorem freeProjection_mem (a : I → Γ) (z : I × (freeLocus Γ : Set X)) :
    freeProjection a z ∈ freeLocus Γ := freeLocus_invariant z.2.2 (a z.1)

theorem freeProjection_image (a : I → Γ) (r : I) :
    freeProjection (X := X) a '' sheet r univ = freeLocus Γ := by
  ext x
  constructor
  · rintro ⟨z, _, rfl⟩
    exact freeProjection_mem a z
  · intro hx
    refine ⟨(r, ⟨(a r)⁻¹ • x, freeLocus_invariant hx (a r)⁻¹⟩), ⟨rfl, mem_univ _⟩, ?_⟩
    exact smul_inv_smul (a r) x

/-- A total measurable inverse to a single free sheet. -/
noncomputable def freeSection [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) (hf : FixedPrice.IsEssentiallyFree Γ μ)
    (a : I → Γ) (r : I) (x : X) : I × (freeLocus Γ : Set X) :=
  (r, freeRetract hμ hf ((a r)⁻¹ • x))

theorem measurable_freeSection [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) (hf : FixedPrice.IsEssentiallyFree Γ μ)
    (a : I → Γ) (r : I) : Measurable (freeSection hμ hf a r) :=
  measurable_const.prodMk ((measurable_freeRetract hμ hf).comp (hμ (a r)⁻¹).measurable)

theorem freeSection_invOn [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) (hf : FixedPrice.IsEssentiallyFree Γ μ)
    (a : I → Γ) (r : I) :
    InvOn (freeSection hμ hf a r) (freeProjection a) (sheet r univ)
      (freeProjection a '' sheet r univ) := by
  have hl : LeftInvOn (freeSection hμ hf a r) (freeProjection a) (sheet r univ) := by
    rintro ⟨s, x⟩ ⟨hs, _⟩
    have he : s = r := hs
    subst s
    simp only [freeSection, freeProjection, inv_smul_smul, freeRetract_coe]
  refine ⟨hl, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  rw [hl hz]

theorem freeProjection_sheet_preserving [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) (hf : FixedPrice.IsEssentiallyFree Γ μ)
    (a : I → Γ) (r : I) :
    letI := freeMeasure_probability hμ hf
    MeasurePreserving (freeProjection a)
      ((sheetMeasure (I := I) (freeMeasure (Γ := Γ) μ)).restrict (sheet r univ))
      (μ.restrict (freeProjection a '' sheet r univ)) := by
  letI := freeMeasure_probability hμ hf
  refine ⟨measurable_freeProjection hμ a, ?_⟩
  rw [sheetMeasure_restrict, Measure.restrict_univ,
    Measure.map_map (measurable_freeProjection hμ a) measurable_prodMk_left,
    freeProjection_image]
  have he : μ.restrict (freeLocus Γ : Set X) = μ :=
    Measure.restrict_eq_self_of_ae_mem hf
  rw [he]
  exact ((hμ (a r)).comp (freeMeasure_coe hμ hf)).map_eq

/-- The finite product sheets supply all the geometric data in the frozen statement. -/
theorem free_sheets [Nonempty I] [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) (hf : FixedPrice.IsEssentiallyFree Γ μ)
    (a : I → Γ) :
    letI := freeMeasure_probability hμ hf
    ∃ (m : ℕ) (D : Fin m → Set (I × (freeLocus Γ : Set X)))
      (V : Fin m → X → I × (freeLocus Γ : Set X)),
      (Measurable (freeProjection (X := X) a) ∧ (∀ r, MeasurableSet (D r)) ∧
      (⋃ r, D r) = univ ∧ Pairwise (fun r s => Disjoint (D r) (D s)) ∧
      (∀ r, MeasurableSet (freeProjection a '' D r) ∧ Measurable (V r) ∧
        InvOn (V r) (freeProjection a) (D r) (freeProjection a '' D r) ∧
        MeasurePreserving (freeProjection a)
          ((sheetMeasure (I := I) (freeMeasure (Γ := Γ) μ)).restrict (D r))
          (μ.restrict (freeProjection a '' D r)))) ∧
      (∀ᵐ x ∂μ, ∃ z : I × (freeLocus Γ : Set X), freeProjection a z = x) ∧
      (∀ (z : I × (freeLocus Γ : Set X)) (g : Γ),
        g • freeProjection a z = freeProjection a z → g = 1) ∧
      (∀ (z : I × (freeLocus Γ : Set X)) (g : Γ),
        ∃ w, freeProjection a w = g • freeProjection a z) := by
  classical
  letI := freeMeasure_probability hμ hf
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let D : Fin (Fintype.card I) → Set (I × (freeLocus Γ : Set X)) :=
    fun r => sheet (e r) univ
  refine ⟨Fintype.card I, D, fun r => freeSection hμ hf a (e r),
    ⟨measurable_freeProjection hμ a, fun r => measurableSet_sheet _ MeasurableSet.univ,
      ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro z
    exact mem_iUnion.mpr ⟨e.symm z.1, ⟨by simp, mem_univ _⟩⟩
  · intro r s hrs
    apply disjoint_left.mpr
    intro z hz hr
    have hzr : z.1 = e r := hz.1
    have hzs : z.1 = e s := hr.1
    exact hrs (e.injective (hzr.symm.trans hzs))
  · intro r
    exact ⟨by rw [freeProjection_image]; exact measurableSet_freeLocus hμ,
      measurable_freeSection hμ hf a (e r), freeSection_invOn hμ hf a (e r),
      freeProjection_sheet_preserving hμ hf a (e r)⟩
  · filter_upwards [hf] with x hx
    have hx' : x ∈ freeProjection a '' sheet (Classical.arbitrary I) univ := by
      rwa [freeProjection_image]
    obtain ⟨z, _, hz⟩ := hx'
    exact ⟨z, hz⟩
  · intro z g hg
    exact freeProjection_mem a z g hg
  · intro z g
    have hx : g • freeProjection a z ∈
        freeProjection a '' sheet (Classical.arbitrary I) univ := by
      rw [freeProjection_image]
      exact freeLocus_invariant (freeProjection_mem a z) g
    obtain ⟨w, _, hw⟩ := hx
    exact ⟨w, hw⟩

/-- Subgroup orbit pullbacks on the free locus agree with pullbacks into the original space. -/
theorem free_pullback_iff (K : Subgroup Γ) (a : I → Γ)
    (z w : I × (freeLocus Γ : Set X)) :
    letI := freeAction (Γ := Γ) (X := X)
    (pullback K a).r z w ↔ ∃ g ∈ K, freeProjection a z = g • freeProjection a w := by
  letI := freeAction (Γ := Γ) (X := X)
  constructor
  · rintro ⟨g, hg, he⟩
    exact ⟨g, hg, congrArg Subtype.val he⟩
  · rintro ⟨g, hg, he⟩
    exact ⟨g, hg, Subtype.ext he⟩

end Submission.Obl.DeploymentSubdivision
