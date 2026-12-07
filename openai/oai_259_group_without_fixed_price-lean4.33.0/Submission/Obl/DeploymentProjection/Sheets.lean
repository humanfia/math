import Submission.Lib.GraphingTools.Families
import Submission.Lib.DeploymentCore.Relations
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false

namespace Submission.Obl.DeploymentProjection

open MeasureTheory Set
open Submission.Lib.GraphingTools Submission.Lib.DeploymentCore

/-- A measurable piece of an invertible measured sheet has a measurable image
of exactly the same measure. -/
theorem sheet_image {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} {P : Z → X} {V : X → Z} {D s : Set Z}
    (hP : Measurable P) (hV : Measurable V) (hD : MeasurableSet (P '' D))
    (hInv : InvOn V P D (P '' D))
    (hmp : MeasurePreserving P (ν.restrict D) (μ.restrict (P '' D)))
    (hs : MeasurableSet s) (hsD : s ⊆ D) :
    MeasurableSet (P '' s) ∧ μ (P '' s) = ν s := by
  have himage : P '' s = (P '' D) ∩ V ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsD hz, rfl⟩, by simpa only [mem_preimage, hInv.1 (hsD hz)] using hz⟩
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      exact ⟨z, by simpa only [mem_preimage, hInv.1 hz] using hx, rfl⟩
  have hmeas : MeasurableSet (P '' s) := himage ▸ hD.inter (hV hs)
  refine ⟨hmeas, ?_⟩
  have hpre : P ⁻¹' (P '' s) ∩ D = s := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, he⟩, hz⟩
      have he' : w = z := by
        calc
          w = V (P w) := (hInv.1 (hsD hw)).symm
          _ = V (P z) := congrArg V he
          _ = z := hInv.1 hz
      exact he' ▸ hw
    · intro hz
      exact ⟨⟨z, hz, rfl⟩, hsD hz⟩
  have he := hmp.measure_preimage (s := P '' s) hmeas.nullMeasurableSet
  rw [Measure.restrict_apply (hP hmeas), Measure.restrict_apply hmeas,
    hpre, inter_eq_self_of_subset_left (image_mono hsD)] at he
  exact he.symm

/-- Project a factor graphing by its source sheet and group displacement.
The output is made of restrictions of translations, and its cost is unchanged. -/
theorem project_graphing {Γ X Z : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] [MeasurableEq X] [MulAction Γ X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} (hμ : FixedPrice.IsPMPAction Γ μ)
    (K : Subgroup Γ) {m : ℕ} (D : Fin m → Set Z) (V : Fin m → X → Z) (P : Z → X)
    (hP : Measurable P) (hD : ∀ r, MeasurableSet (D r))
    (hcover : (⋃ r, D r) = univ)
    (hdisj : Pairwise (fun r s => Disjoint (D r) (D s)))
    (hSheet : ∀ r, MeasurableSet (P '' D r) ∧ Measurable (V r) ∧
      InvOn (V r) P (D r) (P '' D r) ∧
      MeasurePreserving P (ν.restrict (D r)) (μ.restrict (P '' D r)))
    (hfree : ∀ (z : Z) (g : Γ), g • P z = P z → g = 1)
    (E : FixedPrice.Graphing ν)
    (hE : ∀ n z, z ∈ (E n).dom → ∃ g ∈ K, g • P z = P ((E n).toFun z)) :
    ∃ F : FixedPrice.Graphing μ,
      (∀ n x, x ∈ (F n).dom → ∃ g ∈ K, g • x = (F n).toFun x) ∧
      (∀ z w, FixedPrice.Graphing.Step E z w → FixedPrice.Graphing.Step F (P z) (P w)) ∧
      FixedPrice.Graphing.cost F = FixedPrice.Graphing.cost E := by
  classical
  let s : ℕ → (Fin m × K) → Set Z := fun n i =>
    D i.1 ∩ {z | (i.2 : Γ) • P z = P ((E n).toFun z)}
  have hs : ∀ n i, MeasurableSet (s n i) := by
    intro n i
    exact (hD i.1).inter (measurableSet_eq_fun ((hμ (i.2 : Γ)).measurable.comp hP)
      (hP.comp (Partial.measurable (E n))))
  have hsd : ∀ n, Pairwise (fun i j => Disjoint (s n i) (s n j)) := by
    intro n i j hij
    apply disjoint_left.mpr
    intro z hi hj
    by_cases hr : i.1 = j.1
    · have hg : i.2 = j.2 := Subtype.ext
        (displacement_unique hfree hi.2.symm hj.2.symm)
      exact hij (Prod.ext hr hg)
    · exact disjoint_left.mp (hdisj hr) hi.1 hj.1
  have hsc : ∀ n, (E n).dom ⊆ ⋃ i, s n i := by
    intro n z hz
    obtain ⟨r, hr⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ z)
    obtain ⟨g, hg, he⟩ := hE n z hz
    exact mem_iUnion.mpr ⟨(r, ⟨g, hg⟩), hr, he⟩
  let A : (ℕ × (Fin m × K)) → Set X := fun p => P '' ((E p.1).dom ∩ s p.1 p.2)
  have hA : ∀ p, MeasurableSet (A p) ∧ μ (A p) = ν ((E p.1).dom ∩ s p.1 p.2) := by
    intro p
    exact sheet_image hP (hSheet p.2.1).2.1 (hSheet p.2.1).1
      (hSheet p.2.1).2.2.1 (hSheet p.2.1).2.2.2
      ((E p.1).measurableSet_dom.inter (hs p.1 p.2)) (fun _ hz => hz.2.1)
  let f : (ℕ × (Fin m × K)) → FixedPrice.PartialPMPBij μ := fun p =>
    Partial.restrict (Partial.translation hμ (p.2.2 : Γ)) (A p) (hA p).1
  have hfdom : ∀ p, (f p).dom = A p := by
    intro p
    simp only [f, Partial.restrict_dom, Partial.translation_dom, univ_inter]
  refine ⟨Families.ofCountable f, ?_, ?_, ?_⟩
  · intro n
    apply Families.forall_ofCountable (E := f)
      (P := fun φ => ∀ x ∈ φ.dom, ∃ g ∈ K, g • x = φ.toFun x)
    · intro p x hx
      exact ⟨p.2.2, p.2.2.property, rfl⟩
    · intro x hx
      exact False.elim hx
  · intro z w hzw
    obtain ⟨n, hz, he⟩ := hzw
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsc n hz)
    rw [Families.step_ofCountable]
    refine ⟨(n, i), ?_, ?_⟩
    · rw [hfdom]
      exact ⟨z, ⟨hz, hi⟩, rfl⟩
    · change (i.2 : Γ) • P z = P w
      exact hi.2.trans (congrArg P he)
  · calc
      FixedPrice.Graphing.cost (Families.ofCountable f) = ∑' p, μ (f p).dom :=
        Families.cost_ofCountable f
      _ = ∑' p : ℕ × (Fin m × K), ν ((E p.1).dom ∩ s p.1 p.2) := by
        apply tsum_congr
        intro p
        rw [hfdom, (hA p).2]
      _ = FixedPrice.Graphing.cost (Families.split E s hs) :=
        (Families.cost_ofCountable (fun p : ℕ × (Fin m × K) =>
          Partial.restrict (E p.1) (s p.1 p.2) (hs p.1 p.2))).symm
      _ = FixedPrice.Graphing.cost E := Families.cost_split E s hs hsd hsc

end Submission.Obl.DeploymentProjection
