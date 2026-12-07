import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.OpenChart
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Opposite Limits TotalPresheaf
universe u
noncomputable section
variable {S X Y Z : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
namespace OpenChart
def ofElement {P : Scheme.{u}} (p : Element F P)
    (inj : ∀ Y : Scheme.{u}, Function.Injective (fun f : Y ⟶ P => restrict F f p))
    (loc : ∀ {Y : Scheme.{u}}, Element F Y → Y.Opens)
    (fac : ∀ {Y Z : Scheme.{u}} (g : Z ⟶ Y) (a : Element F Y),
      (∃ f : Z ⟶ P, restrict F f p = restrict F g a) ↔ Set.range g ⊆ (loc a).1) :
    OpenChart F where
  space := Over.mk p.base
  value := p.value
  injective V f h eq := Over.OverMorphism.ext (inj V.left <| (restrict_element F f _).trans
    ((congrArg (element F V) eq).trans (restrict_element F h _).symm))
  locus {T} a := loc (element F T a)
  factors {T V} g a := by
    change _ ↔ Set.range g.left ⊆ (loc (element F T a)).1
    rw [← fac g.left (element F T a)]
    constructor
    · rintro ⟨f,h⟩
      exact ⟨f.left,(restrict_element F f _).trans
        ((congrArg (element F V) h).trans (restrict_element F g _).symm)⟩
    · rintro ⟨f,h⟩
      let k : V ⟶ Over.mk p.base := Over.homMk f ((congrArg Element.base h).trans g.w)
      exact ⟨k,element_inj F V <| (restrict_element F k _).symm.trans (h.trans (restrict_element F g _))⟩
variable (H : OpenChart F)
def locusMap (a : Element F Y) : (H.locus a.value : Scheme) ⟶ H.space.left :=
  ((H.restrict_factors (H.locus a.value).ι a).mpr (by simp)).choose
theorem locusMap_spec (a : Element F Y) :
    restrict F (H.locusMap a) H.universal = restrict F (H.locus a.value).ι a :=
  ((H.restrict_factors (H.locus a.value).ι a).mpr (by simp)).choose_spec
theorem locus_restrict (g : Z ⟶ Y) (a : Element F Y) :
    H.locus (restrict F g a).value = g ⁻¹ᵁ H.locus a.value := by
  ext z
  let e := Z.fromSpecResidueField z
  have er : Set.range e = {z} := Scheme.range_fromSpecResidueField ..
  change z ∈ (H.locus (restrict F g a).value).1 ↔ g z ∈ (H.locus a.value).1
  rw [← Set.singleton_subset_iff, ← er, ← H.restrict_factors, restrict_comp]
  rw [H.restrict_factors]
  change Set.range (g ∘ e) ⊆ _ ↔ _
  rw [Set.range_comp, er, Set.image_singleton, Set.singleton_subset_iff]
def subchart (U : H.space.left.Opens) : OpenChart F :=
  ofElement (restrict F U.ι H.universal)
    (fun Z f g eq => (cancel_mono U.ι).mp <| H.restrict_injective Z <| by
      simpa only [← restrict_comp] using eq)
    (fun a => (H.locus a.value).ι ''ᵁ (H.locusMap a ⁻¹ᵁ U))
    (fun {Y Z} g a => by
      let V := H.locus a.value
      let j := V.ι
      let k := H.locusMap a
      have spec : restrict F k H.universal = restrict F j a := H.locusMap_spec a
      constructor
      · rintro ⟨f,h⟩
        rw [restrict_comp] at h
        have inc : Set.range g ⊆ Set.range j := by
          rw [Scheme.Opens.range_ι]; exact (H.restrict_factors g a).mp ⟨_,h⟩
        let z := IsOpenImmersion.lift j g inc
        have zj : z ≫ j = g := IsOpenImmersion.lift_fac ..
        have zk : z ≫ k = f ≫ U.ι := H.restrict_injective Z
          (by change restrict F (z ≫ k) _ = _; rw [← restrict_comp, spec, restrict_comp, zj]; exact h.symm)
        rintro _ ⟨w,rfl⟩
        exact ⟨z w, show k (z w) ∈ U from (congr($(zk) w)) ▸ (f w).property, congr($(zj) w)⟩
      · intro inc
        have inc' : Set.range g ⊆ Set.range j := inc.trans (Set.image_subset_range _ _)
        let z := IsOpenImmersion.lift j g inc'
        have zj : z ≫ j = g := IsOpenImmersion.lift_fac ..
        have zi : Set.range (z ≫ k) ⊆ Set.range U.ι := by
          rw [Scheme.Opens.range_ι]
          rintro _ ⟨w,rfl⟩
          obtain ⟨v,hv,h⟩ := inc ⟨w,rfl⟩
          have e : v = z w := j.isOpenEmbedding.injective (h.trans (congr($(zj) w)).symm)
          change k (z w) ∈ U
          rw [← e]
          exact hv
        refine ⟨IsOpenImmersion.lift U.ι (z ≫ k) zi, ?_⟩
        rw [restrict_comp, IsOpenImmersion.lift_fac, ← restrict_comp, spec, restrict_comp, zj])
theorem subchart_universal (U : H.space.left.Opens) :
    (H.subchart U).universal = restrict F U.ι H.universal := rfl
end OpenChart
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
