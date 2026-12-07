import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_point_graded_hom_recognition

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

variable {C : Type*} [Category* C] [Abelian C]

/-- A map from a projective to cohomology lifts to a map of cochain complexes. -/
theorem projective_to_homology_lifts (K : CochainComplex C ℤ) (q : ℤ)
    (P : C) [Projective P] (a : P ⟶ K.homology q) :
    ∃ f : (CochainComplex.singleFunctor C q).obj P ⟶ K,
      (singleObjHomologySelfIso (ComplexShape.up ℤ) q P).inv ≫ homologyMap f q = a := by
  let b : P ⟶ K.cycles q := Projective.factorThru a (K.homologyπ q)
  let f : (CochainComplex.singleFunctor C q).obj P ⟶ K :=
    mkHomFromSingle (b ≫ K.iCycles q) (by intros; simp)
  have hc : (singleObjCyclesSelfIso (ComplexShape.up ℤ) q P).inv ≫ cyclesMap f q = b := by
    apply (cancel_mono (K.iCycles q)).mp
    rw [Category.assoc, cyclesMap_i, ← Category.assoc, singleObjCyclesSelfIso_inv_iCycles]
    dsimp only [f]
    rw [mkHomFromSingle_f]
    simp
  refine ⟨f, ?_⟩
  rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc, homologyπ_naturality,
    ← Category.assoc, hc]
  exact Projective.factorThru_comp a (K.homologyπ q)

/-- Vanishing derived maps from a projective single detect all maps to cohomology. -/
theorem derived_projective_to_homology_zero [HasDerivedCategory C]
    (A : DerivedCategory C) (q : ℤ) (P : C) [Projective P]
    (h : Subsingleton ((DerivedCategory.singleFunctor C q).obj P ⟶ A))
    (a : P ⟶ (DerivedCategory.homologyFunctor C q).obj A) : a = 0 := by
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) A
  have hK : ∀ a : P ⟶ K.homology q, a = 0 := by
    intro a
    obtain ⟨f, hf⟩ := projective_to_homology_lifts K q P a
    have hQ : DerivedCategory.Q.map f = 0 := by
      apply (cancel_mono e.hom).mp
      simpa using h.elim (DerivedCategory.Q.map f ≫ e.hom) 0
    have hH : (DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map f) = 0 := by
      rw [hQ, Functor.map_zero]
    have hn := (DerivedCategory.homologyFunctorFactors C q).hom.naturality f
    dsimp at hn
    have hmap : homologyMap f q = 0 := by
      apply (cancel_epi ((DerivedCategory.homologyFunctorFactors C q).hom.app
        ((CochainComplex.singleFunctor C q).obj P))).mp
      rw [comp_zero]
      simpa only [hH, zero_comp, comp_zero, homologyFunctor_map] using hn.symm
    simpa only [hmap, comp_zero] using hf.symm
  let v : K.homology q ≅ (DerivedCategory.homologyFunctor C q).obj A :=
    ((DerivedCategory.homologyFunctorFactors C q).app K).symm ≪≫
      (DerivedCategory.homologyFunctor C q).mapIso e
  apply (cancel_mono v.inv).mp
  simpa only [zero_comp] using hK (a ≫ v.inv)

/-- The same projective detection in the bounded-below derived category. -/
theorem plus_projective_to_homology_zero [HasDerivedCategory C]
    (A : DerivedCategory.Plus C) (q : ℤ) (P : C) [Projective P]
    (h : Subsingleton ((DerivedCategory.Plus.singleFunctor C q).obj P ⟶ A))
    (a : P ⟶ (DerivedCategory.Plus.homologyFunctor C q).obj A) : a = 0 := by
  apply derived_projective_to_homology_zero (DerivedCategory.Plus.ι.obj A) q P
    (a := a)
  constructor
  intro f g
  let u := (DerivedCategory.Plus.singleFunctorιIso C q).app P
  have hh := h.elim (DerivedCategory.Plus.ι.preimage (u.hom ≫ f))
    (DerivedCategory.Plus.ι.preimage (u.hom ≫ g))
  apply (cancel_epi u.hom).mp
  simpa only [Functor.map_preimage] using congrArg (fun t => DerivedCategory.Plus.ι.map t) hh

end
end Submission.Obl.hs304_point_graded_hom_recognition
