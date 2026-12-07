import Submission.SingularExcision.CoverQuasiIso

/-!
# Cover-relative singular chains

This file defines cover-relative chain complexes as cokernels, proves their naturality, and
compares them with ordinary relative singular chains. For open covers, the comparison is a
quasi-isomorphism.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

universe u v w

/-! ## Cover subcomplex inclusions and relative chains -/

lemma boundedBySubcomplexInclusion_naturality (R : Type u) [Ring R] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (covX : Set (Set X)) (covY : Set (Set Y))
    (H : ∀ s, s ∈ covX → ∃ t, t ∈ covY ∧ f '' s ⊆ t) :
    boundedBySubcomplexInclusion R covX ≫ (singularChainComplex R).map f =
      boundedBySubcomplexMap R f covX covY H ≫
        boundedBySubcomplexInclusion R covY := by
  ext n : 2
  ext x
  rfl

/-- The chain map from the pullback-cover subcomplex of the source of a pair to the cover
subcomplex of its target. -/
def boundedByPullbackChainInclusion (R : Type u) [Ring R]
    (i : Arrow TopCat.{u}) (cov : Set (Set i.right)) :
    boundedBySubcomplex R (pullbackFamilyOfSets cov i.hom) ⟶
      boundedBySubcomplex R cov :=
  boundedBySubcomplexMap R i.hom (pullbackFamilyOfSets cov i.hom) cov
    (by
      rintro s ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      exact Set.image_preimage_subset i.hom t)

lemma pullbackFamilyOfSets_refines (R : Type u) [Ring R]
    {X A Y B : TopCat.{u}} (i : A ⟶ X) (j : B ⟶ Y)
    (g : A ⟶ B) (f : X ⟶ Y) (w : g ≫ j = i ≫ f)
    (cov : Set (Set X)) (cov' : Set (Set Y))
    (H : ∀ S, S ∈ cov → ∃ T, T ∈ cov' ∧ f '' S ⊆ T) :
    ∀ s, s ∈ pullbackFamilyOfSets cov i →
      ∃ t, t ∈ pullbackFamilyOfSets cov' j ∧ g '' s ⊆ t := by
  rintro s ⟨S, hS, rfl⟩
  rcases H S hS with ⟨T, hT, hfST⟩
  refine ⟨j ⁻¹' T, ⟨T, hT, rfl⟩, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  change j (g x) ∈ T
  have hwx : j (g x) = f (i x) := by
    exact ConcreteCategory.congr_hom w x
  rw [hwx]
  exact hfST ⟨i x, hx, rfl⟩

lemma boundedByPullbackChainInclusion_naturality (R : Type u) [Ring R]
    (i j : Arrow TopCat.{u}) (w : i ⟶ j)
    (cov : Set (Set i.right)) (cov' : Set (Set j.right))
    (H : ∀ S, S ∈ cov → ∃ T, T ∈ cov' ∧ w.right '' S ⊆ T) :
    boundedBySubcomplexMap R w.left
        (pullbackFamilyOfSets cov i.hom)
        (pullbackFamilyOfSets cov' j.hom)
        (pullbackFamilyOfSets_refines R i.hom j.hom w.left w.right w.w cov cov' H) ≫
      boundedByPullbackChainInclusion R j cov' =
    boundedByPullbackChainInclusion R i cov ≫
      boundedBySubcomplexMap R w.right cov cov' H := by
  delta boundedByPullbackChainInclusion
  rw [boundedBySubcomplexMap_comp, boundedBySubcomplexMap_comp]
  congr 1
  exact w.w

/-- The relative chain complex formed from chains subordinate to a cover. -/
def singularChainComplexOfPairUnderCover (R : Type u) [Ring R]
    (i : Arrow TopCat.{u}) (cov : Set (Set i.right)) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  cokernel (boundedByPullbackChainInclusion R i cov)

/-- The map on cover-relative chain complexes induced by a map of pairs and a cover refinement. -/
def singularChainComplexOfPairUnderCoverMap (R : Type u) [Ring R]
    {i j : Arrow TopCat.{u}} (w : i ⟶ j)
    (cov : Set (Set i.right)) (cov' : Set (Set j.right))
    (H : ∀ s, s ∈ cov → ∃ t, t ∈ cov' ∧ w.right '' s ⊆ t) :
    singularChainComplexOfPairUnderCover R i cov ⟶
      singularChainComplexOfPairUnderCover R j cov' :=
  cokernel.map
    (boundedByPullbackChainInclusion R i cov)
    (boundedByPullbackChainInclusion R j cov')
    (boundedBySubcomplexMap R w.left
      (pullbackFamilyOfSets cov i.hom)
      (pullbackFamilyOfSets cov' j.hom)
      (pullbackFamilyOfSets_refines R i.hom j.hom w.left w.right w.w cov cov' H))
    (boundedBySubcomplexMap R w.right cov cov' H)
    (boundedByPullbackChainInclusion_naturality R i j w cov cov' H).symm

/-- The comparison from the cover-relative chain complex of a pair to its ordinary relative
singular chain complex. -/
def
    singularChainComplexOfPairUnderCoverComparison
    (R : Type u) [Ring R] (i : Arrow TopCat.{u}) (cov : Set (Set i.right)) :
    singularChainComplexOfPairUnderCover R i cov ⟶
      (singularChainComplexOfPair R).obj i :=
  cokernel.map
    (boundedByPullbackChainInclusion R i cov)
    ((singularChainComplex R).map i.hom)
    (boundedBySubcomplexInclusion R (pullbackFamilyOfSets cov i.hom))
    (boundedBySubcomplexInclusion R cov)
    (boundedBySubcomplexInclusion_naturality R i.hom
      (pullbackFamilyOfSets cov i.hom) cov
      (by
        rintro s ⟨t, ht, rfl⟩
        exact ⟨t, ht, Set.image_preimage_subset i.hom t⟩)).symm

set_option backward.defeqAttrib.useBackward true in
lemma
    singularChainComplexOfPairUnderCoverComparison_naturality
    (R : Type u) [Ring R] {i j : Arrow TopCat.{u}} (w : i ⟶ j)
    (cov : Set (Set i.right)) (cov' : Set (Set j.right))
    (H : ∀ s, s ∈ cov → ∃ t, t ∈ cov' ∧ w.right '' s ⊆ t) :
    singularChainComplexOfPairUnderCoverMap R w cov cov' H ≫
        singularChainComplexOfPairUnderCoverComparison R j cov' =
      singularChainComplexOfPairUnderCoverComparison R i cov ≫
        (singularChainComplexOfPair R).map w := by
  dsimp [singularChainComplexOfPair,
    singularChainComplexOfPairUnderCoverMap,
    singularChainComplexOfPairUnderCoverComparison]
  apply cokernel.map_desc
  rw [Category.assoc, cokernel.π_desc, ← Category.assoc,
    boundedBySubcomplexInclusion_naturality R w.right cov cov' H,
    Category.assoc]
  all_goals (rw [← Category.assoc, ← Functor.map_comp, ← w.w, Functor.map_comp,
    Category.assoc, cokernel.condition]; try simp)

lemma cokernelMap_quasiIso_of_quasiIso_of_mono
    {R : Type u} [Ring R] {A B X Y : ChainComplex (ModuleCat.{u} R) ℕ}
    (i : A ⟶ X) (j : B ⟶ Y) [Mono i] [Mono j]
    (g : A ⟶ B) (f : X ⟶ Y) [QuasiIso g] [QuasiIso f]
    (w : g ≫ j = i ≫ f) :
    QuasiIso (cokernel.map i j g f w.symm) := by
  let φ : ShortComplex.cokernelSequence i ⟶ ShortComplex.cokernelSequence j :=
    { τ₁ := g
      τ₂ := f
      τ₃ := cokernel.map i j g f w.symm
      comm₁₂ := w
      comm₂₃ := by
        change f ≫ cokernel.π j =
          cokernel.π i ≫ cokernel.map i j g f w.symm
        rw [cokernel.π_desc] }
  have hS₁ : (ShortComplex.cokernelSequence i).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.cokernelSequence_exact i)
      (by change Mono i; infer_instance)
      (by change Epi (cokernel.π i); infer_instance)
  have hS₂ : (ShortComplex.cokernelSequence j).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.cokernelSequence_exact j)
      (by change Mono j; infer_instance)
      (by change Epi (cokernel.π j); infer_instance)
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS₁ hS₂
    (by simpa [φ]) (by simpa [φ])

set_option linter.style.haveILetI false in
lemma singularChainComplexOfPairUnderCoverComparison_quasiIso
    (R : Type u) [Ring R] (i : Arrow TopCat.{u})
    (hi : Function.Injective i.hom) (cov : Set (Set i.right))
    (hsource : QuasiIso (boundedBySubcomplexInclusion R (pullbackFamilyOfSets cov i.hom)))
    (htarget : QuasiIso (boundedBySubcomplexInclusion R cov)) :
    QuasiIso (singularChainComplexOfPairUnderCoverComparison R i cov) := by
  letI : Mono (boundedByPullbackChainInclusion R i cov) := by
    unfold boundedByPullbackChainInclusion
    apply boundedBySubcomplexMap_mono
    exact hi
  letI : Mono ((singularChainComplex R).map i.hom) := by
    apply HomologicalComplex.mono_of_mono_f
    intro n
    rw [ModuleCat.mono_iff_injective]
    exact singularChainComplex_map_injective R i.hom hi n
  letI : QuasiIso (boundedBySubcomplexInclusion R (pullbackFamilyOfSets cov i.hom)) := hsource
  letI : QuasiIso (boundedBySubcomplexInclusion R cov) := htarget
  let w := boundedBySubcomplexInclusion_naturality R i.hom
    (pullbackFamilyOfSets cov i.hom) cov
    (by
      rintro s ⟨t, ht, rfl⟩
      exact ⟨t, ht, Set.image_preimage_subset i.hom t⟩)
  exact cokernelMap_quasiIso_of_quasiIso_of_mono
    (boundedByPullbackChainInclusion R i cov)
    ((singularChainComplex R).map i.hom)
    (boundedBySubcomplexInclusion R
      (pullbackFamilyOfSets cov i.hom))
    (boundedBySubcomplexInclusion R cov) w

/-- For an open cover, the cover-relative chain complex of a pair computes its ordinary relative
singular chains.  This is the form used by the simplex-boundary comparison. -/
lemma
    singularChainComplexOfPairUnderCoverComparison_quasiIso_of_openCover
    (R : Type) [CommRing R] (i : Arrow TopCat)
    (hi : Function.Injective i.hom) (cov : Set (Set i.right))
    (covOpen : ∀ s, s ∈ cov → IsOpen s)
    (hcov : ⋃₀ cov = Set.univ) :
    QuasiIso
      (singularChainComplexOfPairUnderCoverComparison R i cov) :=
  singularChainComplexOfPairUnderCoverComparison_quasiIso
    R i hi cov
    (boundedBySubcomplexInclusion_quasiIso_of_openCover R
      (pullbackFamilyOfSets cov i.hom)
      (pullbackFamilyOfSets_isOpen cov covOpen i.hom.hom)
      (pullbackFamilyOfSets_covers cov i.hom hcov))
    (boundedBySubcomplexInclusion_quasiIso_of_openCover R cov covOpen hcov)

end

end Submission.SingularExcision
