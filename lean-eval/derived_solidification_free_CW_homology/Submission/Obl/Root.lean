import Mathlib
import Submission.Helpers
import ChallengeDeps
import Submission.Seed.LeanCondensed.Projects.ClassicalSolidification
import Submission.Seed.LeanCondensed.Projects.DerivedSolid
import Submission.Obl.dsol_d1_derived_left_adjoint
import Submission.Obl.dsol_d2_left_adjoint_is_left_derived
import Submission.Obl.dsol_m_cw_comparison
import Submission.Obl.dsol_h_homology
/-!
# Derived solidification of free CW complexes

This challenge is extracted from the LeanCondensed project
<https://github.com/dagurtomas/LeanCondensed>, which develops the theory of light condensed
mathematics of Clausen–Scholze in Lean.  The target statement is the comparison theorem for a Hausdorff
CW complex `X`: the homology of the derived solidification of the free light condensed abelian group
on `X` is integral singular homology.

Mathlib's `Topology.CWComplex` does not include a Hausdorff assumption. We require it separately:
without it, the CW predicate admits non-Hausdorff spaces for which the comparison fails.

The non-`sorry` part of this file develops, using only Mathlib, the definition of
*light solid abelian groups*: a light condensed abelian group `A` is solid if the map
`1 - shift` on the free light condensed abelian group `P = ℤ[ℕ∪{∞}]/ℤ[∞]` induces an isomorphism
on internal homs into `A`.  The full subcategory `Solid` of solid objects is closed under limits,
kernels, cokernels and finite products, hence abelian, and the inclusion into light condensed
abelian groups is exact, so it induces a functor on derived categories.

The `sorry`ed declarations (the holes of this multi-hole problem) are:

* `solidification` — the solidification functor `LightCondAb ⥤ Solid`;
* `solidification_additive` — additivity of the solidification functor;
* `solidificationAdjunction` — solidification is left adjoint to the inclusion;
* `derivedSolidification` — the derived solidification functor
  `DerivedCategory LightCondAb ⥤ DerivedCategory Solid`;
* `derivedSolidificationCounit` — the comparison map exhibiting `derivedSolidification` as a
  functor under degreewise solidification;
* `derivedSolidification_isLeftDerivedFunctor` — `derivedSolidification` is the total left
  derived functor of degreewise solidification;
* `derivedSolidificationAdjunction` — derived solidification is left adjoint to the derived
  inclusion;
* `derivedSolidificationFreeCWFunctor` — the functor on CW complexes whose values are the derived
  inclusion of the derived solidification of the free light condensed abelian group;
* `derivedSolidificationFreeCWFunctorSpec` — an isomorphism identifying
  `derivedSolidificationFreeCWFunctor` with the expected composite functor;
* `derivedSolidification_free_CW_derivedNatIso` — naturally in a CW complex `X`, the derived
  inclusion of the derived solidification of `ℤ[X]` is isomorphic in the derived category of light
  condensed abelian groups to the integral singular chain complex of `X`, viewed as a complex of
  discrete light condensed abelian groups with homological degree `n` placed in cohomological
  degree `-n`, this is the main challenge;
* `derivedSolidification_free_CW_homologyIso` — for a CW complex `X`, the homology of the derived
  solidification of `ℤ[X]` is integral singular homology (the derived category is cohomologically
  indexed, so the `n`-th singular homology group appears in degree `-n`);
* `derivedSolidification_free_CW_homology` — the theorem form of the previous isomorphism.

All holes must be filled compatibly: the adjunctions and derived functor property pin down
`solidification` and `derivedSolidification` up to natural isomorphism, so the final derived
comparison theorem and its pointwise homology form have their intended mathematical content.

Note that the LeanCondensed project contains significant progress towards some of the earlier holes
in this challenge.
-/



namespace Submission

open _root_.LightCondensed
open _root_.LightCondensed.Solid
open _root_.LightCondensed.Solid.CWTopCat
open _root_.LightProfinite
open CategoryTheory Limits LightProfinite OnePoint LightCondensed MonoidalCategory MonoidalClosed

noncomputable section

namespace LightProfinite



end LightProfinite

namespace LightCondensed



























/-- The class expressing that a light condensed abelian group is solid. -/
abbrev IsSolid (A : LightCondAb) := isSolid.Is A



namespace Solid



































/-- **Hole 1.** The solidification functor, left adjoint to the inclusion of solid objects. -/
def solidification : LightCondAb ⥤ Solid := _root_.LightCondensed.Solid.lcSolidification

/-- **Hole 2.** The solidification functor is additive.  (This follows from the adjunction of the
next hole, but is needed as an instance to state the holes below.) -/
instance solidification_additive : solidification.Additive :=
  _root_.LightCondensed.Solid.lcSolidificationAdjunction.left_adjoint_additive

/-- **Hole 3.** The solidification adjunction: solidification is left adjoint to the inclusion of
solid objects in light condensed abelian groups. -/
def solidificationAdjunction : solidification ⊣ isSolid.ι :=
  _root_.LightCondensed.Solid.lcSolidificationAdjunction

/-- **Hole 4.** The derived solidification functor. -/
def derivedSolidification : DLightCondAb ⥤ DSolid :=
  haveI : derivedInclusion.IsRightAdjoint := _root_.Submission.dsol_d1_derived_left_adjoint
  derivedInclusion.leftAdjoint

/-- **Hole 5.** The comparison map from derived solidification to degreewise solidification. -/
def derivedSolidificationCounit :
    DerivedCategory.Q ⋙ derivedSolidification ⟶
      solidification.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  Classical.choose (_root_.Submission.dsol_d2_left_adjoint_is_left_derived
      solidification solidificationAdjunction derivedSolidification
      (haveI : derivedInclusion.IsRightAdjoint := _root_.Submission.dsol_d1_derived_left_adjoint;
        Adjunction.ofIsRightAdjoint derivedInclusion))

/-- **Hole 6.** Derived solidification, together with the comparison map of the previous hole, is
the total left derived functor of degreewise solidification followed by localization. -/
instance derivedSolidification_isLeftDerivedFunctor :
    derivedSolidification.IsLeftDerivedFunctor derivedSolidificationCounit
      (HomologicalComplex.quasiIso LightCondAb (ComplexShape.up ℤ)) :=
  Classical.choose_spec (_root_.Submission.dsol_d2_left_adjoint_is_left_derived
      solidification solidificationAdjunction derivedSolidification
      (haveI : derivedInclusion.IsRightAdjoint := _root_.Submission.dsol_d1_derived_left_adjoint;
        Adjunction.ofIsRightAdjoint derivedInclusion))

/-- The inclusion of solid abelian groups, applied degreewise to cochain complexes. -/
abbrev inclusionComplexes :
    CochainComplex Solid ℤ ⥤ CochainComplex LightCondAb ℤ :=
  isSolid.ι.mapHomologicalComplex (ComplexShape.up ℤ)



/-- The derived inclusion is induced by applying the inclusion degreewise to complexes. -/
abbrev derivedInclusionFactors :
    DerivedCategory.Q ⋙ derivedInclusion ≅ inclusionComplexes ⋙ DerivedCategory.Q :=
  isSolid.ι.mapDerivedCategoryFactors

/-- The comparison map exhibiting `derivedInclusion` as a right derived functor of the degreewise
inclusion. -/
abbrev derivedInclusionComparison :
    inclusionComplexes ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ derivedInclusion :=
  derivedInclusionFactors.inv

/-- The exact derived inclusion is the right derived functor of the degreewise inclusion. -/
instance derivedInclusion_isRightDerivedFunctor :
    derivedInclusion.IsRightDerivedFunctor derivedInclusionComparison
      (HomologicalComplex.quasiIso Solid (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso Solid (ComplexShape.up ℤ)) derivedInclusion
    derivedInclusionFactors

/-- **Hole 7.** The derived solidification adjunction: derived solidification is left adjoint to
the derived inclusion. -/
def derivedSolidificationAdjunction : derivedSolidification ⊣ derivedInclusion :=
  haveI : derivedInclusion.IsRightAdjoint := _root_.Submission.dsol_d1_derived_left_adjoint
  Adjunction.ofIsRightAdjoint derivedInclusion











/-- The integral singular chain complex of a topological space as a derived object. -/
abbrev singularChainsLightCondAbDerived (X : TopCat) : DLightCondAb :=
  singularChainsLightCondAbDerivedFunctor.obj X





namespace CWTopCat

instance (X : CWTopCat) : T2Space X.obj := X.property.1

instance (X : CWTopCat) : Topology.CWComplex (Set.univ : Set X.obj) :=
  Classical.choice X.property.2



end CWTopCat

/-! ### Holes 8–10: universes

In the challenge `CWTopCat : Type _` is universe polymorphic, so hole 8 is
`derivedSolidificationFreeCWFunctor.{u_1} : CWTopCat.{u_1} ⥤ DLightCondAb`, while holes 9 and 10
(and everything after them) use it at `CWTopCat.{0}`, because `freeLightCondAbOfTopFunctor` and the
singular chains are functors on `TopCat.{0}`. Hole 8 is therefore defined uniformly in `u_1`: when
`UnivLE.{u_1, 0}` holds (exactly `u_1 = 0`), it is the expected composite after moving the space to
universe `0` with `Shrink`; otherwise (no universe-`0` free light condensed abelian group exists on
a space of a larger universe) it is a constant functor. The case split is on a statement about the
universes alone, not on each space, so both branches are functors. At `u_1 = 0` the `Shrink`
detour is naturally homeomorphic to the identity, which gives hole 9 without any child. -/

universe u_1

/-- Moving a space of universe `u_1` to universe `0` along `equivShrink`, under `UnivLE.{u_1, 0}`
(true for `u_1 = 0`). -/
def dsolShrinkTopCat [UnivLE.{u_1, 0}] : TopCat.{u_1} ⥤ TopCat.{0} where
  obj X := TopCat.of (Shrink.{0} X)
  map {X Y} f := TopCat.ofHom
    ⟨fun x => Shrink.homeomorph Y (f.hom ((Shrink.homeomorph X).symm x)),
      (Shrink.homeomorph Y).continuous.comp (f.hom.continuous.comp (Shrink.homeomorph X).symm.continuous)⟩
  map_id X := by ext x; simp
  map_comp f g := by ext x; simp

/-- In universe `0` the `Shrink` detour is naturally isomorphic to the identity. -/
def dsolShrinkTopCatIso : dsolShrinkTopCat.{0} ≅ 𝟭 TopCat.{0} :=
  NatIso.ofComponents (fun X => (TopCat.isoOfHomeo (Shrink.homeomorph X)).symm)
    (fun {X Y} f => by
      ext x
      exact (Shrink.homeomorph Y).symm_apply_apply (f.hom ((Shrink.homeomorph X).symm x)))

open Classical in
/-- **Hole 8.** The functor sending a Hausdorff CW complex to the derived inclusion of the derived
solidification of the free light condensed abelian group on it. -/
def derivedSolidificationFreeCWFunctor : CWTopCat.{u_1} ⥤ DLightCondAb :=
  if h : UnivLE.{u_1, 0} then
    CWTopCat.toTopCat ⋙ (haveI := h; dsolShrinkTopCat) ⋙ freeLightCondAbOfTopFunctor ⋙
      DerivedCategory.singleFunctor LightCondAb 0 ⋙ derivedSolidification ⋙ derivedInclusion
  else
    (Functor.const CWTopCat.{u_1}).obj
      ((DerivedCategory.singleFunctor LightCondAb 0).obj (freeLightCondAbOfTop (TopCat.of PUnit)))

/-- Under `UnivLE.{u_1, 0}`, hole 8 is the expected composite after the `Shrink` detour. -/
theorem derivedSolidificationFreeCWFunctor_eq [h : UnivLE.{u_1, 0}] :
    derivedSolidificationFreeCWFunctor.{u_1} =
      CWTopCat.toTopCat ⋙ dsolShrinkTopCat ⋙ freeLightCondAbOfTopFunctor ⋙
        DerivedCategory.singleFunctor LightCondAb 0 ⋙ derivedSolidification ⋙ derivedInclusion :=
  dite_eq_left h

/-- **Hole 9.** The specification identifying `derivedSolidificationFreeCWFunctor` with the
expected composite functor. -/
def derivedSolidificationFreeCWFunctorSpec :
    derivedSolidificationFreeCWFunctor ≅
      CWTopCat.toTopCat ⋙ freeLightCondAbOfTopFunctor ⋙ DerivedCategory.singleFunctor LightCondAb 0 ⋙
        derivedSolidification ⋙ derivedInclusion :=
  eqToIso derivedSolidificationFreeCWFunctor_eq.{0} ≪≫
    Functor.isoWhiskerLeft CWTopCat.toTopCat
      (Functor.isoWhiskerRight dsolShrinkTopCatIso
          (freeLightCondAbOfTopFunctor ⋙ DerivedCategory.singleFunctor LightCondAb 0 ⋙
            derivedSolidification ⋙ derivedInclusion) ≪≫
        Functor.leftUnitor _)



/-- **Hole 10.** The derived comparison theorem, naturally in a Hausdorff CW complex `X`: after applying
the exact derived inclusion from solid light condensed abelian groups to light condensed abelian groups,
the derived solidification of the free light condensed abelian group on `X` is the integral singular
chain complex of `X` as a derived object of light condensed abelian groups. -/
def derivedSolidification_free_CW_derivedNatIso :
    derivedSolidificationFreeCWFunctor ≅ singularChainsLightCondAbCWDerivedFunctor :=
  derivedSolidificationFreeCWFunctorSpec ≪≫ Classical.choice
    (_root_.Submission.dsol_m_cw_comparison derivedSolidification derivedSolidificationAdjunction)

/-- The pointwise component of `derivedSolidification_free_CW_derivedNatIso`. -/
def derivedSolidification_free_CW_derivedIso
    (X : TopCat) [T2Space X] [Topology.CWComplex (Set.univ : Set X)] :
    derivedInclusion.obj
      (derivedSolidification.obj
        ((DerivedCategory.singleFunctor LightCondAb 0).obj (freeLightCondAbOfTop X))) ≅
      singularChainsLightCondAbDerived X :=
  (derivedSolidificationFreeCWFunctorSpec.app ⟨X, inferInstance, ⟨inferInstance⟩⟩).symm.trans
    (derivedSolidification_free_CW_derivedNatIso.app ⟨X, inferInstance, ⟨inferInstance⟩⟩)

/-- **Hole 11.** For a Hausdorff CW complex `X`, the homology of the derived solidification of the free
light condensed abelian group on `X` is integral singular homology.  Since the derived category
is cohomologically indexed, the `n`-th singular homology group occurs in degree `-n`. -/
def derivedSolidification_free_CW_homologyIso
    (X : TopCat) [T2Space X] [Topology.CWComplex (Set.univ : Set X)] (n : ℕ) :
    isSolid.ι.obj
      ((DerivedCategory.homologyFunctor Solid (-(n : ℤ))).obj
        (derivedSolidification.obj
          ((DerivedCategory.singleFunctor LightCondAb 0).obj (freeLightCondAbOfTop X)))) ≅
      singularHomologyLightCondAb X n :=
  Classical.choice
    (_root_.Submission.dsol_h_homology X _ n (derivedSolidification_free_CW_derivedIso X))

/-- **Hole 12.** The theorem form of `derivedSolidification_free_CW_homologyIso`: the derived
solidification of the free light condensed abelian group on a Hausdorff CW complex computes integral
singular homology. -/
theorem derivedSolidification_free_CW_homology
    (X : TopCat) [T2Space X] [Topology.CWComplex (Set.univ : Set X)] (n : ℕ) :
    Nonempty
      (isSolid.ι.obj
        ((DerivedCategory.homologyFunctor Solid (-(n : ℤ))).obj
          (derivedSolidification.obj
            ((DerivedCategory.singleFunctor LightCondAb 0).obj (freeLightCondAbOfTop X)))) ≅
        singularHomologyLightCondAb X n) :=
  ⟨derivedSolidification_free_CW_homologyIso X n⟩

end Solid

end LightCondensed

end

end Submission
