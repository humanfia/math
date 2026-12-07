-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Stalks.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.DerivedHomology
import Mathlib.Topology.Sheaves.Sheafify

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}}

/-- Vanishing on arbitrarily small neighborhoods suffices for stalk vanishing;
the presheaf need not already be a sheaf. -/
theorem presheafStalk_isZero_of_neighborhood_values
    (P : X.Presheaf (ModuleCat.{0} K)) (x : X)
    (hP : ∀ (V : Opens X), x ∈ V →
      ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧ IsZero (P.obj (op U))) :
    IsZero (P.stalk x) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply _root_.subsingleton_of_forall_eq 0
  intro s
  obtain ⟨V, hxV, t, rfl⟩ := P.exists_germ_eq s
  obtain ⟨U, hxU, hUV, hz⟩ := hP V hxV
  have ht : P.map (homOfLE hUV).op t = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
  rw [← P.germ_res_apply (homOfLE hUV) x hxU t, ht, map_zero]

/-- The canonical sheafification unit induces an isomorphism on actual module
stalks. This uses Mathlib's sheafification adjunction, with no new choice. -/
def moduleSheafificationStalkIso (P : X.Presheaf (ModuleCat.{0} K)) (x : X) :
    TopCat.Presheaf.stalk
      ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj P).obj x ≅
      P.stalk x := by
  letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} K) P
  exact (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P))).symm

variable [T2Space X] [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))]
    [HasDerivedCategory (ModuleCat.{0} K)]

attribute [local instance] compactDualHomologyPresheafAdditive

/-- Actual compact-support vanishing on a neighborhood basis gives actual
cohomology-stalk vanishing for the native derived compact dual. -/
theorem rawDerivedCompactDualHomologyStalk_isZero_of_local_compactCohomology
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) (x : X) (r : ℤ)
    (h : ∀ (V : Opens X), x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧
      IsZero (compactDerivedSectionCohomology U (DerivedCategory.Plus.Q.obj L) (-r))) :
    IsZero (TopCat.Presheaf.stalk
      ((DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).obj
        (rawDerivedCompactDual.obj (op (DerivedCategory.Plus.Q.obj L)))).obj x) := by
  let P : X.Presheaf (ModuleCat.{0} K) :=
    ((contravariantComplexFunctor compactDualPresheafFunctor).obj (op L.obj)).homology r
  have hz : IsZero (P.stalk x) := by
    apply presheafStalk_isZero_of_neighborhood_values P x
    intro V hxV
    obtain ⟨U, hxU, hUV, hU⟩ := h V hxV
    exact ⟨U, hxU, hUV,
      compactDualPresheafHomologyNativeValue_isZero L hL U r hU⟩
  exact hz.of_iso
    ((TopCat.Sheaf.forget (ModuleCat.{0} K) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).mapIso
        (rawDerivedCompactDualHomologySheafificationIso L hL r) ≪≫
      moduleSheafificationStalkIso P x)

/-- The same local vanishing criterion holds for any native bounded-below
derived object, using an actual injective representative. -/
theorem rawDerivedCompactDualHomologyStalk_isZero
    (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K))) (x : X) (r : ℤ)
    (h : ∀ (V : Opens X), x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧
      IsZero (compactDerivedSectionCohomology U A (-r))) :
    IsZero (TopCat.Presheaf.stalk
      ((DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).obj
        (rawDerivedCompactDual.obj (op A))).obj x) := by
  obtain ⟨b, hb⟩ := A.property
  letI : A.IsGE b := (A.isGE_ι_obj_iff b).mp hb
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso A b
  let L := (InjectiveObject.ι (X.Sheaf (ModuleCat.{0} K))).mapCochainComplexPlus.obj I
  have hL (n : ℤ) : TopCat.Sheaf.IsFlasque (L.obj.X n) := by
    letI : Injective (L.obj.X n) :=
      inferInstanceAs (Injective ((InjectiveObject.ι _).obj (I.obj.X n)))
    exact injectiveSheaf_isFlasque (L.obj.X n)
  have hz := rawDerivedCompactDualHomologyStalk_isZero_of_local_compactCohomology
    L hL x r (by
      intro V hxV
      obtain ⟨U, hxU, hUV, hU⟩ := h V hxV
      refine ⟨U, hxU, hUV, hU.of_iso ?_⟩
      exact (compactDerivedSections U ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) (-r)).mapIso e)
  exact hz.of_iso
    ((TopCat.Sheaf.forget (ModuleCat.{0} K) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).mapIso
      ((DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).mapIso
        (rawDerivedCompactDual.mapIso e.op)))

/-- Neighborhoodwise compact-support vanishing at every point detects
vanishing of an entire actual compact-dual cohomology sheaf. -/
theorem rawDerivedCompactDualHomology_isZero_of_local_compactCohomology
    (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K))) (r : ℤ)
    (h : ∀ (x : X) (V : Opens X), x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧
      IsZero (compactDerivedSectionCohomology U A (-r))) :
    IsZero ((DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).obj
      (rawDerivedCompactDual.obj (op A))) := by
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  exact fun x => rawDerivedCompactDualHomologyStalk_isZero A x r (h x)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
