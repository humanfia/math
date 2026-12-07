import Submission.Obl.hs304_sheet_projector_conjugacy.LocalIsometry
import Submission.Obl.hs304_sheet_projector_conjugacy.Ghosts
import Submission.Obl.hs304_regular_ball_middle_duality.Restriction
import Submission.Lib.HS304CharacterGeometry.Model

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology

noncomputable section

local instance localGhostDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance localGhostTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance localGhostRestrictionAdditive {X : TopCat.{0}} (V : Opens X) :
    (coefficientRestriction ℝ V).Additive := ⟨by intros; rfl⟩

/-- A locally zero native derived morphism induces zero on every cohomology
sheaf. The objects may have arbitrarily many nonzero cohomology degrees. -/
theorem cohomology_map_zero_of_local_restrictions {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    {X : TestSpace} {A B : LocalCategory (L X)} (f : A ⟶ B)
    (h : ∀ x : X.top, ∃ V : Opens X.top, x ∈ V ∧
      (M.restrict X (openSpace X V) (localOpenInclusion X V)
        (localOpenInclusion_open X V)).functor.map f = 0) (r : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) r).map
      ((localInclusion (L X)).map f) = 0 := by
  apply sheaf_hom_ext_of_open_restrictions
  intro x
  obtain ⟨V, hx, hV⟩ := h x
  refine ⟨V, hx, ?_⟩
  let Y := openSpace X V
  let i := localOpenInclusion X V
  let hi := localOpenInclusion_open X V
  let η := Submission.Obl.hs304_regular_ball_middle_duality.localRestrictionHomologyIso
    M X Y i hi r
  apply (cancel_epi (η.hom.app A)).mp
  have hn := η.hom.naturality f
  change (M.restrict X Y i hi).functor.map f = 0 at hV
  simp only [Functor.comp_map] at hn
  rw [hV] at hn
  have hz : (coefficientRestriction ℝ V).map
      (0 : (DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) r).obj
          ((localInclusion (L X)).obj A) ⟶
        (DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) r).obj
          ((localInclusion (L X)).obj B)) = 0 := rfl
  rw [hz, comp_zero]
  simpa only [Functor.comp_map, Functor.map_zero, comp_zero, zero_comp,
    openSheafRestriction, coefficientRestriction, i, hi, Y,
    localOpenInclusion, localOpenInclusion_open, openInclusion] using hn.symm

/-- A locally zero endomorphism is nilpotent on the bounded native category. -/
theorem nilpotent_of_local_restrictions_zero {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    {X : TestSpace} {A : LocalCategory (L X)} (f : End A)
    (h : ∀ x : X.top, ∃ V : Opens X.top, x ∈ V ∧
      (M.restrict X (openSpace X V) (localOpenInclusion X V)
        (localOpenInclusion_open X V)).functor.map f = 0) : IsNilpotent f := by
  let I := localInclusion (L X)
  obtain ⟨a, b, hbound⟩ := (L X).bounded A
  have hnil := plus_ghost_isNilpotent (I.obj A) a b hbound (I.map f)
    (cohomology_map_zero_of_local_restrictions M f h)
  exact functor_reflects_nilpotence I A f hnil

/-- The endomorphism measuring failure of a specified native map to be unitary. -/
def nativeMetricDefect {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) {X : TestSpace} (A : (M.duality X).Form)
    (u : A.obj ⟶ A.obj) : End A.obj :=
  u ≫ A.pairing.hom ≫ (M.duality X).map u ≫ A.pairing.inv - 𝟙 _

/-- A specified restriction preserving the pairing kills the metric defect. -/
theorem restrict_nativeMetricDefect_zero {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    {X Y : TestSpace} (i : C(Y.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : (M.duality X).Form) (u : A.obj ⟶ A.obj)
    (hu : let F := M.restrict X Y i hi
      let B := F.mapForm A
      F.functor.map u ≫ B.pairing.hom ≫ (M.duality Y).map (F.functor.map u) = B.pairing.hom) :
    (M.restrict X Y i hi).functor.map (nativeMetricDefect M A u) = 0 := by
  let F := (M.restrict X Y i hi).toDualityFunctor
  let a := elementaryForm (M.duality X) A
  let b := elementaryForm (M.duality Y) (F.mapForm A)
  let v := F.functor.map u
  let adj : End A.obj := a.adjoint u
  let badj : End (F.functor.obj A.obj) := b.adjoint v
  have hadj : F.functor.map adj = badj := by
    apply (cancel_mono b.pairing.hom).mp
    have h := congrArg F.functor.map (a.pairing_adjoint u)
    simp only [Functor.map_comp] at h
    change F.functor.map adj ≫
        (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) =
      badj ≫ b.pairing.hom
    calc
      _ = (F.functor.map adj ≫ F.functor.map A.pairing.hom) ≫
          (F.compare A.obj).hom := by simp only [Category.assoc]
      _ = (F.functor.map A.pairing.hom ≫ F.functor.map ((M.duality X).map u)) ≫
          (F.compare A.obj).hom := congrArg (fun q => q ≫ (F.compare A.obj).hom) h
      _ = (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) ≫
          (M.duality Y).map v := by
        rw [Category.assoc, F.naturality u, Category.assoc]
      _ = _ := (b.pairing_adjoint v).symm
  have hunit : v ≫ badj = 𝟙 _ := by
    apply (cancel_mono b.pairing.hom).mp
    rw [Category.assoc, b.pairing_adjoint, Category.id_comp]
    exact hu
  change F.functor.map (u ≫ adj - 𝟙 A.obj) = 0
  letI : F.functor.Additive := (M.restrict X Y i hi).additive
  rw [CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_id, hadj, hunit, sub_self]

/-- Local pairing preservation is sufficient for a nilpotent metric defect
on the actual bounded native category. -/
theorem nativeMetricDefect_nilpotent_of_locally_preserves {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    {X : TestSpace} (A : (M.duality X).Form) (u : A.obj ⟶ A.obj)
    (h : ∀ x : X.top, ∃ V : Opens X.top, x ∈ V ∧
      let Y := openSpace X V
      let R := M.restrict X Y (localOpenInclusion X V) (localOpenInclusion_open X V)
      let B := R.mapForm A
      R.functor.map u ≫ B.pairing.hom ≫ (M.duality Y).map (R.functor.map u) = B.pairing.hom) :
    IsNilpotent (nativeMetricDefect M A u) := by
  apply nilpotent_of_local_restrictions_zero M
  intro x
  obtain ⟨V, hx, hV⟩ := h x
  exact ⟨V, hx, restrict_nativeMetricDefect_zero M
    (localOpenInclusion X V) (localOpenInclusion_open X V) A u hV⟩

end
end Submission.Obl.hs304_sheet_projector_conjugacy
