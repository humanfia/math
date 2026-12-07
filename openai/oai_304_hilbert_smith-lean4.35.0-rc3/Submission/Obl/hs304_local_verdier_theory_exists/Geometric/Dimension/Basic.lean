-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/Basic.lean.
-- Original source attributions are retained below.
import Submission.Lib.HS304SheafWitt
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Topology.Sheaves.Abelian

/-!
# Sheaf cohomology as derived global sections, with its long exact sequence

`H q X F` is the degree `q` cohomology of the actual derived direct image of `F`
(in degree zero) to the one-point space, read as a real vector space through the
stalk at the point. A short exact sequence of sheaves gives the usual long exact
sequence, stated elementwise.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Pretriangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The distinguished triangle in the bounded below derived category attached to a
short exact sequence, placed in degree zero. -/
def plusSingleTriangle {S : ShortComplex C} (hS : S.ShortExact) :
    Triangle (DerivedCategory.Plus C) :=
  Triangle.mk ((DerivedCategory.Plus.singleFunctor C 0).map S.f)
    ((DerivedCategory.Plus.singleFunctor C 0).map S.g)
    (DerivedCategory.Plus.ι.preimage
      (((DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₃) ≫ hS.singleδ ≫
        ((DerivedCategory.Plus.singleFunctorιIso C 0).inv.app S.X₁)⟦(1 : ℤ)⟧' ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app _))

/-- Its image in the unbounded derived category is the usual single triangle. -/
def plusSingleTriangleIso {S : ShortComplex C} (hS : S.ShortExact) :
    DerivedCategory.Plus.ι.mapTriangle.obj (plusSingleTriangle hS) ≅ hS.singleTriangle := by
  refine Triangle.isoMk _ _ ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₁)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₂)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₃) ?_ ?_ ?_
  · exact (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality S.f
  · exact (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality S.g
  · dsimp only [plusSingleTriangle, Triangle.mk, Functor.mapTriangle_obj]
    rw [Functor.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj, Category.id_comp,
      Iso.app_hom, ShortComplex.ShortExact.singleTriangle_mor₃]
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]

theorem plusSingleTriangle_distinguished {S : ShortComplex C} (hS : S.ShortExact) :
    plusSingleTriangle hS ∈ distTriang (DerivedCategory.Plus C) :=
  isomorphic_distinguished _ hS.singleTriangle_distinguished _ (plusSingleTriangleIso hS)

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

local instance dimDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

abbrev pt : TopCat.{0} := TopCat.of PUnit.{1}

def toPt (X : TopCat.{0}) : X ⟶ pt := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

/-- Derived global sections, as the actual derived direct image to a point. -/
def RΓ (X : TopCat.{0}) : RealSheaf X ⥤ Ambient pt :=
  DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ⋙ derivedPush (toPt X)

/-- Sections of a sheaf on the point, read as a stalk. -/
def ptStalk : RealSheaf pt ⥤ ModuleCat.{0} ℝ :=
  TopCat.Sheaf.forget (ModuleCat.{0} ℝ) pt ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) (PUnit.unit : pt)

/-- Sheaf cohomology in degree `q`. -/
def H (q : ℤ) (X : TopCat.{0}) : RealSheaf X ⥤ ModuleCat.{0} ℝ :=
  RΓ X ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf pt) q ⋙ ptStalk

scoped instance : ptStalk.Additive := by
  dsimp [ptStalk]; infer_instance

scoped instance : PreservesFiniteLimits ptStalk := by
  dsimp [ptStalk]; infer_instance

scoped instance : PreservesFiniteColimits ptStalk := by
  have : ptStalk.IsLeftAdjoint := by dsimp [ptStalk]; infer_instance
  infer_instance

scoped instance : ptStalk.PreservesHomology := inferInstance

local instance derivedPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Additive := by
  dsimp [derivedPush]; infer_instance

local instance derivedPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]; infer_instance

local instance derivedPushTriangulated {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).IsTriangulated := by
  dsimp [derivedPush]; infer_instance

/-- The triangle of derived global sections attached to a short exact sequence. -/
def rΓTriangle {X : TopCat.{0}} {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact) :
    Triangle (Ambient pt) :=
  (derivedPush (toPt X)).mapTriangle.obj (plusSingleTriangle hS)

theorem rΓTriangle_distinguished {X : TopCat.{0}} {S : ShortComplex (RealSheaf X)}
    (hS : S.ShortExact) : rΓTriangle hS ∈ distTriang (Ambient pt) :=
  (derivedPush (toPt X)).map_distinguished _ (plusSingleTriangle_distinguished hS)

variable {X : TopCat.{0}} {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact)

/-- The connecting map of the long exact cohomology sequence. -/
def Hδ (q q' : ℤ) (h : q + 1 = q') : (H q X).obj S.X₃ ⟶ (H q' X).obj S.X₁ :=
  ptStalk.map ((DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).homologySequenceδ
    (rΓTriangle hS) q q' h)

scoped instance (q : ℤ) : (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) q).Additive := by
  dsimp [DerivedCategory.Plus.homologyFunctor]; infer_instance

scoped instance (q : ℤ) : (H q X).Additive := by
  dsimp [H, RΓ]; infer_instance

theorem ptStalk_comp_zero {A B D : RealSheaf pt} (f : A ⟶ B) (g : B ⟶ D) (h : f ≫ g = 0)
    (x : ptStalk.obj A) : ptStalk.map g (ptStalk.map f x) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← ptStalk.map_comp, h, ptStalk.map_zero]
  rfl

include hS in
theorem H_exact₂ (q : ℤ) (y : (H q X).obj S.X₂) (hy : (H q X).map S.g y = 0) :
    ∃ x : (H q X).obj S.X₁, (H q X).map S.f x = y := by
  have := ((DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).homologySequence_exact₂ _
    (rΓTriangle_distinguished hS) q).map ptStalk
  exact (ShortComplex.moduleCat_exact_iff _).1 this y hy

theorem H_exact₃ (q q' : ℤ) (h : q + 1 = q') (y : (H q X).obj S.X₃) (hy : Hδ hS q q' h y = 0) :
    ∃ x : (H q X).obj S.X₂, (H q X).map S.g x = y := by
  have := ((DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).homologySequence_exact₃ _
    (rΓTriangle_distinguished hS) q q' h).map ptStalk
  exact (ShortComplex.moduleCat_exact_iff _).1 this y hy

theorem H_exact₁ (q q' : ℤ) (h : q + 1 = q') (y : (H q' X).obj S.X₁)
    (hy : (H q' X).map S.f y = 0) : ∃ x : (H q X).obj S.X₃, Hδ hS q q' h x = y := by
  have := ((DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).homologySequence_exact₁ _
    (rΓTriangle_distinguished hS) q q' h).map ptStalk
  exact (ShortComplex.moduleCat_exact_iff _).1 this y hy

theorem H_comp_δ (q q' : ℤ) (h : q + 1 = q') (x : (H q X).obj S.X₂) :
    Hδ hS q q' h ((H q X).map S.g x) = 0 := by
  have hz := (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).comp_homologySequenceδ _
    (rΓTriangle_distinguished hS) q q' h
  exact ptStalk_comp_zero _ _ hz x

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
