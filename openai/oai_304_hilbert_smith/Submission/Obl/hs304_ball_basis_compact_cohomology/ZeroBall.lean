import Submission.Obl.hs304_ball_basis_compact_cohomology.Basic
import Submission.Lib.HS304TestTopology.DerivedCanonicalConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- A free module on one generator has its canonical coefficient identification. -/
def freeModuleUniqueIso (A : Type) [Unique A] :
    (ModuleCat.free ℝ).obj A ≅ ModuleCat.of ℝ ℝ where
  hom := ModuleCat.freeDesc (M := ModuleCat.of ℝ ℝ) (↾fun _ : A => (1 : ℝ))
  inv := ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ (ModuleCat.freeMk (default : A)))
  hom_inv_id := by
    apply ModuleCat.free_hom_ext
    intro a
    change (ModuleCat.freeDesc (M := ModuleCat.of ℝ ℝ) (↾fun _ : A => (1 : ℝ))) (ModuleCat.freeMk a) •
      (ModuleCat.freeMk (default : A) : (ModuleCat.free ℝ).obj A) = ModuleCat.freeMk a
    erw [ModuleCat.freeDesc_apply]
    change (1 : ℝ) • (ModuleCat.freeMk (default : A) : (ModuleCat.free ℝ).obj A) = _
    rw [one_smul]
    rw [Subsingleton.elim a default]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (ModuleCat.freeDesc (M := ModuleCat.of ℝ ℝ) (↾fun _ : A => (1 : ℝ)))
      ((1 : ℝ) • (ModuleCat.freeMk (default : A) : (ModuleCat.free ℝ).obj A)) = 1
    simp only [one_smul]
    exact ModuleCat.freeDesc_apply _ _

/-- At the top open, the free representable presheaf is the constant presheaf. -/
def freeOpenTopPresheafIso (X : TopCat.{0}) :
    (freeOpenPresheaf X).obj ⊤ ≅
      (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℝ ℝ) :=
  NatIso.ofComponents (fun U => by
    letI : Unique (U.unop ⟶ (⊤ : Opens X)) :=
      { default := homOfLE le_top
        uniq := fun _ => Subsingleton.elim _ _ }
    exact freeModuleUniqueIso _) (by
      intro U V f
      dsimp [freeOpenPresheaf, freeModuleUniqueIso]
      apply ModuleCat.free_hom_ext
      intro a
      erw [ModuleCat.comp_apply, ModuleCat.free_map_apply,
        ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
      rfl)

/-- Sheafifying the preceding identification gives the actual constant sheaf. -/
def freeOpenTopIso (X : TopCat.{0}) :
    (freeOpenSheaf X).obj ⊤ ≅ realConstant X :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat ℝ)).mapIso
    (freeOpenTopPresheafIso X)

theorem basis_zero_eq_top (U : Basis 0) : U.obj = ⊤ := by
  obtain ⟨c, r, hr, _, hU⟩ := U.property
  apply top_unique
  intro x hx
  change x ∈ (U.obj : Set (TestSpace.closedBall 0).top)
  rw [hU]
  change dist x.val c < r
  rw [Subsingleton.elim x.val c, dist_self]
  exact hr

/-- The zero-dimensional ball is homeomorphic to the specified point. -/
def zeroBallPointIso : (TestSpace.closedBall 0).top ≅ TestSpace.point.top where
  hom := toPoint _
  inv := TopCat.ofHom ⟨fun _ => ⟨0, by simp⟩, continuous_const⟩
  hom_inv_id := by
    ext x
    apply Subtype.ext
    exact Subsingleton.elim _ _
  inv_hom_id := by
    ext x
    apply Subtype.ext
    exact (Set.mem_singleton_iff.mp x.property).symm

/-- The canonical sheaf diagram on zero-dimensional basis balls is constant. -/
def zeroSheafDiagramIso :
    (basisProperty 0).ι ⋙ freeOpenSheaf (TestSpace.closedBall 0).top ≅
      (Functor.const (Basis 0)).obj (realConstant (TestSpace.closedBall 0).top) :=
  NatIso.ofComponents (fun U =>
    (freeOpenSheaf _).mapIso (eqToIso (basis_zero_eq_top U)) ≪≫ freeOpenTopIso _) (by
      intro U V f
      dsimp
      rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp]
      congr 1)

/-- The complete frozen compact-support diagram statement in dimension zero. -/
def zeroCompactDiagramIso : compactDiagram 0 ≅ (Functor.const (Basis 0)).obj (compactValue 0) := by
  let e := Functor.isoWhiskerRight
    (Functor.isoWhiskerRight zeroSheafDiagramIso
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TestSpace.closedBall 0).top) 0))
    (derivedPush (toPoint (TestSpace.closedBall 0).top))
  let p := Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
    (ModuleCat.of ℝ ℝ) zeroBallPointIso.hom
  haveI : IsIso p :=
    Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush_isIso_of_iso ℝ
      (ModuleCat.of ℝ ℝ) zeroBallPointIso
  let c : (derivedPush (toPoint (TestSpace.closedBall 0).top)).obj
      (realConstantComplex (TestSpace.closedBall 0).top) ≅ compactValue 0 :=
    (asIso p).symm ≪≫ (shiftFunctorZero (Ambient TestSpace.point.top) ℤ).symm.app _
  exact e ≪≫ NatIso.ofComponents (fun _ => c) (by intro U V f; simp)

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
