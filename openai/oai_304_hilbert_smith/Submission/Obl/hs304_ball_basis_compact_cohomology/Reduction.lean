import Submission.Obl.hs304_ball_basis_compact_cohomology.Relative
import Submission.Obl.hs304_ball_basis_compact_cohomology.NaturalTriangle

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).Additive where
  map_add := by intros; rfl

/-- A derived isomorphism on closed complements gives an isomorphism on
the canonical extension-by-zero complexes. -/
theorem derivedPush_freeOpen_isIso_of_complement {X Y : TopCat.{0}} (q : X ⟶ Y)
    {U V : Opens X} (f : U ⟶ V)
    (h : IsIso ((derivedPush q).map ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
      (freeOpenShortComplexMap X f).τ₃))) :
    IsIso ((derivedPush q).map ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
      ((freeOpenSheaf X).map f))) := by
  let F := derivedPush q
  letI : F.CommShift ℤ := by dsimp [F, derivedPush]; infer_instance
  letI : F.IsTriangulated := by dsimp [F, derivedPush]; infer_instance
  let hU := freeOpenShortComplex_shortExact X U
  let hV := freeOpenShortComplex_shortExact X V
  let a := singleTrianglePlusMap hU hV (freeOpenShortComplexMap X f)
  have h₂ : IsIso ((F.mapTriangle.map a).hom₂) := by
    change IsIso (F.map a.hom₂)
    rw [singleTrianglePlusMap_hom₂]
    change IsIso (F.map ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map (𝟙 _)))
    infer_instance
  have h₃ : IsIso ((F.mapTriangle.map a).hom₃) := by
    change IsIso (F.map a.hom₃)
    rw [singleTrianglePlusMap_hom₃]
    exact h
  have h₁ := isIso₁_of_isIso₂₃ (F.mapTriangle.map a)
    (F.map_distinguished _ (singleTrianglePlus_distinguished hU))
    (F.map_distinguished _ (singleTrianglePlus_distinguished hV)) h₂ h₃
  change IsIso (F.map a.hom₁) at h₁
  rw [singleTrianglePlusMap_hom₁] at h₁
  exact h₁

theorem basis_le_interior (n : ℕ) (U : Basis n) : U.obj ≤ ballInteriorOpen n := by
  obtain ⟨c, r, hr, hc, hU⟩ := U.property
  intro x hx
  have hx' : x.val ∈ Metric.ball c r := by
    change x ∈ (U.obj : Set (TestSpace.closedBall n).top) at hx
    rw [hU] at hx
    exact hx
  exact hc (Metric.ball_subset_closedBall hx')

/-- The entire interior generator, pushed to the specified point. -/
def compactInteriorValue (n : ℕ) : Ambient TestSpace.point.top :=
  (derivedPush (toPoint (TestSpace.closedBall n).top)).obj
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TestSpace.closedBall n).top) 0).obj
      ((freeOpenSheaf (TestSpace.closedBall n).top).obj (ballInteriorOpen n)))

/-- The canonical cocone from all the small basis generators to the full interior. -/
def compactInteriorCocone (n : ℕ) :
    compactDiagram n ⟶ (Functor.const (Basis n)).obj (compactInteriorValue n) where
  app U :=
    (derivedPush (toPoint (TestSpace.closedBall n).top)).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TestSpace.closedBall n).top) 0).map
        ((freeOpenSheaf (TestSpace.closedBall n).top).map (homOfLE (basis_le_interior n U))))
  naturality U V f := by
    dsimp [compactDiagram, basisDiagram]
    rw [Category.comp_id, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    congr 3

/-- The requested natural isomorphism follows from the full-interior
calculation and the actual complement-restriction comparisons. -/
def compactDiagramIsoOfInterior (n : ℕ)
    (h : ∀ U : Basis n,
      IsIso ((derivedPush (toPoint (TestSpace.closedBall n).top)).map
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TestSpace.closedBall n).top) 0).map
          (freeOpenShortComplexMap (TestSpace.closedBall n).top
            (homOfLE (basis_le_interior n U))).τ₃)))
    (e : compactInteriorValue n ≅ compactValue n) :
    compactDiagram n ≅ (Functor.const (Basis n)).obj (compactValue n) := by
  letI (U : Basis n) : IsIso ((compactInteriorCocone n).app U) :=
    derivedPush_freeOpen_isIso_of_complement
      (toPoint (TestSpace.closedBall n).top) (homOfLE (basis_le_interior n U)) (h U)
  exact NatIso.ofComponents (fun U => asIso ((compactInteriorCocone n).app U))
      (fun f => (compactInteriorCocone n).naturality f) ≪≫
    (Functor.const (Basis n)).mapIso e

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
