import Submission.Obl.hs304_ball_basis_compact_cohomology.Basic
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.BallApplication
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.ResolutionZeros
import Submission.Obl.hs304_compact_source_bounded.DerivedSingleCohomology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

local instance acyclicityDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance acyclicityPushAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).Additive where
  map_add := by intros; rfl
local instance acyclicityPointSubsingleton : Subsingleton TestSpace.point.top := by
  constructor
  intro x y
  apply Subtype.ext
  exact (Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm

/-- Global primitives suffice for exactness of the actual direct-image complex
on a singleton target. -/
theorem pointPush_complex_exactAt_of_globalPrimitives {X P : TopCat.{0}} [Subsingleton P]
    (q : X ⟶ P) (I : CochainComplex (RealSheaf X) ℤ) (r : ℤ)
    (hglobal : ∀ s : (I.X r).obj.obj (op ⊤),
      (I.d r (r + 1)).hom.app (op ⊤) s = 0 →
      ∃ u : (I.X (r - 1)).obj.obj (op ⊤),
        (I.d (r - 1) r).hom.app (op ⊤) u = s) :
    (((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).ExactAt r := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) q
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  apply (HomologicalComplex.exactAt_iff' L (r - 1) r (r + 1) (by simp) (by simp)).mpr
  apply (moduleSheaf_exact_iff_local_lifting _).mpr
  intro U s hs y hy
  have hU : (Opens.map q).obj U = ⊤ := by
    apply top_unique
    intro x hx
    change q x ∈ U
    rw [Subsingleton.elim (q x) y]
    exact hy
  have hprim (V : Opens X) (hV : V = ⊤) (s : (I.X r).obj.obj (op V))
      (hs : (I.d r (r + 1)).hom.app (op V) s = 0) :
      ∃ u : (I.X (r - 1)).obj.obj (op V),
        (I.d (r - 1) r).hom.app (op V) u = s := by
    subst V
    exact hglobal s hs
  obtain ⟨u, hu⟩ := hprim ((Opens.map q).obj U) hU s hs
  refine ⟨U, le_rfl, hy, u, ?_⟩
  simpa [L, F] using hu

/-- Total direct image of a degree-zero sheaf has no negative cohomology,
computed with the accepted injective-resolution comparison. -/
theorem derivedPushSingle_negativeCohomology {X Y : TopCat.{0}} (q : X ⟶ Y)
    (A : RealSheaf X) (r : ℤ) (hr : r < 0) :
    IsZero (cohomologySheaf Y
      ((derivedPush q).obj ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj A)) r) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) q
  let I := injectiveResolution A
  let L : CochainComplex (RealSheaf Y) ℤ :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  haveI : L.IsStrictlyGE 0 := by dsimp [L]; infer_instance
  exact (L.exactAt_of_isGE 0 r hr).isZero_homology.of_iso
    (derivedSingleHomologyIso F A I r)

/-- Actual positive cohomology of a closed ball vanishes at the specified point.
This imports the gate-accepted global primitive theorem o229. -/
theorem closedBall_directImage_positiveCohomology (n : ℕ) (r : ℤ) (hr : 0 < r) :
    IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.closedBall n).top)).obj
        (realConstantComplex (TestSpace.closedBall n).top)) r) := by
  let X := (TestSpace.closedBall n).top
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) (toPoint X)
  let I := injectiveResolution (realConstant X)
  have h := pointPush_complex_exactAt_of_globalPrimitives (toPoint X) I.cochainComplex r
    (Submission.Obl.hs304_closed_ball_constant_positive_acyclic.closed_ball_global_primitives
      n I (Submission.Obl.hs304_closed_ball_constant_positive_acyclic.resolution_zeroCocyclesNearConnected
        X I) r hr)
  exact h.isZero_homology.of_iso (derivedSingleHomologyIso F (realConstant X) I r)

/-- The entire off-zero cohomology of the closed-ball direct image vanishes. -/
theorem closedBall_directImage_cohomologyIsZero (n : ℕ) (r : ℤ) (hr : r ≠ 0) :
    IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.closedBall n).top)).obj
        (realConstantComplex (TestSpace.closedBall n).top)) r) := by
  rcases lt_or_gt_of_ne hr with hr | hr
  · exact derivedPushSingle_negativeCohomology _ _ r hr
  · exact closedBall_directImage_positiveCohomology n r hr

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
