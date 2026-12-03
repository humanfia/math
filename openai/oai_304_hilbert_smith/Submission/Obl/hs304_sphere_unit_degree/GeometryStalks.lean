import Submission.Obl.hs304_compact_source_germ_calculus.Bookkeeping

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance geometryStalksDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- The supplied restriction has the accepted derived-restriction stalks.
This imports the accepted comparison and vanishing theorem. -/
theorem geometryRestriction_stalkZero_iff {j : ℕ} (T : Geometry j)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : Ambient X.top) (u : U.top) (r : ℤ) :
    StalkZero U.top ((T.localTheory.ambientRestriction X U i hi).functor.obj A) u r ↔
      StalkZero X.top A (i u) r := by
  let e := (ambientRestrictionIso T X U i hi).app A
  have h : StalkZero U.top ((T.localTheory.ambientRestriction X U i hi).functor.obj A) u r ↔
      StalkZero U.top ((derivedRestriction (TopCat.ofHom i) hi).obj A) u r :=
    Iso.isZero_iff (((TopCat.Sheaf.forget (ModuleCat ℝ) U.top ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) u)).mapIso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) r).mapIso e))
  exact h.trans (stalkZero_derivedRestriction_iff (TopCat.ofHom i) hi A u r)

end

end Submission.Obl.hs304_sphere_unit_degree
