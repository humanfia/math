-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Proper.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Presheaf
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Proper

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X] [T2Space Y]

/-- Proper duality at the actual presheaf level, before the c-soft sheaf theorem. -/
def compactDualPresheafProperIso (F : X.Sheaf (ModuleCat.{0} K)) (q : X ⟶ Y)
    (hq : IsProperMap q) :
    compactDualPresheaf ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F) ≅
      (TopologicalSpace.Opens.map q).op ⋙ compactDualPresheaf F :=
  Functor.isoWhiskerRight (NatIso.op (properCompactSectionDiagramIso F q hq).symm)
      (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K) ≪≫
    Functor.isoWhiskerRight (Functor.opComp (TopologicalSpace.Opens.map q)
      (compactSectionDiagram F)) _ ≪≫
    Functor.associator (TopologicalSpace.Opens.map q).op (compactSectionDiagram F).op
      (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
