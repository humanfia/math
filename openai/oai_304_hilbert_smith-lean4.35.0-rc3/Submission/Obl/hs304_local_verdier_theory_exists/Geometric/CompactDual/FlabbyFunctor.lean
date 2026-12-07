-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/FlabbyFunctor.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Complex

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

/-- Sheafification's actual counit comparison is natural on all flabby sheaves. -/
def rawCompactDualOnFlasqueIso :
    (flasqueSheaves K X).ι.op ⋙ rawCompactDualFunctor ≅ flasqueCompactDualFunctor :=
  NatIso.ofComponents (fun F => by
    letI : TopCat.Sheaf.IsFlasque F.unop.obj := F.unop.property
    exact rawCompactDualFunctor_flabbyIso F.unop.obj) (by
      intro F G a
      letI : TopCat.Sheaf.IsFlasque F.unop.obj := F.unop.property
      letI : TopCat.Sheaf.IsFlasque G.unop.obj := G.unop.property
      exact (sheafificationAdjunction (Opens.grothendieckTopology X)
        (ModuleCat.{0} K)).counit.naturality (flasqueCompactDualFunctor.map a))

theorem rawCompactDualFunctor_isFlasque (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque (rawCompactDualFunctor.obj (op F)) := by
  letI := compactDualSheaf_isFlasque F
  let e := rawCompactDualFunctor_flabbyIso F
  exact sheaf_isFlasque_of_retract e.hom e.inv e.hom_inv_id

def rawFlasqueCompactDualEndofunctor : (FlasqueSheaf K X)ᵒᵖ ⥤ FlasqueSheaf K X :=
  ObjectProperty.lift (flasqueSheaves K X)
    ((flasqueSheaves K X).ι.op ⋙ rawCompactDualFunctor) (fun F => by
      letI : TopCat.Sheaf.IsFlasque F.unop.obj := F.unop.property
      exact rawCompactDualFunctor_isFlasque F.unop.obj)

def rawFlasqueCompactDualIso : rawFlasqueCompactDualEndofunctor ≅
    flasqueCompactDualEndofunctor (K := K) (X := X) :=
  NatIso.ofComponents (fun F => ObjectProperty.isoMk _ (rawCompactDualOnFlasqueIso.app F)) (by
    intro F G a
    apply ObjectProperty.hom_ext
    exact rawCompactDualOnFlasqueIso.hom.naturality a)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
