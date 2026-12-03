-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenProperBaseChange.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenRestriction
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Proper
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

noncomputable section

variable {R : Type} [Ring R]

theorem compactSectionDiagram_iso_val {X : TopCat.{0}} [T2Space X]
    (F : X.Sheaf (ModuleCat.{0} R)) {U V : Opens X} (e : U ≅ V)
    (s : compactSections F U) :
    (((compactSectionDiagram F).mapIso e).hom s).val = F.obj.map e.inv.op s.val := by
  have hUV : U = V := le_antisymm e.hom.le e.inv.le
  subst V
  have he : e = Iso.refl U := Iso.ext (Subsingleton.elim _ _)
  subst e
  simp only [Functor.mapIso_refl, Iso.refl_hom]
  change s.val = F.obj.map (𝟙 (op U)) s.val
  rw [F.obj.map_id]
  rfl

variable {X Y X' Y' : TopCat.{0}} [T2Space X] [T2Space Y] [T2Space X'] [T2Space Y']

/-- Actual proper compact sections and actual open restriction intertwine the
accepted sectionwise base-change map on a cartesian square. -/
theorem compactSections_openProperBaseChange
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k)
    (F : X.Sheaf (ModuleCat.{0} R)) (O : Opens Y')
    (s : compactSections ((hk.sheafPullback (ModuleCat.{0} R)).obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj F)) O) :
    ((compactSectionDiagram F).mapIso
      (eqToIso (Submission.Lib.HS304TestTopology.openSquare_sectionOpens f g i k hi hk sq O))).hom
        (properCompactSectionsEquiv F f hf (hk.functor.obj O)
          (openRestrictionCompactSectionsEquiv k hk _ O s)) =
      openRestrictionCompactSectionsEquiv i hi F ((Opens.map g).obj O)
        (properCompactSectionsEquiv ((hi.sheafPullback (ModuleCat.{0} R)).obj F) g hg O
          (compactSectionsMap
            ((Submission.Lib.HS304TestTopology.pushforwardOpenSquareIso R f g i k hi hk sq).hom.app F)
            O s)) := by
  apply Subtype.ext
  rw [compactSectionDiagram_iso_val]
  change F.obj.map _ s.val = F.obj.map _ s.val
  apply ConcreteCategory.congr_hom
  congr 1
  exact Subsingleton.elim _ _

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
