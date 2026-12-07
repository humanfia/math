-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/CompactBase.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Extension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X : TopCat.{0}}

theorem section_on_empty_zero (F : X.Sheaf (ModuleCat.{0} R))
    (s : F.obj.obj (op (⊥ : Opens X))) : s = 0 := by
  apply F.eq_of_locally_eq' (fun _ : PEmpty.{1} => (⊥ : Opens X)) ⊥ (fun _ => 𝟙 _) bot_le s 0
  intro e
  exact isEmptyElim e

theorem section_compact_of_compact_open (F : X.Sheaf (ModuleCat.{0} R)) (U : Opens X)
    (hU : IsCompact (U : Set X)) (s : F.obj.obj (op U)) : s ∈ compactSections F U := by
  refine ⟨U, hU, Set.Subset.rfl, ?_⟩
  intro V hVU hVUdisj
  have hV : V = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    exact (Set.disjoint_left.mp hVUdisj hx (hVU hx)).elim
  subst V
  exact section_on_empty_zero F _

/-- On a compact open, compact sections are the actual full section module. -/
def compactOpenSectionsEquiv (F : X.Sheaf (ModuleCat.{0} R)) (U : Opens X)
    (hU : IsCompact (U : Set X)) : compactSections F U ≃ₗ[R] F.obj.obj (op U) where
  toFun := Subtype.val
  invFun s := ⟨s, section_compact_of_compact_open F U hU s⟩
  left_inv s := rfl
  right_inv s := rfl
  map_add' s t := rfl
  map_smul' r s := rfl

def compactGlobalSectionsEquiv [CompactSpace X] (F : X.Sheaf (ModuleCat.{0} R)) :
    compactSections F ⊤ ≃ₗ[R] F.obj.obj (op ⊤) :=
  compactOpenSectionsEquiv F ⊤ isCompact_univ

def compactOpenSectionsNatIso (U : Opens X) (hU : IsCompact (U : Set X)) :
    compactSectionsFunctor (R := R) U ≅
      sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R) ⋙
        (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} R)).obj (op U) :=
  NatIso.ofComponents (fun F => (compactOpenSectionsEquiv F U hU).toModuleIso) (by
    intro F G a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    rfl)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
