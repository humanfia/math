-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/Cutoff.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.BinaryPartition
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.CompactBase

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

/-- A section of a flabby sheaf has a compactly supported cutoff near any compact subset. -/
theorem exists_compactSection_cutoff (F : X.Sheaf (ModuleCat.{0} R))
    [TopCat.Sheaf.IsFlasque F] (U : Opens X) (C : Set X) (hC : IsCompact C) (hCU : C ⊆ U)
    (s : F.obj.obj (op U)) :
    ∃ (t : compactSections F U) (V : Opens X) (hVU : V ≤ U), C ⊆ V ∧
      (F.obj.map (homOfLE hVU).op).hom t.val = (F.obj.map (homOfLE hVU).op).hom s := by
  obtain ⟨B, hB, hCB, hBU⟩ := exists_compact_between hC U.isOpen hCU
  let V : Opens X := U ⊓ ⟨interior B, isOpen_interior⟩
  have hVU : V ≤ U := inf_le_left
  have hCV : C ⊆ V := fun x hx => ⟨hCU hx, hCB hx⟩
  obtain ⟨L, hL, hBL, hLU⟩ := exists_compact_between hB U.isOpen hBU
  let Q : Opens X := U ⊓ ⟨Lᶜ, hL.isClosed.isOpen_compl⟩
  have hQU : Q ≤ U := inf_le_left
  have hVQ : V ⊓ Q = ⊥ := by
    apply bot_unique
    intro x hx
    exact (hx.2.2 (interior_subset (hBL (interior_subset hx.1.2)))).elim
  have hz (W : Opens X) (hW : W = ⊥) (t : F.obj.obj (op W)) : t = 0 := by
    subst W
    exact section_on_empty_zero F t
  let A : Bool → Opens X
    | false => V
    | true => Q
  let sa : ∀ b : Bool, F.obj.obj (op (A b))
    | false => F.obj.map (homOfLE hVU).op s
    | true => 0
  have hA : ∀ b : Bool, A b ≤ V ⊔ Q := by
    intro b
    cases b
    · exact le_sup_left
    · exact le_sup_right
  have hcovA : V ⊔ Q ≤ iSup A := by
    apply sup_le
    · exact le_iSup A false
    · exact le_iSup A true
  have hcomp : TopCat.Presheaf.IsCompatible F.obj A sa := by
    intro a b
    cases a <;> cases b
    · rfl
    · change F.obj.map (Opens.infLELeft V Q).op
          (F.obj.map (homOfLE hVU).op s) = F.obj.map (Opens.infLERight V Q).op 0
      rw [map_zero]
      exact hz (V ⊓ Q) hVQ _
    · change F.obj.map (Opens.infLELeft Q V).op 0 =
          F.obj.map (Opens.infLERight Q V).op (F.obj.map (homOfLE hVU).op s)
      rw [map_zero]
      exact (hz (Q ⊓ V) ((inf_comm Q V).trans hVQ) _).symm
    · rfl
  obtain ⟨a, ha, _⟩ := F.existsUnique_gluing' A (V ⊔ Q)
    (fun b => homOfLE (hA b)) hcovA sa hcomp
  have hAU : V ⊔ Q ≤ U := sup_le hVU hQU
  have hEpi : Epi (F.obj.map (homOfLE hAU).op) :=
    TopCat.Presheaf.IsFlasque.epi (F := F.obj) _
  obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective
    (F.obj.map (homOfLE hAU).op)).mp hEpi a
  have htV : (F.obj.map (homOfLE hVU).op).hom t =
      (F.obj.map (homOfLE hVU).op).hom s := by
    change F.obj.map (homOfLE hVU).op t = _
    rw [← sectionRestriction_comp F le_sup_left hAU t, ht]
    exact ha false
  have htQ : (F.obj.map (homOfLE hQU).op).hom t = 0 := by
    change F.obj.map (homOfLE hQU).op t = 0
    rw [← sectionRestriction_comp F le_sup_right hAU t, ht]
    exact ha true
  have htL : t ∈ sectionsSupportedIn F U L :=
    sectionsSupportedIn_of_restriction_zero F U L hL.isClosed t htQ
  exact ⟨⟨t, L, hL, hLU, htL⟩, V, hVU, hCV, htV⟩

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
