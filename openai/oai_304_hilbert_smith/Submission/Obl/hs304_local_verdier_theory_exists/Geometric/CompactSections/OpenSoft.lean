-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenSoft.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Cutoff
import Submission.Lib.HS304SheafCharacters.CompactSectionExtension
import Submission.Obl.hs304_semialgebraic_sphere_duality.CoefficientSheaves

/-! Compact extension for a sheaf flabby on an open subspace and zero off it. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

variable {X : TopCat.{0}}

/-- All open regions where a section vanishes form one open zero region.
It contains every point with zero stalk. -/
theorem exists_zeroOpen (F : RealSheaf X) (V : Opens X) (s : F.obj.obj (op V)) :
    ∃ (Z : Opens X) (hZV : Z ≤ V), F.obj.map (homOfLE hZV).op s = 0 ∧
      ∀ (x : X), x ∈ V → IsZero (sheafStalk X F x) → x ∈ Z := by
  classical
  let J := {W : Opens X // ∃ hWV : W ≤ V, F.obj.map (homOfLE hWV).op s = 0}
  let A : J → Opens X := fun W => W.val
  let Z : Opens X := iSup A
  have hZV : Z ≤ V := iSup_le fun W => W.property.choose
  refine ⟨Z, hZV, ?_, ?_⟩
  · apply F.eq_of_locally_eq' A Z (fun W => homOfLE (le_iSup A W)) le_rfl
    intro W
    rw [map_zero, sectionRestriction_comp]
    exact W.property.choose_spec
  · intro x hx hxzero
    obtain ⟨W, hxW, hWV, hsW⟩ :=
      Submission.Obl.hs304_semialgebraic_sphere_duality.exists_res_eq_zero_of_isZero_stalk
        F s x hx hxzero
    exact (le_iSup A (⟨W, hWV, hsW⟩ : J)) hxW

variable [T2Space X] [LocallyCompactSpace X]

/-- Relative flabbiness plus zero stalks on the complement gives compact
section extension. The construction preserves the entire open zero region
of the original section, as well as a compact support bound. -/
theorem hasCompactSectionExtension_of_openFlabby (F : RealSheaf X) (U : Opens X)
    (hfl : ∀ (W : Opens X) (hWU : W ≤ U),
      Function.Surjective (F.obj.map (homOfLE hWU).op))
    (hzero : ∀ x : X, x ∉ U → IsZero (sheafStalk X F x)) :
    HasCompactSectionExtension F := by
  intro V s K hK hKV
  obtain ⟨Z, hZV, hsZ, hZzero⟩ := exists_zeroOpen F V s
  let A : Set X := K \ Z
  have hA : IsCompact A := hK.diff Z.isOpen
  have hAVU : A ⊆ (V ⊓ U : Opens X) := by
    intro x hx
    refine ⟨hKV hx.1, ?_⟩
    by_contra hxU
    exact hx.2 (hZzero x (hKV hx.1) (hzero x hxU))
  obtain ⟨C, hC, hAC, hCVU⟩ := exists_compact_between hA (V ⊓ U).isOpen hAVU
  let M : Opens X := (V ⊓ U) ⊓ ⟨interior C, isOpen_interior⟩
  let Q : Opens X := U ⊓ (Z ⊔ ⟨Cᶜ, hC.isClosed.isOpen_compl⟩)
  have hMV : M ≤ V := inf_le_left.trans inf_le_left
  have hMU : M ≤ U := inf_le_left.trans inf_le_right
  have hQU : Q ≤ U := inf_le_left
  have hAM : A ⊆ M := fun x hx => ⟨hAVU hx, hAC hx⟩
  have hMQZ : M ⊓ Q ≤ Z := by
    intro x hx
    rcases hx.2.2 with hxZ | hxC
    · exact hxZ
    · exact (hxC (interior_subset hx.1.2)).elim
  have hsMQ : F.obj.map (homOfLE (inf_le_left : M ⊓ Q ≤ M)).op
      (F.obj.map (homOfLE hMV).op s) = 0 := by
    rw [sectionRestriction_comp]
    rw [← sectionRestriction_comp F hMQZ hZV s, hsZ, map_zero]
  have hsQM : F.obj.map (homOfLE (inf_le_right : Q ⊓ M ≤ M)).op
      (F.obj.map (homOfLE hMV).op s) = 0 := by
    have hQMZ : Q ⊓ M ≤ Z := fun x hx => hMQZ ⟨hx.2, hx.1⟩
    rw [sectionRestriction_comp]
    rw [← sectionRestriction_comp F hQMZ hZV s, hsZ, map_zero]
  let B : Bool → Opens X
    | false => M
    | true => Q
  let sb : ∀ b : Bool, F.obj.obj (op (B b))
    | false => F.obj.map (homOfLE hMV).op s
    | true => 0
  have hB : ∀ b : Bool, B b ≤ M ⊔ Q := by
    intro b
    cases b
    · exact le_sup_left
    · exact le_sup_right
  have hcoverB : M ⊔ Q ≤ iSup B := sup_le (le_iSup B false) (le_iSup B true)
  have hcomp : TopCat.Presheaf.IsCompatible F.obj B sb := by
    intro b b'
    cases b <;> cases b'
    · rfl
    · change F.obj.map (Opens.infLELeft M Q).op
        (F.obj.map (homOfLE hMV).op s) = F.obj.map (Opens.infLERight M Q).op 0
      rw [map_zero]
      exact hsMQ
    · change F.obj.map (Opens.infLELeft Q M).op 0 =
        F.obj.map (Opens.infLERight Q M).op (F.obj.map (homOfLE hMV).op s)
      rw [map_zero]
      exact hsQM.symm
    · rfl
  obtain ⟨a, ha, _⟩ := F.existsUnique_gluing' B (M ⊔ Q)
    (fun b => homOfLE (hB b)) hcoverB sb hcomp
  have hBU : M ⊔ Q ≤ U := sup_le hMU hQU
  obtain ⟨g, hg⟩ := hfl (M ⊔ Q) hBU a
  have hgM : F.obj.map (homOfLE hMU).op g = F.obj.map (homOfLE hMV).op s := by
    rw [← sectionRestriction_comp F le_sup_left hBU g, hg]
    exact ha false
  have hgQ : F.obj.map (homOfLE hQU).op g = 0 := by
    rw [← sectionRestriction_comp F le_sup_right hBU g, hg]
    exact ha true
  have hgC : g ∈ sectionsSupportedIn F U C := by
    apply sectionsSupportedIn_of_restriction_zero F U C hC.isClosed g
    have hCQ : U ⊓ ⟨Cᶜ, hC.isClosed.isOpen_compl⟩ ≤ Q :=
      fun x hx => ⟨hx.1, Or.inr hx.2⟩
    rw [← sectionRestriction_comp F hCQ hQU g, hgQ, map_zero]
  obtain ⟨t, ht, _⟩ := existsUnique_extension_of_closed_support F (le_top : U ≤ ⊤)
    C hC.isClosed (fun x hx => (hCVU hx).2) g hgC
  have htM : F.obj.map (homOfLE (le_top : M ≤ ⊤)).op t =
      F.obj.map (homOfLE hMV).op s := by
    rw [← sectionRestriction_comp F hMU le_top t, ht.1, hgM]
  have htZ : F.obj.map (homOfLE (le_top : Z ≤ ⊤)).op t = 0 := by
    let P : Opens X := Z ⊓ U
    let T : Opens X := Z ⊓ ⟨Cᶜ, hC.isClosed.isOpen_compl⟩
    have hcoverZ : Z ≤ P ⊔ T := by
      intro x hx
      by_cases hxC : x ∈ C
      · exact Or.inl ⟨hx, (hCVU hxC).2⟩
      · exact Or.inr ⟨hx, hxC⟩
    apply F.eq_of_locally_eq₂ (homOfLE (inf_le_left : P ≤ Z))
      (homOfLE (inf_le_left : T ≤ Z)) hcoverZ
    · rw [map_zero, sectionRestriction_comp]
      have hPU : P ≤ U := inf_le_right
      have hPQ : P ≤ Q := fun x hx => ⟨hx.2, Or.inl hx.1⟩
      rw [← sectionRestriction_comp F hPU le_top t, ht.1]
      rw [← sectionRestriction_comp F hPQ hQU g, hgQ, map_zero]
    · rw [map_zero, sectionRestriction_comp]
      exact ht.2 T le_top (Set.disjoint_left.mpr (fun x hx hxC => hx.2 hxC))
  have hKcover : K ⊆ M ⊔ Z := by
    intro x hx
    by_cases hxZ : x ∈ Z
    · exact Or.inr hxZ
    · exact Or.inl (hAM ⟨hx, hxZ⟩)
  refine ⟨t, M ⊔ Z, sup_le hMV hZV, hKcover, ?_⟩
  apply F.eq_of_locally_eq₂ (homOfLE (le_sup_left : M ≤ M ⊔ Z))
    (homOfLE (le_sup_right : Z ≤ M ⊔ Z)) le_rfl
  · rw [sectionRestriction_comp, sectionRestriction_comp]
    exact htM
  · rw [sectionRestriction_comp, sectionRestriction_comp, htZ, hsZ]

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
