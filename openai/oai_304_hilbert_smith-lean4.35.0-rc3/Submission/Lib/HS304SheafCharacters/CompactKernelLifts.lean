-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CompactPairLifts

/-!
# Lifting near arbitrary compact sets with an extending kernel

Finite compact-cover refinement and the two-patch correction argument
lift sections near any compact subset when the kernel extends compact
sections. No zero-dimensional hypothesis on the compact set is required.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

private theorem lift_near_finite_compact_union
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact)
    (hker : HasCompactSectionExtension S.X₁)
    (U : Opens X) (t : S.X₃.obj.obj (op U)) {ι : Type} (A : Finset ι)
    (C : ι → Set X) (hC : ∀ i, IsCompact (C i))
    (V : ι → Opens X) (hVU : ∀ i, V i ≤ U) (hCV : ∀ i, C i ⊆ V i)
    (s : ∀ i, S.X₂.obj.obj (op (V i)))
    (hs : ∀ i, S.g.hom.app (op (V i)) (s i) = S.X₃.obj.map (homOfLE (hVU i)).op t) :
    ∃ (Z : Opens X) (hZU : Z ≤ U), (⋃ i ∈ A, C i) ⊆ Z ∧
      ∃ u : S.X₂.obj.obj (op Z), S.g.hom.app (op Z) u = S.X₃.obj.map (homOfLE hZU).op t := by
  induction A using Finset.induction with
  | empty =>
    refine ⟨⊥, bot_le, ?_, 0, ?_⟩
    · simp
    · apply TopCat.Presheaf.section_ext S.X₃ ⊥
      intro x hx
      exact False.elim hx
  | insert i A hi ih =>
    obtain ⟨W, hWU, hCW, u, hu⟩ := ih
    obtain ⟨Z, hZU, hCZ, z, hz⟩ := sheaf_lift_near_compact_pair S hS hker U t
      (⋃ j ∈ A, C j) (C i) (A.isCompact_biUnion (fun j _ => hC j)) (hC i)
      W (V i) hWU (hVU i) hCW (hCV i) u (s i) hu (hs i)
    refine ⟨Z, hZU, ?_, z, hz⟩
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hCZ (Or.inr hxj)
    · exact hCZ (Or.inl (mem_iUnion₂.mpr ⟨j, hj, hxj⟩))

/-- A short-exact sheaf section lifts near every compact set when the
kernel has the compact section-extension property. -/
theorem sheaf_lift_near_compact_of_kernel_extension
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact)
    (hker : HasCompactSectionExtension S.X₁)
    (U : Opens X) (t : S.X₃.obj.obj (op U)) (C : Set X) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ (V : Opens X) (hVU : V ≤ U), C ⊆ V ∧ ∃ s : S.X₂.obj.obj (op V),
      S.g.hom.app (op V) s = S.X₃.obj.map (homOfLE hVU).op t := by
  have hg : TopCat.Presheaf.IsLocallySurjective S.g.hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).mpr hS.epi_g
  have hlocal := (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).mp hg U t
  choose V hVU hLift hxV using fun x : C => hlocal x.1 (hCU x.2)
  choose s hs using hLift
  obtain ⟨A, hA⟩ := hC.elim_finite_subcover (fun x : C => (V x : Set X))
    (fun x => (V x).isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  obtain ⟨D, hD, hDV, hCD⟩ := hC.finite_compact_cover A
    (fun x : C => (V x : Set X)) (fun x _ => (V x).isOpen) hA
  obtain ⟨W, hWU, hDW, u, hu⟩ :=
    lift_near_finite_compact_union S hS hker U t A D hD V hVU hDV s hs
  refine ⟨W, hWU, ?_, u, hu⟩
  rw [hCD]
  exact hDW

end

end Submission.Lib.HS304SheafCharacters
