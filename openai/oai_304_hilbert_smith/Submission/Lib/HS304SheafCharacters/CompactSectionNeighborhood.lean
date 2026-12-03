-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CompactSectionFiniteSupport

/-!
# Finite character support near compact subsets of an open set

A section on a noncompact open set can have infinitely many summands.
Near any compact subset, finitely many of those summands suffice on an
entire open neighborhood. This is the support fact needed for extending
sections from compact subsets.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}} {ι : Type}
    (F : ι → TopCat.Sheaf (ModuleCat.{0} K) X)

/-- A section of an arbitrary sheaf coproduct has finite support on a
neighborhood of every compact subset of its open domain. -/
theorem section_finite_projector_near_compact (U : Opens X)
    (s : (∐ F).obj.obj (op U)) (C : Set X) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ (t : Finset ι) (V : Opens X) (hVU : V ≤ U), C ⊆ V ∧
      ((coproductSubsetProjector (K := K) F (t : Set ι)).hom.app (op V))
        ((∐ F).obj.map (homOfLE hVU).op s) =
          (∐ F).obj.map (homOfLE hVU).op s := by
  let H : TopCat.Sheaf (ModuleCat.{0} K) X := ∐ F
  have hlocal (x : C) : ∃ (t : Finset ι) (V : Opens X) (hVU : V ≤ U), x.1 ∈ V ∧
      ∀ y (hy : y ∈ V), stalkEnd H
        (coproductSubsetProjector (K := K) F (t : Set ι)) y
          (H.presheaf.germ U y (hVU hy) s) = H.presheaf.germ U y (hVU hy) s := by
    obtain ⟨t, ht⟩ := exists_finite_coproduct_projector F (sheafStalk x.1)
      (H.presheaf.germ U x.1 (hCU x.2) s)
    have hg : H.presheaf.germ U x.1 (hCU x.2)
        (((coproductSubsetProjector (K := K) F (t : Set ι)).hom.app (op U)) s) =
        H.presheaf.germ U x.1 (hCU x.2) s := by
      rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply]
      exact ht
    obtain ⟨V, hxV, iV, jV, hV⟩ := H.presheaf.germ_eq x.1 (hCU x.2) (hCU x.2) _ _ hg
    refine ⟨t, V, iV.le, hxV, ?_⟩
    intro y hy
    change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) y).map
      (coproductSubsetProjector (K := K) F (t : Set ι)).hom
        (H.presheaf.germ U y (iV.le hy) s) = _
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    simpa only [TopCat.Presheaf.germ_res_apply] using
      congrArg (H.presheaf.germ V y hy) hV
  choose t V hVU hxV hV using hlocal
  obtain ⟨A, hA⟩ := hC.elim_finite_subcover (fun x : C => (V x : Set X))
    (fun x => (V x).isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let T := A.biUnion t
  let W : Opens X := ⨆ x : A, V x.1
  have hWU : W ≤ U := iSup_le (fun x => hVU x.1)
  have hCW : C ⊆ W := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hA hx)
    exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hxa⟩
  refine ⟨T, W, hWU, hCW, ?_⟩
  apply TopCat.Presheaf.section_ext H W
  intro y hy
  obtain ⟨x, hyV⟩ := Opens.mem_iSup.mp hy
  have htT : (t x.1 : Set ι) ⊆ (T : Set ι) := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨x.1, x.2, hi⟩
  let S := sheafStalk (K := K) y
  let v := H.presheaf.germ U y (hWU hy) s
  have hfix : S.map (coproductSubsetProjector (K := K) F (t x.1 : Set ι)) v = v :=
    hV x.1 y hyV
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.germ_res_apply]
  change S.map (coproductSubsetProjector (K := K) F (T : Set ι)) v = v
  calc
    S.map (coproductSubsetProjector (K := K) F (T : Set ι)) v =
        S.map (coproductSubsetProjector (K := K) F (T : Set ι))
          (S.map (coproductSubsetProjector (K := K) F (t x.1 : Set ι)) v) :=
      congrArg _ hfix.symm
    _ = S.map (coproductSubsetProjector (K := K) F (t x.1 : Set ι) ≫
        coproductSubsetProjector (K := K) F (T : Set ι)) v := by
      rw [Functor.map_comp]
      rfl
    _ = S.map (coproductSubsetProjector (K := K) F (t x.1 : Set ι)) v := by
      rw [coproductSubsetProjector_comp, Set.inter_eq_left.mpr htT]
    _ = v := hfix

end

end Submission.Lib.HS304SheafCharacters
