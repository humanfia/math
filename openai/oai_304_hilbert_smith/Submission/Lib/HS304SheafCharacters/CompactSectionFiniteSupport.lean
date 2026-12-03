-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CoproductFiniteSupport
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Mathlib.Topology.Compactness.Compact

/-!
# Finite support of sections of a sheaf coproduct on a compact space

Stalks preserve the algebraic sheaf coproduct. Each germ therefore lies
in a finite subsum. The equality with that finite-subset projector holds
on an open neighborhood, and compactness makes one finite index set
work for an entire global section. No Hausdorff or dimension assumption
on the compact base is needed.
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

/-- The finite-support projector fixes the section germs on a whole neighborhood. -/
theorem section_locally_finite_projector (s : (∐ F).obj.obj (op ⊤)) (x : X) :
    ∃ (t : Finset ι) (V : Opens X), x ∈ V ∧ ∀ y ∈ V,
      stalkEnd (∐ F) (coproductSubsetProjector (K := K) F (t : Set ι)) y
        ((∐ F).presheaf.germ ⊤ y (Set.mem_univ y) s) =
          (∐ F).presheaf.germ ⊤ y (Set.mem_univ y) s := by
  let H : TopCat.Sheaf (ModuleCat.{0} K) X := ∐ F
  obtain ⟨t, ht⟩ := exists_finite_coproduct_projector F (sheafStalk x)
    (H.presheaf.germ ⊤ x (Set.mem_univ x) s)
  have hg : H.presheaf.germ ⊤ x (Set.mem_univ x)
      (((coproductSubsetProjector (K := K) F (t : Set ι)).hom.app (op ⊤)) s) =
      H.presheaf.germ ⊤ x (Set.mem_univ x) s := by
    rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply]
    exact ht
  obtain ⟨V, hxV, iV, jV, hV⟩ := H.presheaf.germ_eq x (Set.mem_univ x)
    (Set.mem_univ x) _ _ hg
  refine ⟨t, V, hxV, ?_⟩
  intro y hy
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) y).map
    (coproductSubsetProjector (K := K) F (t : Set ι)).hom
      (H.presheaf.germ ⊤ y (Set.mem_univ y) s) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  simpa only [TopCat.Presheaf.germ_res_apply] using
    congrArg (H.presheaf.germ V y hy) hV

/-- On a compact base, every section of an algebraic sheaf coproduct has
one finite character support set. -/
theorem section_finite_projector [CompactSpace X] (s : (∐ F).obj.obj (op ⊤)) :
    ∃ t : Finset ι,
      ((coproductSubsetProjector (K := K) F (t : Set ι)).hom.app (op ⊤)) s = s := by
  choose t V hxV hV using section_locally_finite_projector F s
  obtain ⟨A, hA⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  let T := A.biUnion t
  refine ⟨T, ?_⟩
  apply TopCat.Presheaf.section_ext (∐ F) ⊤
  intro y hy
  obtain ⟨x, hxA, hyV⟩ := mem_iUnion₂.mp (hA (Set.mem_univ y))
  have htT : (t x : Set ι) ⊆ (T : Set ι) := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨x, hxA, hi⟩
  let U := sheafStalk (K := K) y
  let v := (∐ F).presheaf.germ ⊤ y hy s
  have hfix : U.map (coproductSubsetProjector (K := K) F (t x : Set ι)) v = v := hV x y hyV
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply]
  change U.map (coproductSubsetProjector (K := K) F (T : Set ι)) v = v
  calc
    U.map (coproductSubsetProjector (K := K) F (T : Set ι)) v =
        U.map (coproductSubsetProjector (K := K) F (T : Set ι))
          (U.map (coproductSubsetProjector (K := K) F (t x : Set ι)) v) :=
      congrArg _ hfix.symm
    _ = U.map (coproductSubsetProjector (K := K) F (t x : Set ι) ≫
        coproductSubsetProjector (K := K) F (T : Set ι)) v := by
      rw [Functor.map_comp]
      rfl
    _ = U.map (coproductSubsetProjector (K := K) F (t x : Set ι)) v := by
      rw [coproductSubsetProjector_comp, Set.inter_eq_left.mpr htT]
    _ = v := hfix

end

end Submission.Lib.HS304SheafCharacters
