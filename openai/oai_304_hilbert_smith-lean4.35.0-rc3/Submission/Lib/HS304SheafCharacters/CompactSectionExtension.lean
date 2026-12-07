-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CompactSectionNeighborhood
import Submission.Lib.HS304SheafCharacters.CompactSectionsCoproduct
import Mathlib.Topology.Sheaves.Flasque

/-!
# Extension of module-sheaf sections near compact sets

The extension property is stated directly using sections on open
neighborhoods. Flasque sheaves have it, it passes to retracts, and the
finite-support theorem permits extending coproduct sections componentwise.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}}

/-- Every section near a compact subset agrees, on a smaller neighborhood
of that subset, with a global section. -/
def HasCompactSectionExtension (F : TopCat.Sheaf (ModuleCat.{0} K) X) : Prop :=
  ∀ (U : Opens X) (s : F.obj.obj (op U)) (C : Set X), IsCompact C → C ⊆ U →
    ∃ (g : F.obj.obj (op ⊤)) (V : Opens X) (hVU : V ≤ U), C ⊆ V ∧
      F.obj.map (homOfLE (show V ≤ ⊤ from le_top)).op g =
        F.obj.map (homOfLE hVU).op s

/-- Flasque sheaves have the compact-neighborhood extension property. -/
theorem hasCompactSectionExtension_of_isFlasque (F : TopCat.Sheaf (ModuleCat.{0} K) X)
    [TopCat.Sheaf.IsFlasque F] : HasCompactSectionExtension F := by
  intro U s C _hC hCU
  obtain ⟨g, hg⟩ := (ModuleCat.epi_iff_surjective
    (F.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op)).mp inferInstance s
  exact ⟨g, U, le_rfl, hCU, by simpa using hg⟩

/-- The extension property passes to a retract as actual sheaf morphisms. -/
theorem hasCompactSectionExtension_of_retract
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} (i : F ⟶ G) (r : G ⟶ F)
    (hir : i ≫ r = 𝟙 F) (hG : HasCompactSectionExtension G) :
    HasCompactSectionExtension F := by
  intro U s C hC hCU
  obtain ⟨g, V, hVU, hCV, hg⟩ := hG U (i.hom.app (op U) s) C hC hCU
  refine ⟨r.hom.app (op ⊤) g, V, hVU, hCV, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← r.hom.naturality,
    ConcreteCategory.comp_apply, hg]
  have hi := congrArg (fun f => f s) (i.hom.naturality (homOfLE hVU).op)
  change i.hom.app (op V) (F.obj.map (homOfLE hVU).op s) =
    G.obj.map (homOfLE hVU).op (i.hom.app (op U) s) at hi
  rw [← hi]
  exact congrArg (fun f : F ⟶ F => f.hom.app (op V)
    (F.obj.map (homOfLE hVU).op s)) hir

/-- Arbitrary algebraic coproducts preserve extension of sections near
compact sets, because only finitely many components are needed there. -/
theorem hasCompactSectionExtension_coproduct {ι : Type}
    (F : ι → TopCat.Sheaf (ModuleCat.{0} K) X)
    (hF : ∀ i, HasCompactSectionExtension (F i)) : HasCompactSectionExtension (∐ F) := by
  intro U s C hC hCU
  let H : TopCat.Sheaf (ModuleCat.{0} K) X := ∐ F
  obtain ⟨t, V, hVU, hCV, hfix⟩ := section_finite_projector_near_compact F U s C hC hCU
  change (coproductSubsetProjector (K := K) F (t : Set ι)).hom.app (op V)
    (H.obj.map (homOfLE hVU).op s) = H.obj.map (homOfLE hVU).op s at hfix
  choose g W hWU hCW hg using fun i =>
    hF i U ((coproductProjection F i).hom.app (op U) s) C hC hCU
  let Z : Opens X := ⟨(V : Set X) ∩ ⋂ i ∈ t, (W i : Set X),
    V.isOpen.inter (isOpen_biInter_finset (fun i _ => (W i).isOpen))⟩
  have hZV : Z ≤ V := fun _ hz => hz.1
  have hZW (i : ι) (hi : i ∈ t) : Z ≤ W i := fun _ hz =>
    mem_iInter.mp (mem_iInter.mp hz.2 i) hi
  have hZU : Z ≤ U := hZV.trans hVU
  have hCZ : C ⊆ Z := fun x hx =>
    ⟨hCV hx, mem_iInter.mpr (fun i => mem_iInter.mpr (fun _ => hCW i hx))⟩
  let gsum : H.obj.obj (op ⊤) := ∑ i ∈ t, (Sigma.ι F i).hom.app (op ⊤) (g i)
  refine ⟨gsum, Z, hZU, hCZ, ?_⟩
  have hzfix : (coproductSubsetProjector (K := K) F (t : Set ι)).hom.app (op Z)
      (H.obj.map (homOfLE hZU).op s) = H.obj.map (homOfLE hZU).op s := by
    have hres : H.obj.map (homOfLE hZV).op (H.obj.map (homOfLE hVU).op s) =
        H.obj.map (homOfLE hZU).op s := by
      rw [← ConcreteCategory.comp_apply, ← H.obj.map_comp]
      rfl
    have hnat := congrArg (fun f => f (H.obj.map (homOfLE hVU).op s))
      ((coproductSubsetProjector (K := K) F (t : Set ι)).hom.naturality (homOfLE hZV).op)
    change (coproductSubsetProjector (K := K) F (t : Set ι)).hom.app (op Z)
        (H.obj.map (homOfLE hZV).op (H.obj.map (homOfLE hVU).op s)) =
      H.obj.map (homOfLE hZV).op
        ((coproductSubsetProjector (K := K) F (t : Set ι)).hom.app (op V)
          (H.obj.map (homOfLE hVU).op s)) at hnat
    simpa only [hfix, hres] using hnat
  have hi (i : ι) (hit : i ∈ t) :
      (F i).obj.map (homOfLE (show Z ≤ ⊤ from le_top)).op (g i) =
        (coproductProjection F i).hom.app (op Z) (H.obj.map (homOfLE hZU).op s) := by
    have hext := congrArg ((F i).obj.map (homOfLE (hZW i hit)).op) (hg i)
    have hr₁ : (F i).obj.map (homOfLE (hZW i hit)).op
        ((F i).obj.map (homOfLE (show W i ≤ ⊤ from le_top)).op (g i)) =
        (F i).obj.map (homOfLE (show Z ≤ ⊤ from le_top)).op (g i) := by
      rw [← ConcreteCategory.comp_apply, ← (F i).obj.map_comp]
      rfl
    have hr₂ : (F i).obj.map (homOfLE (hZW i hit)).op
        ((F i).obj.map (homOfLE (hWU i)).op
          ((coproductProjection F i).hom.app (op U) s)) =
        (F i).obj.map (homOfLE hZU).op
          ((coproductProjection F i).hom.app (op U) s) := by
      rw [← ConcreteCategory.comp_apply, ← (F i).obj.map_comp]
      rfl
    rw [hr₁, hr₂] at hext
    have hnat := congrArg (fun f => f s)
      ((coproductProjection F i).hom.naturality (homOfLE hZU).op)
    exact hext.trans hnat.symm
  have hsum : (∑ i ∈ t, (Sigma.ι F i).hom.app (op Z)
      ((coproductProjection F i).hom.app (op Z) (H.obj.map (homOfLE hZU).op s))) =
      (coproductSubsetProjector (K := K) F (t : Set ι)).hom.app (op Z)
        (H.obj.map (homOfLE hZU).op s) := by
    let E : TopCat.Sheaf (ModuleCat.{0} K) X ⥤ ModuleCat.{0} K :=
      TopCat.Sheaf.forget (ModuleCat.{0} K) X ⋙
        (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} K)).obj (op Z)
    have : E.Additive := ⟨rfl⟩
    have heq := congrArg E.map (coproductFiniteProjector_eq_sum (K := K) F t)
    simp only [Functor.map_sum, Functor.map_comp] at heq
    have heval := congrArg (fun f => f (H.obj.map (homOfLE hZU).op s)) heq
    change (∑ i ∈ t, (E.map (Sigma.ι F i))
      ((E.map (coproductProjection F i)) (H.obj.map (homOfLE hZU).op s))) =
        (E.map (coproductSubsetProjector (K := K) F (t : Set ι)))
          (H.obj.map (homOfLE hZU).op s)
    simpa only [ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.sum_apply,
      LinearMap.comp_apply] using heval.symm
  change H.obj.map (homOfLE (show Z ≤ ⊤ from le_top)).op
    (∑ i ∈ t, (Sigma.ι F i).hom.app (op ⊤) (g i)) = _
  rw [map_sum]
  calc
    _ = ∑ i ∈ t, (Sigma.ι F i).hom.app (op Z)
        ((F i).obj.map (homOfLE (show Z ≤ ⊤ from le_top)).op (g i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (congrArg (fun f => f (g i))
        ((Sigma.ι F i).hom.naturality (homOfLE (show Z ≤ ⊤ from le_top)).op)).symm
    _ = ∑ i ∈ t, (Sigma.ι F i).hom.app (op Z)
        ((coproductProjection F i).hom.app (op Z) (H.obj.map (homOfLE hZU).op s)) := by
      apply Finset.sum_congr rfl
      intro i hit
      rw [hi i hit]
    _ = _ := hsum.trans hzfix

end

end Submission.Lib.HS304SheafCharacters
