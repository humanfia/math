-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainKernel.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.LocallyZeroSingularCochains
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSupport
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.PresheafLocalExactness

/-! Identify the actual sheafification-unit kernel with locally zero cochains. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSheaf

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- A cochain on any open subspace maps to zero in its actual sheafification exactly
when it vanishes on the small chains of some open neighbourhood cover. -/
theorem sheafification_unit_open_eq_zero_iff (U : Opens X) (n : ℕ)
    (c : (presheaf R X n).obj (op U)) :
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (presheaf R X n)).app (op U) c = 0 ↔
      IsLocallyZero R (TopCat.of U) n c := by
  classical
  let P := presheaf R X n
  let G : TopCat.Sheaf (ModuleCat.{0} R) X := (moduleSheafification R X).obj P
  let α : P ⟶ G.presheaf := CategoryTheory.toSheafify (Opens.grothendieckTopology X) P
  let Y := TopCat.of U
  constructor
  · intro hc
    have hraw (x : Y) : P.germ U x.val x.property c = 0 := by
      have hu : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x.val).map α) :=
        TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x.val (ModuleCat.{0} R) P
      apply ((ConcreteCategory.isIso_iff_bijective _).mp hu).1
      change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x.val).map α
        (P.germ U x.val x.property c) =
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x.val).map α 0
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hc, map_zero, map_zero]
    have hN (x : Y) : ∃ (N : Opens X) (hNU : N ≤ U),
        x.val ∈ N ∧ P.map (homOfLE hNU).op c = 0 := by
      have he : P.germ U x.val x.property c = P.germ U x.val x.property 0 :=
        (hraw x).trans (map_zero _).symm
      obtain ⟨N, hxN, iN, jN, heq⟩ := P.germ_eq x.val x.property x.property _ _ he
      refine ⟨N, leOfHom iN, hxN, ?_⟩
      have hi : iN = (homOfLE (leOfHom iN) : N ⟶ U) := Subsingleton.elim _ _
      simpa only [hi, map_zero] using heq
    choose N hNU hxN hNc using hN
    let V : Y → Set Y := fun x => {y | y.val ∈ N x}
    refine ⟨V, fun x => (N x).isOpen.preimage continuous_subtype_val, hxN, ?_⟩
    apply (integralEvaluation_smallChains_iff R Y n V c).mpr
    intro i σ hσ
    have hσN : simplexRange X σ ⊆ N i := by
      rintro _ ⟨z, rfl⟩
      exact hσ ⟨z, rfl⟩
    exact cochain_eq_of_restriction_eq X R (homOfLE (hNU i)) n c 0
      ((hNc i).trans (map_zero _).symm) σ hσN
  · rintro ⟨W, hW, hxW, hsmall⟩
    have hvanish := (integralEvaluation_smallChains_iff R Y n W c).mp hsmall
    apply TopCat.Presheaf.section_ext G U
    intro x hx
    let x' : Y := ⟨x, hx⟩
    let V : Opens X := ⟨Subtype.val '' W x',
      U.isOpen.isOpenMap_subtype_val _ (hW x')⟩
    have hxV : x ∈ V := ⟨x', hxW x', rfl⟩
    have hVU : V ≤ U := by rintro _ ⟨w, _, rfl⟩; exact w.property
    have hres : P.map (homOfLE hVU).op c = 0 := by
      funext σ
      let τ : OpenSimplex X U n :=
        (TopCat.toSSet.map ((Opens.toTopCat X).map (homOfLE hVU))).app (op ⦋n⦌) σ
      change c τ = 0
      apply hvanish x' τ
      rintro _ ⟨z, rfl⟩
      have hz : ((nativeSimplexHom Y τ).hom z).val ∈ V :=
        simplexRange_subset X σ ⟨z, rfl⟩
      obtain ⟨w, hw, he⟩ := hz
      have he' : w = (nativeSimplexHom Y τ).hom z := Subtype.ext he
      exact he' ▸ hw
    have hraw : P.germ U x hx c = 0 := by
      rw [← P.germ_res_apply (homOfLE hVU) x hxV c, hres, map_zero]
    calc
      G.presheaf.germ U x hx (α.app (op U) c) =
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map α (P.germ U x hx c) :=
        (TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ α c).symm
      _ = 0 := by rw [hraw, map_zero]
      _ = G.presheaf.germ U x hx 0 := (map_zero _).symm

/-- The global case uses the same actual unit and the canonical top-open subspace. -/
theorem sheafification_unit_global_eq_zero_iff (n : ℕ)
    (c : (presheaf R X n).obj (op ⊤)) :
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (presheaf R X n)).app (op ⊤) c = 0 ↔
      IsLocallyZero R (TopCat.of (⊤ : Opens X)) n c :=
  sheafification_unit_open_eq_zero_iff R X ⊤ n c

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSheaf
