-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainSheafify.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainGerms
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.PresheafLocalExactness
import Mathlib.Topology.Sheaves.LocallySurjective

/-! Global lifting through the actual singular-cochain sheafification unit. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace SingularCochainSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- Global singular cochains surject onto the global sections of their
actual sheafification on every regular paracompact space. -/
theorem sheafification_unit_global_surjective [RegularSpace X] [ParacompactSpace X]
    (n : ℕ) : Function.Surjective
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (presheaf R X n)).app (op ⊤)) := by
  classical
  let P := presheaf R X n
  let G : TopCat.Sheaf (ModuleCat.{0} R) X := (moduleSheafification R X).obj P
  let α : P ⟶ G.presheaf := CategoryTheory.toSheafify (Opens.grothendieckTopology X) P
  have hu (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map α) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} R) P
  let e (x : X) : P.stalk x ≅ G.presheaf.stalk x := @asIso _ _ _ _ _ (hu x)
  have hl : TopCat.Presheaf.IsLocallySurjective α :=
    (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks α).mpr
      (fun x => ((ConcreteCategory.isIso_iff_bijective _).mp (hu x)).2)
  intro s
  have hlifts (x : X) : ∃ (U : Opens X) (b : P.obj (op U)), x ∈ U ∧
      α.app (op U) b = G.obj.map (Opens.leTop U).op s := by
    obtain ⟨U, hU, ⟨b, hb⟩, hxU⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff α).mp hl ⊤ s x (by trivial)
    exact ⟨U, b, hxU, hb⟩
  choose U b hxU hb using hlifts
  choose c hc using fun i : X =>
    SingularSheaf.cochainPresheaf_restriction_surjective R X n (Opens.leTop (U i)) (b i)
  have hsections (i : X) :
      G.obj.map (Opens.leTop (U i)).op (α.app (op ⊤) (c i)) =
        G.obj.map (Opens.leTop (U i)).op s := by
    calc
      _ = α.app (op (U i)) (P.map (Opens.leTop (U i)).op (c i)) :=
        (ConcreteCategory.congr_hom (α.naturality (Opens.leTop (U i)).op) (c i)).symm
      _ = α.app (op (U i)) (b i) := congrArg (α.app (op (U i))) (hc i)
      _ = _ := hb i
  let t (x : X) : P.stalk x := (e x).inv (G.presheaf.Γgerm x s)
  have hct (i x : X) (hxi : x ∈ U i) : P.Γgerm x (c i) = t x := by
    apply ((ConcreteCategory.isIso_iff_bijective (e x).hom).mp inferInstance).1
    calc
      (e x).hom (P.Γgerm x (c i)) = G.presheaf.Γgerm x (α.app (op ⊤) (c i)) :=
        TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ α (c i)
      _ = G.presheaf.germ (U i) x hxi
          (G.obj.map (Opens.leTop (U i)).op (α.app (op ⊤) (c i))) :=
        (G.presheaf.germ_res_apply (Opens.leTop (U i)) x hxi _).symm
      _ = G.presheaf.germ (U i) x hxi (G.obj.map (Opens.leTop (U i)).op s) :=
        congrArg (G.presheaf.germ (U i) x hxi) (hsections i)
      _ = G.presheaf.Γgerm x s := G.presheaf.germ_res_apply (Opens.leTop (U i)) x hxi s
      _ = (e x).hom (t x) := (ConcreteCategory.congr_hom (e x).inv_hom_id _).symm
  obtain ⟨a, ha⟩ := exists_global_cochain_of_locally_global R X n t c
    (fun i => (U i : Set X)) (fun i => (U i).isOpen) hxU hct
  refine ⟨a, ?_⟩
  apply TopCat.Presheaf.section_ext G ⊤
  intro x hx
  calc
    G.presheaf.germ ⊤ x hx (α.app (op ⊤) a) = (e x).hom (P.Γgerm x a) :=
      (TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ α a).symm
    _ = (e x).hom (t x) := congrArg (e x).hom (ha x)
    _ = G.presheaf.germ ⊤ x hx s := ConcreteCategory.congr_hom (e x).inv_hom_id _

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
