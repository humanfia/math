-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainFlasque.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSheafify
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainRestriction
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.EMetricSpace.Paracompact

/-! Flasqueness of the actual sheafified singular cochains on metrizable spaces. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace SingularCochainSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- The actual sheafification unit is onto sections over a regular
paracompact open subspace. -/
theorem sheafification_unit_open_surjective (U : Opens X)
    [RegularSpace U] [ParacompactSpace U] (n : ℕ) : Function.Surjective
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (presheaf R X n)).app (op U)) := by
  let e := cochainRestrictionIso R X U n
  let b := cochainSheafRestrictionIso R X U n
  let α := CategoryTheory.toSheafify (Opens.grothendieckTopology X) (presheaf R X n)
  let β := Functor.whiskerLeft U.isOpenEmbedding.functor.op α
  have hsurj : Function.Surjective ((e.inv ≫ β).app (op ⊤)) := by
    change Function.Surjective
      (((cochainRestrictionIso R X U n).inv ≫
        Functor.whiskerLeft U.isOpenEmbedding.functor.op
          (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
            (presheaf R X n))).app (op ⊤))
    rw [← cochainSheafRestrictionIso_unit]
    exact ((ConcreteCategory.isIso_iff_bijective
      ((b.hom.hom).app (op ⊤))).mp inferInstance).2.comp
        (sheafification_unit_global_surjective R (TopCat.of U) n)
  have hβ : Function.Surjective (β.app (op ⊤)) := by
    intro s
    obtain ⟨a, ha⟩ := hsurj s
    exact ⟨e.inv.app (op ⊤) a, ha⟩
  change Function.Surjective (α.app (op (U.isOpenEmbedding.functor.obj ⊤))) at hβ
  have htop : U.isOpenEmbedding.functor.obj (⊤ : Opens (TopCat.of U)) = U :=
    Opens.isOpenEmbedding_obj_top U
  change Function.Surjective (α.app (op U))
  exact (congrArg (fun V : Opens X => Function.Surjective (α.app (op V))) htop).mp hβ

/-- Every restriction of the actual singular-cochain sheaf is onto when
all open subspaces are paracompact. -/
theorem cochainSheaf_isFlasque [RegularSpace X]
    (hpara : ∀ U : Opens X, ParacompactSpace U) (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((moduleSheafification R X).obj (presheaf R X n)) where
  epi {U V} i := (ModuleCat.epi_iff_surjective _).mpr (by
    intro s
    let P := presheaf R X n
    let α := CategoryTheory.toSheafify (Opens.grothendieckTopology X) P
    letI := hpara V.unop
    obtain ⟨c, hc⟩ := sheafification_unit_open_surjective R X V.unop n s
    obtain ⟨d, hd⟩ := SingularSheaf.cochainPresheaf_restriction_surjective R X n i.unop c
    refine ⟨α.app U d, ?_⟩
    have hn := (ConcreteCategory.congr_hom (α.naturality i) d).symm
    change _ = α.app V ((presheaf R X n).map i d) at hn
    change (presheaf R X n).map i d = c at hd
    exact hn.trans ((congrArg (α.app V) hd).trans hc))

/-- Metrizability is enough for every actual singular-cochain sheaf in
the normalized resolution to be flasque. -/
theorem cochainSheaf_isFlasque_of_metrizable [TopologicalSpace.MetrizableSpace X] (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((moduleSheafification R X).obj (presheaf R X n)) := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  exact cochainSheaf_isFlasque R X (fun U => inferInstance) n

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
