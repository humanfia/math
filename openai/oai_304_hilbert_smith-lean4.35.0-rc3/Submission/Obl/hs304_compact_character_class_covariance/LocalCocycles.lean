import Submission.Lib.HS304SheafWitt.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- Every cohomology-stalk class is represented by an actual local section
of the cycles sheaf, before passing to the derived category. -/
theorem homology_stalk_locally_cycles (X : TopCat.{0})
    (K : CochainComplex (RealSheaf X) ℤ) (q : ℤ) (y : X)
    (x : sheafStalk X (K.homology q) y) :
    ∃ (U : Opens X) (hy : y ∈ U) (s : ((K.cycles q).obj.obj (op U))),
      TopCat.Presheaf.germ (K.homology q).obj U y hy
        ((K.homologyπ q).hom.app (op U) s) = x := by
  let S := TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) y
  have he : Function.Surjective (S.map (K.homologyπ q)).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨z, hz⟩ := he x
  obtain ⟨U, hy, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (K.cycles q).obj z
  refine ⟨U, hy, s, ?_⟩
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) y).map
    (K.homologyπ q).hom z = x at hz
  rw [← hs, TopCat.Presheaf.stalkFunctor_map_germ_apply] at hz
  exact hz

end
end Submission.Obl.hs304_compact_character_class_covariance
