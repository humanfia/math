import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.TensorHomotopy
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Data.Rat.Defs


-- Adapted from LOT o101, session x0359, commit b8f28c0, Submission/Obl/hs304_odd_doldkan_integral_rational_homology_equiv/TensorAcyclic.lean.

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory Limits
open scoped Simplicial MonoidalCategory

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso

/-- Tensoring a simplicial contraction with an arbitrary simplicial rational
module leaves its alternating-face homology zero. -/
theorem tensor_homology_isZero_of_contraction
    (W V : SimplicialObject (ModuleCat.{0} ℚ))
    (H : SimplicialObject.Homotopy (0 : V ⟶ V) (𝟙 V)) (q : ℕ) :
    IsZero (((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)).obj
      (W ⊗ V)).homology q) := by
  have hzero : (𝟙 W) ⊗ₘ (0 : V ⟶ V) = 0 := by
    ext s : 1
    change (𝟙 (W.obj s)) ⊗ₘ (0 : V.obj s ⟶ V.obj s) = 0
    simp
  have ht : SimplicialObject.Homotopy (0 : W ⊗ V ⟶ W ⊗ V) (𝟙 (W ⊗ V)) := by
    simpa only [hzero, MonoidalCategory.id_tensorHom_id] using tensorHomotopy (SimplicialObject.Homotopy.refl (𝟙 W)) H
  rw [IsZero.iff_id_eq_zero]
  have hh := ht.map_homology_eq q
  simpa using hh.symm

end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
