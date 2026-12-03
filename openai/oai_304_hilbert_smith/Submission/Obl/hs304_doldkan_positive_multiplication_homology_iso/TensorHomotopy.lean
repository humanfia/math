import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
import Mathlib.CategoryTheory.Monoidal.FunctorCategory


-- Adapted from LOT o101, session x0359, commit b8f28c0, Submission/Obl/hs304_odd_doldkan_integral_rational_homology_equiv/TensorHomotopy.lean.

set_option autoImplicit false

noncomputable section
open CategoryTheory
open scoped Simplicial MonoidalCategory

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Simplicial homotopies can be tensored with each other. -/
def tensorHomotopy
    {X Y U V : SimplicialObject C} {f g : X ⟶ Y} {a b : U ⟶ V}
    (H : SimplicialObject.Homotopy f g) (J : SimplicialObject.Homotopy a b) :
    SimplicialObject.Homotopy (f ⊗ₘ a) (g ⊗ₘ b) where
  h i := H.h i ⊗ₘ J.h i
  h_zero_comp_δ_zero n := by
    change (H.h 0 ⊗ₘ J.h 0) ≫ (Y.δ 0 ⊗ₘ V.δ 0) = g.app _ ⊗ₘ b.app _
    rw [MonoidalCategory.tensorHom_comp_tensorHom, H.h_zero_comp_δ_zero,
      J.h_zero_comp_δ_zero]
  h_last_comp_δ_last n := by
    change (H.h (Fin.last n) ⊗ₘ J.h (Fin.last n)) ≫
      (Y.δ (Fin.last (n + 1)) ⊗ₘ V.δ (Fin.last (n + 1))) = f.app _ ⊗ₘ a.app _
    rw [MonoidalCategory.tensorHom_comp_tensorHom, H.h_last_comp_δ_last,
      J.h_last_comp_δ_last]
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    change (H.h j.succ ⊗ₘ J.h j.succ) ≫ (Y.δ i.castSucc ⊗ₘ V.δ i.castSucc) =
      (X.δ i ⊗ₘ U.δ i) ≫ (H.h j ⊗ₘ J.h j)
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      H.h_succ_comp_δ_castSucc_of_lt i j hij, J.h_succ_comp_δ_castSucc_of_lt i j hij]
  h_succ_comp_δ_castSucc_succ j := by
    change (H.h j.succ ⊗ₘ J.h j.succ) ≫ (Y.δ j.castSucc.succ ⊗ₘ V.δ j.castSucc.succ) =
      (H.h j.castSucc ⊗ₘ J.h j.castSucc) ≫ (Y.δ j.castSucc.succ ⊗ₘ V.δ j.castSucc.succ)
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      H.h_succ_comp_δ_castSucc_succ j, J.h_succ_comp_δ_castSucc_succ j]
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    change (H.h j.castSucc ⊗ₘ J.h j.castSucc) ≫ (Y.δ i.succ ⊗ₘ V.δ i.succ) =
      (X.δ i ⊗ₘ U.δ i) ≫ (H.h j ⊗ₘ J.h j)
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      H.h_castSucc_comp_δ_succ_of_lt i j hji, J.h_castSucc_comp_δ_succ_of_lt i j hji]
  h_comp_σ_castSucc_of_le i j hij := by
    change (H.h j ⊗ₘ J.h j) ≫ (Y.σ i.castSucc ⊗ₘ V.σ i.castSucc) =
      (X.σ i ⊗ₘ U.σ i) ≫ (H.h j.succ ⊗ₘ J.h j.succ)
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      H.h_comp_σ_castSucc_of_le i j hij, J.h_comp_σ_castSucc_of_le i j hij]
  h_comp_σ_succ_of_lt i j hji := by
    change (H.h j ⊗ₘ J.h j) ≫ (Y.σ i.succ ⊗ₘ V.σ i.succ) =
      (X.σ i ⊗ₘ U.σ i) ≫ (H.h j.castSucc ⊗ₘ J.h j.castSucc)
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      H.h_comp_σ_succ_of_lt i j hji, J.h_comp_σ_succ_of_lt i j hji]

end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
