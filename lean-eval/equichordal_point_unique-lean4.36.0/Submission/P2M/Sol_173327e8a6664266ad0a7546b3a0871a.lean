import Submission.P2M.Context_915da8838b2142b5a4666e8601e468ee
import Submission.Theorems.Thm_Geometry_Equichordal_affine_source_isCoveringMapOn
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_isotropic_fiber
import Mathlib.Tactic
                                                                      
                                                                         
                     

open Geometry.Equichordal Set

private lemma reverse_relation (b : ℂ) (p q : ℂ × ℂ) :
    CartesianAffineRelation b p q ↔ CartesianAffineRelation (-b) q p := by
  constructor <;> rintro ⟨hc, hx⟩ <;> constructor
  · simpa [add_comm] using hc
  · linear_combination -hx
  · simpa [add_comm] using hc
  · linear_combination -hx

theorem _root_.P2M_Sol_173327e8a6664266ad0a7546b3a0871a.solution (b : ℂ) :
    IsCoveringMapOn (fun w : affineCartesianSet b => w.val.2)
      {q | affineDiscriminant (-b) q ≠ 0} ∧
    (∀ p q : ℂ × ℂ, affineDiscriminant (-b) q = 0 →
      (CartesianAffineRelation b p q ↔
        q = (-b, 0) ∧ (p.1 - b) ^ 2 + p.2 ^ 2 = 1)) := by
  let e : affineCartesianSet b ≃ₜ affineCartesianSet (-b) :=
    { toFun := fun w => ⟨(w.val.2, w.val.1), (reverse_relation b _ _).mp w.prop⟩
      invFun := fun w => ⟨(w.val.2, w.val.1), (reverse_relation b _ _).mpr w.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨?_, ?_⟩
  · exact (affine_source_isCoveringMapOn (-b)).comp_homeomorph e
  · intro p q hq
    rw [reverse_relation]
    simpa [sub_eq_add_neg] using cartesian_affine_isotropic_fiber (-b) q p hq

