import Submission.P2M.Sol_a4db193f6d6f49849651b1f4b79b234d
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Logic.Function.Iterate

open Set Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.reversible_matching_pair_invariant_forward_core {W M : Type*} (σ : W → W) (P : W → M) (J : M → M)
    (V : Set M) (hV : ∀ p, J p ∈ V ↔ p ∈ V)
    (S : {xy : W × W // P xy.1 = J (P xy.2)} ≃
      {xy : W × W // P xy.1 = J (P xy.2)})
    (hS : ∀ x, (S x).val.1 = σ x.val.1 ∧ σ (S x).val.2 = x.val.2)
    (hSi : ∀ x, σ (S.symm x).val.1 = x.val.1 ∧ (S.symm x).val.2 = σ x.val.2) :
    let U : Set W := {x | ∀ n : ℕ, P (σ^[n] x) ∈ V}
    ∀ x, (x.val.1 ∈ U ∧ x.val.2 ∈ U) ↔
      ((S x).val.1 ∈ U ∧ (S x).val.2 ∈ U) := by
  first
    | (revert W M σ P J V hV S hS hSi; exact @_root_.P2M_Sol_a4db193f6d6f49849651b1f4b79b234d.solution)
    | (revert W M σ P J V hV S hS hSi; exact no_implicit_lambda% _root_.P2M_Sol_a4db193f6d6f49849651b1f4b79b234d.solution)
    | (revert W M σ P J V hV S hS hSi; exact _root_.P2M_Sol_a4db193f6d6f49849651b1f4b79b234d.solution)
    | (apply _root_.P2M_Sol_a4db193f6d6f49849651b1f4b79b234d.solution <;> assumption)
    | exact _root_.P2M_Sol_a4db193f6d6f49849651b1f4b79b234d.solution
    | (intros; apply _root_.P2M_Sol_a4db193f6d6f49849651b1f4b79b234d.solution <;> assumption)
