import Submission.P2M.Sol_f15483c2de3941a9b7ce98d8d6305f02
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.reversible_history_pair_homeomorph {W M : Type*} [TopologicalSpace W] [TopologicalSpace M]
    (R : M → M → Prop) (σ : W → W) (P : W → M)
    (hσ : Continuous σ) (hP : Continuous P)
    (e : W ≃ₜ {px : M × W // R px.1 (P px.2)})
    (he : ∀ x, (e x).val = (P x, σ x))
    (J : M ≃ₜ M) (hJ : Function.Involutive J)
    (hR : ∀ p q, R p q ↔ R (J q) (J p)) :
    let H := {xy : W × W // P xy.1 = J (P xy.2)}
    ∃ S : H ≃ₜ H,
      (∀ x, (S x).val.1 = σ x.val.1 ∧ σ (S x).val.2 = x.val.2) ∧
      (∀ x, σ (S.symm x).val.1 = x.val.1 ∧ (S.symm x).val.2 = σ x.val.2) ∧
      (∀ x, P (S x).val.2 = J (P (σ x.val.1))) ∧
      ∀ F : H → H,
        (∀ x, (F x).val.1 = σ x.val.1 ∧ σ (F x).val.2 = x.val.2) → F = S := by
  first
    | (revert W M R σ P hσ hP e he J hJ hR; exact @_root_.P2M_Sol_f15483c2de3941a9b7ce98d8d6305f02.solution)
    | (revert W M R σ P hσ hP e he J hJ hR; exact no_implicit_lambda% _root_.P2M_Sol_f15483c2de3941a9b7ce98d8d6305f02.solution)
    | (revert W M R σ P hσ hP e he J hJ hR; exact _root_.P2M_Sol_f15483c2de3941a9b7ce98d8d6305f02.solution)
    | (apply _root_.P2M_Sol_f15483c2de3941a9b7ce98d8d6305f02.solution <;> assumption)
    | exact _root_.P2M_Sol_f15483c2de3941a9b7ce98d8d6305f02.solution
    | (intros; apply _root_.P2M_Sol_f15483c2de3941a9b7ce98d8d6305f02.solution <;> assumption)
