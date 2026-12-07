import Submission.P2M.Context_a82651e10f8a41ed8ccc422011f9a7f1
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Int.Init
import Mathlib.Tactic
                                        
                                                
                            
                     

theorem _root_.P2M_Sol_b08956714955436ca9ebda1a484aedc1.solution {X K : Type*} [AddAction ℤ X] [Field K]
    (s : X → K) (μ : K) (hμ : μ ≠ 0)
    (hs : ∀ x, s ((1 : ℤ) +ᵥ x) = μ * s x) :
    ∀ (n : ℤ) (x : X), s (n +ᵥ x) = μ ^ n * s x := by
  have hback (x : X) : s ((-1 : ℤ) +ᵥ x) = μ⁻¹ * s x := by
    have h := hs ((-1 : ℤ) +ᵥ x)
    simp only [← add_vadd, add_neg_cancel, zero_vadd] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
  intro n
  induction n using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
      intro x
      rw [add_vadd, ih, hs, zpow_add_one₀ hμ, mul_assoc]
  | pred n ih =>
      intro x
      rw [sub_eq_add_neg, add_vadd, ih, hback, zpow_add₀ hμ]
      simp only [zpow_neg_one, mul_assoc]

