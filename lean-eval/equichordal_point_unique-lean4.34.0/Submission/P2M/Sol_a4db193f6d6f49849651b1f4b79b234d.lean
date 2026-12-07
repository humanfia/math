import Submission.P2M.Context_06a26ffd99fd4484ba55d78348459fe8
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Logic.Function.Iterate
                                         
                                     

open Set Function

theorem _root_.P2M_Sol_a4db193f6d6f49849651b1f4b79b234d.solution {W M : Type*} (σ : W → W) (P : W → M) (J : M → M)
    (V : Set M) (hV : ∀ p, J p ∈ V ↔ p ∈ V)
    (S : {xy : W × W // P xy.1 = J (P xy.2)} ≃
      {xy : W × W // P xy.1 = J (P xy.2)})
    (hS : ∀ x, (S x).val.1 = σ x.val.1 ∧ σ (S x).val.2 = x.val.2)
    (hSi : ∀ x, σ (S.symm x).val.1 = x.val.1 ∧ (S.symm x).val.2 = σ x.val.2) :
    let U : Set W := {x | ∀ n : ℕ, P (σ^[n] x) ∈ V}
    ∀ x, (x.val.1 ∈ U ∧ x.val.2 ∈ U) ↔
      ((S x).val.1 ∈ U ∧ (S x).val.2 ∈ U) := by
  let U : Set W := {x | ∀ n : ℕ, P (σ^[n] x) ∈ V}
  have hshift {x : W} (hx : x ∈ U) : σ x ∈ U := by
    intro n
    simpa only [Function.iterate_succ_apply] using hx (n + 1)
  have hback {x : W} (hx : P x ∈ V) (hs : σ x ∈ U) : x ∈ U := by
    intro n
    cases n with
    | zero => exact hx
    | succ n => simpa only [Function.iterate_succ_apply] using hs n
  change ∀ x, (x.val.1 ∈ U ∧ x.val.2 ∈ U) ↔
    ((S x).val.1 ∈ U ∧ (S x).val.2 ∈ U)
  intro x
  constructor
  · rintro ⟨hx, hy⟩
    have hfirst : (S x).val.1 ∈ U := by
      rw [(hS x).1]
      exact hshift hx
    refine ⟨hfirst, hback ?_ ?_⟩
    · apply (hV _).mp
      rw [← (S x).property]
      exact hfirst 0
    · rw [(hS x).2]
      exact hy
  · rintro ⟨hx, hy⟩
    have hsecond : (S.symm (S x)).val.2 ∈ U := by
      rw [(hSi (S x)).2]
      exact hshift hy
    have hfirst : (S.symm (S x)).val.1 ∈ U := by
      apply hback
      · rw [(S.symm (S x)).property]
        exact (hV _).mpr (hsecond 0)
      · rw [(hSi (S x)).1]
        exact hx
    simpa only [S.symm_apply_apply] using And.intro hfirst hsecond

