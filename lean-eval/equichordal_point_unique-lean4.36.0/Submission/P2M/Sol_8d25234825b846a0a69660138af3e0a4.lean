import Submission.P2M.Context_6281e721a90049e6b617e2999c7e7e6b
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_holomorphic_lift
                                                                     

open Geometry.Equichordal Set Topology Filter
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_8d25234825b846a0a69660138af3e0a4.solution (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ, ℂ) ω (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    [ChartedSpace ℂ (DirectLimit X f)] [IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f)]
    (hq : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)))
    (s : X 0 → X 0) (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s)
    (d : ∀ n, X (n + 1) → X n)
    (hd : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (d n))
    (hzero : ∀ x, d 0 (f 0 1 (by omega) x) = s x)
    (hsquare : ∀ n x,
      d (n + 1) (f (n + 1) (n + 2) (by omega) x) =
        f n (n + 1) (by omega) (d n x)) :
    ∃! σ : DirectLimit X f → DirectLimit X f,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ ∧
      (∀ x : X 0, σ ⟦⟨0, x⟩⟧ = ⟦⟨0, s x⟩⟧) ∧
      (∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) ∧
      (Function.Injective σ ↔ ∀ n, Function.Injective (d n)) ∧
      ((∀ n, Function.Surjective (d n)) → Function.Surjective σ) := by
  let q : ∀ n, X n → DirectLimit X f := fun n x => ⟦⟨n, x⟩⟧
  let u : ∀ n, X n → DirectLimit X f
    | 0 => q 0 ∘ s
    | n + 1 => q n ∘ d n
  have hua : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u n) := by
    intro n
    cases n with
    | zero => exact (hq 0).comp hs
    | succ n => exact (hq n).comp (hd n)
  have hu : ∀ n x, u n x = u (n + 1) (f n (n + 1) (Nat.le_succ n) x) := by
    intro n x
    cases n with
    | zero => exact congrArg (q 0) (hzero x).symm
    | succ n =>
        change q n (d n x) = q (n + 1) (d (n + 1) (f (n + 1) (n + 2) _ x))
        rw [hsquare]
        exact (DirectLimit.mk_apply n (n + 1) (d n x) (Nat.le_succ n)).symm
  have hcompat : ∀ i j h x, u i x = u j (f i j h x) := by
    intro i j h x
    induction j, h using Nat.le_induction with
    | base => rw [DirectedSystem.map_self']
    | succ j h ih =>
        rw [← DirectedSystem.map_map' f h (Nat.le_succ j)]
        exact ih.trans (hu j _)
  obtain ⟨σ, hσ, huniq⟩ := directLimit_holomorphic_lift X f hf hq u hua hcompat
  have hσ0 : ∀ x : X 0, σ (q 0 x) = q 0 (s x) := hσ.2 0
  have hσd : ∀ n x, σ (q (n + 1) x) = q n (d n x) := fun n => hσ.2 (n + 1)
  have hqi : ∀ n, Function.Injective (q n) :=
    DirectLimit.mk_injective f (fun i j h => (hf i j h).injective)
  refine ⟨σ, ⟨hσ.1, hσ0, hσd, ?_, ?_⟩, ?_⟩
  · constructor
    · intro hi n x y heq
      apply hqi (n + 1)
      apply hi
      rw [hσd, hσd, heq]
    · intro hi x y heq
      obtain ⟨n, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ f x y
      have ha := DirectLimit.mk_apply (f := f) n (n + 1) a (Nat.le_succ n)
      have hb := DirectLimit.mk_apply (f := f) n (n + 1) b (Nat.le_succ n)
      rw [← ha, ← hb] at heq ⊢
      rw [hσd, hσd] at heq
      exact congrArg (q (n + 1)) (hi n (hqi n heq))
  · intro hsurj y
    obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk f y
    obtain ⟨z, rfl⟩ := hsurj n x
    exact ⟨q (n + 1) z, hσd n z⟩
  · intro τ hτ
    apply huniq τ
    refine ⟨hτ.1, ?_⟩
    intro n x
    cases n with
    | zero => exact hτ.2.1 x
    | succ n => exact hτ.2.2.1 n x

