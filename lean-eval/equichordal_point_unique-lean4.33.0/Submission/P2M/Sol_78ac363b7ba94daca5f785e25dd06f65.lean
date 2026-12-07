import Submission.P2M.Context_c4658db63c274c95a47e2410be371198
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
                                                                    

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_78ac363b7ba94daca5f785e25dd06f65.solution (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (s : X 0 → X 0) (hs : Continuous s)
    (d : ∀ n, X (n + 1) → X n) (hd : ∀ n, Continuous (d n))
    (hzero : ∀ x, d 0 (f 0 1 (Nat.le_succ 0) x) = s x)
    (hsquare : ∀ n x,
      d (n + 1) (f (n + 1) (n + 2) (Nat.le_succ (n + 1)) x) =
        f n (n + 1) (Nat.le_succ n) (d n x)) :
    ∃! σ : DirectLimit X f → DirectLimit X f,
      Continuous σ ∧
      (∀ x : X 0, σ ⟦⟨0, x⟩⟧ = ⟦⟨0, s x⟩⟧) ∧
      (∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) ∧
      (Function.Injective σ ↔ ∀ n, Function.Injective (d n)) ∧
      ((∀ n, Function.Surjective (d n)) → Function.Surjective σ) := by
  let q : ∀ n, X n → DirectLimit X f := fun n x => ⟦⟨n, x⟩⟧
  have hq := directLimit_open_embeddings X f hf
  let u : ∀ n, X n → DirectLimit X f
    | 0 => q 0 ∘ s
    | n + 1 => q n ∘ d n
  have huc : ∀ n, Continuous (u n) := by
    intro n
    cases n with
    | zero => exact (hq 0).continuous.comp hs
    | succ n => exact (hq n).continuous.comp (hd n)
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
  let σ := DirectLimit.lift f u hcompat
  have hσc : Continuous σ := by
    apply continuous_coinduced_dom.mpr
    exact continuous_sigma_iff.mpr huc
  have hσ0 : ∀ x : X 0, σ (q 0 x) = q 0 (s x) := fun _ => rfl
  have hσd : ∀ n x, σ (q (n + 1) x) = q n (d n x) := fun _ _ => rfl
  have hqi : ∀ n, Function.Injective (q n) :=
    DirectLimit.mk_injective f (fun i j h => (hf i j h).injective)
  refine ⟨σ, ⟨hσc, hσ0, hσd, ?_, ?_⟩, ?_⟩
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
    funext x
    obtain ⟨n, y, rfl⟩ := DirectLimit.exists_eq_mk f x
    cases n with
    | zero => exact hτ.2.1 y
    | succ n => exact hτ.2.2.1 n y

