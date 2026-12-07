import Submission.Obl.br3_rw_multiscale_of_expansion.Profiles

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- The attached families have one common exact population and branching profile. -/
theorem exists_common_grid_profiles (N n m : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (P : Finset Plane) (T : Plane → Finset Plane) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hsep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l')
    (hreg : ∀ k, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      (cell (T x) (blockGrid N k) l).card = (cell (T y) (blockGrid N k) l').card) :
    ∃ f : (x : Plane) → x ∈ P → ExactProfile n (2 ^ (2 * N)) 9 (T x) (blockGrid N),
      ∀ x (hx : x ∈ P) y (hy : y ∈ P),
        (f x hx).roots = (f y hy).roots ∧
        (∀ k, k ≤ n → (f x hx).population k = (f y hy).population k) ∧
        (∀ k, k < n → (f x hx).branching k = (f y hy).branching k) := by
  classical
  have hnon x (hx : x ∈ P) : (T x).Nonempty :=
    card_pos.mp (by rw [hcard x hx]; exact hm)
  have hprof x (hx : x ∈ P) :
      Nonempty (ExactProfile n (2 ^ (2 * N)) 9 (T x) (blockGrid N)) :=
    exists_grid_exactProfile N n hρ hscale (T x) (hnon x hx) (hbox x hx)
      (hsep x hx) (fun k hk l hl l' hl' => hreg k hk x hx x hx l hl l' hl')
  let f : (x : Plane) → x ∈ P → ExactProfile n (2 ^ (2 * N)) 9 (T x) (blockGrid N) :=
    fun x hx => Classical.choice (hprof x hx)
  have hpop x (hx : x ∈ P) y (hy : y ∈ P) k (hk : k ≤ n) :
      (f x hx).population k = (f y hy).population k := by
    obtain ⟨l, hl⟩ := hnon x hx
    obtain ⟨l', hl'⟩ := hnon y hy
    rw [← (f x hx).cell_card k hk l hl, ← (f y hy).cell_card k hk l' hl']
    exact hreg k hk x hx y hy l hl l' hl'
  refine ⟨f, ?_⟩
  intro x hx y hy
  refine ⟨(f x hx).roots_eq (f y hy) ((hcard x hx).trans (hcard y hy).symm)
    (hpop x hx y hy 0 (Nat.zero_le n)), hpop x hx y hy, ?_⟩
  intro k hk
  exact (f x hx).branching_eq (f y hy) (hpop x hx y hy) hk

end Submission.Obl.br3_rw_multiscale_of_expansion
