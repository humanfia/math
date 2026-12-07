import Mathlib

open MeasureTheory

--Note: The original problem requires a function to be exhibited, but in the official archives the solution depends on an enumeration of the rationals, so we modify the problem to be an existential statement.
/--
Let $\mathbb{S}$ be the set of all subsets of the natural numbers. Prove the existence of a function $f : \mathbb{R} \to \mathbb{S}$ such that $f(a) \subset f(b)$ whenever $a < b$.
-/
theorem putnam_1962_b2
: ∃ f : ℝ → Set ℕ+, ∀ a b : ℝ, a < b → f a ⊂ f b :=
by
  let f : ℝ → Set ℕ+ := fun x =>
    {n | ∃ q : ℚ, (q : ℝ) < x ∧ n.natPred = Encodable.encode q}
  refine ⟨f, ?_⟩
  intro a b hab
  rw [Set.ssubset_def]
  constructor
  · intro n hn
    rcases hn with ⟨q, hqx, hcode⟩
    exact ⟨q, hqx.trans hab, hcode⟩
  · intro hba
    rcases exists_rat_btwn hab with ⟨q, haq, hqb⟩
    have hmem_b : Nat.succPNat (Encodable.encode q) ∈ f b := by
      exact ⟨q, hqb, by simp⟩
    have hmem_a : Nat.succPNat (Encodable.encode q) ∈ f a := hba hmem_b
    rcases hmem_a with ⟨r, hra, hcode⟩
    have hrq : r = q := Encodable.encode_injective (by simpa using hcode.symm)
    have hqa : (q : ℝ) < a := by
      simpa [hrq] using hra
    exact (not_lt_of_ge haq.le) hqa
