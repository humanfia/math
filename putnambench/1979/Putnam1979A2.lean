import Mathlib

abbrev putnam_1979_a2_solution : ℝ → Prop := fun k : ℝ => k ≥ 0
-- fun k : ℝ => k ≥ 0

private lemma putnam_1979_a2_fourth_root {k : ℝ} (hk : 0 ≤ k) :
    (√(√k)) ^ 4 = k := by
  calc
    (√(√k)) ^ 4 = ((√(√k)) ^ 2) ^ 2 := by ring
    _ = (√k) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg k)]
    _ = k := Real.sq_sqrt hk

private lemma putnam_1979_a2_nonneg_of_exists {k : ℝ}
    (h : ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x : ℝ, f (f x) = k*x^9) : 0 ≤ k := by
  rcases h with ⟨f, hf_cont, hf_iter⟩
  by_contra hk_nonneg
  have hk_neg : k < 0 := lt_of_not_ge hk_nonneg
  have hk_ne : k ≠ 0 := by linarith
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply (show Odd 9 by decide).pow_injective
    apply mul_left_cancel₀ hk_ne
    calc
      k * x ^ 9 = f (f x) := (hf_iter x).symm
      _ = f (f y) := by rw [hxy]
      _ = k * y ^ 9 := hf_iter y
  have hmono_or_anti : StrictMono f ∨ StrictAnti f := hf_cont.strictMono_of_inj hf_inj
  have hneg_one : f (f (-1)) = -k := by
    rw [hf_iter (-1)]
    ring
  have hone : f (f 1) = k := by simpa using hf_iter 1
  have hcomp_lt : f (f (-1)) < f (f 1) := by
    rcases hmono_or_anti with hmono | hanti
    · exact hmono (hmono (by norm_num))
    · exact hanti (hanti (by norm_num))
  have : -k < k := by simpa [hneg_one, hone] using hcomp_lt
  linarith
/--
For which real numbers $k$ does there exist a continuous function $f : \mathbb{R} \to \mathbb{R}$ such that $f(f(x)) = kx^9$ for all real $x$?
-/
theorem putnam_1979_a2
: ∀ k : ℝ, (∃ f : ℝ → ℝ, Continuous f ∧ ∀ x : ℝ, f (f x) = k*x^9) ↔ putnam_1979_a2_solution k :=
by
  intro k
  constructor
  · intro h
    exact putnam_1979_a2_nonneg_of_exists h
  · intro hk
    let c : ℝ := √(√k)
    have hc4 : c ^ 4 = k := putnam_1979_a2_fourth_root hk
    refine ⟨fun x : ℝ => c * x ^ 3, by fun_prop, ?_⟩
    intro x
    calc
      c * (c * x ^ 3) ^ 3 = c ^ 4 * x ^ 9 := by ring
      _ = k * x ^ 9 := by rw [hc4]
