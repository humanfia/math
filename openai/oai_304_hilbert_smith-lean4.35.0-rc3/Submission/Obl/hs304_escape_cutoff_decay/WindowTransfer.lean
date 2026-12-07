import Mathlib

/-!
# Transferring finite-window cutoff estimates

An estimate on a smaller neighbourhood transfers to a compact escape
neighbourhood as soon as one fixed power window is contained in the smaller set.
The analytic construction can therefore use any convenient smaller neighbourhood.
-/

namespace Submission.Obl.hs304_escape_cutoff_decay

open Set

variable {G : Type*} [Group G]

/-- A long power window in `K` gives a shorter power window in `V`. -/
theorem window_transfer {K V : Set G} {N n : ℕ}
    (hKV : ∀ z : G, (∀ i : ℕ, i ≤ N → z ^ i ∈ K) → z ∈ V)
    {x : G} (hx : ∀ i : ℕ, i ≤ n → x ^ i ∈ K) :
    ∀ j : ℕ, j ≤ n / N → x ^ j ∈ V := by
  intro j hj
  apply hKV
  intro i hi
  rw [← pow_mul]
  apply hx
  calc
    j * i ≤ n / N * N := Nat.mul_le_mul hj hi
    _ ≤ n := Nat.div_mul_le_self n N

/-- The loss in the cutoff constant is just the length of the fixed window. -/
theorem cutoff_decay_transfer {K V : Set G} {N : ℕ} (hN : 1 ≤ N)
    (hVK : V ⊆ K)
    (hKV : ∀ z : G, (∀ i : ℕ, i ≤ N → z ^ i ∈ K) → z ∈ V)
    {f : G → ℝ} {D : ℝ} (hf : f 1 = 1)
    (hfs : ∀ z : G, z ∉ V → f z = 0) (hD : 1 ≤ D)
    (hdec : ∀ (x y : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ V) →
      ((n : ℝ) + 1) * |f (x * y) - f y| ≤ D) :
    f 1 = 1 ∧ (∀ z : G, z ∉ K → f z = 0) ∧ 1 ≤ (N : ℝ) * D ∧
    (∀ (x y : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ K) →
      ((n : ℝ) + 1) * |f (x * y) - f y| ≤ (N : ℝ) * D) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨hf, fun z hz => hfs z (fun h => hz (hVK h)), ?_, ?_⟩
  · nlinarith
  · intro x y n hx
    have hshort := hdec x y (n / N) (window_transfer hKV hx)
    have hnn : n + 1 ≤ N * (n / N + 1) := by
      have hm := Nat.mod_lt n (by omega : 0 < N)
      have he := Nat.mod_add_div n N
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hnr : (n : ℝ) + 1 ≤ (N : ℝ) * ((n / N : ℕ) + 1 : ℝ) := by
      exact_mod_cast hnn
    calc
      ((n : ℝ) + 1) * |f (x * y) - f y| ≤
          ((N : ℝ) * ((n / N : ℕ) + 1 : ℝ)) * |f (x * y) - f y| :=
        mul_le_mul_of_nonneg_right hnr (abs_nonneg _)
      _ = (N : ℝ) * (((n / N : ℕ) + 1 : ℝ) * |f (x * y) - f y|) := by ring
      _ ≤ (N : ℝ) * D := mul_le_mul_of_nonneg_left hshort (by positivity)

end Submission.Obl.hs304_escape_cutoff_decay
