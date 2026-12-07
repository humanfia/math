import Mathlib

open Topology Filter Polynomial Set

private lemma putnam_2001_b1_fin_two_eq_zero_or_one (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

private lemma putnam_2001_b1_complement_count
    {n : ℕ} (hn' : Even n) (colors : Fin n → Fin n → Fin 2)
    (hzero : ∀ k, (∑ l, (if colors k l = 0 then 1 else 0)) = n / 2) :
    ∀ k, (∑ l, (if colors k l = 1 then 1 else 0)) = n / 2 := by
  intro k
  have hsum :
      (∑ l : Fin n,
          ((if colors k l = 0 then 1 else 0) + (if colors k l = 1 then 1 else 0))) = n := by
    calc
      (∑ l : Fin n,
          ((if colors k l = 0 then 1 else 0) + (if colors k l = 1 then 1 else 0)))
          = (∑ l : Fin n, 1) := by
            apply Finset.sum_congr rfl
            intro l _
            rcases putnam_2001_b1_fin_two_eq_zero_or_one (colors k l) with h0 | h1
            · simp [h0]
            · simp [h1]
      _ = n := by simp
  have hsplit :
      (∑ l : Fin n, (if colors k l = 0 then 1 else 0)) +
        (∑ l : Fin n, (if colors k l = 1 then 1 else 0)) = n := by
    simpa [Finset.sum_add_distrib] using hsum
  have hn_even_eq : n = 2 * (n / 2) := by
    rcases hn' with ⟨m, hm⟩
    rw [hm]
    omega
  have hred := hzero k
  omega

private lemma putnam_2001_b1_colored_sum_eq
    {n : ℕ} (nums : Fin n → Fin n → ℤ) (colors : Fin n → Fin n → Fin 2) (c : Fin 2)
    (hnums : ∀ k l, nums k l = k * n + l + 1)
    (hrows : ∀ k, (∑ l, (if colors k l = c then 1 else 0)) = n / 2)
    (hcols : ∀ l, (∑ k, (if colors k l = c then 1 else 0)) = n / 2) :
    (∑ k, ∑ l, (if colors k l = c then nums k l else 0)) =
      (∑ k : Fin n, (((k : ℤ) * (n : ℤ) + 1) * (n / 2 : ℤ))) +
        (∑ l : Fin n, ((l : ℤ) * (n / 2 : ℤ))) := by
  have hrowPart :
      (∑ k : Fin n, ∑ l : Fin n,
          (if colors k l = c then ((k : ℤ) * (n : ℤ) + 1) else 0)) =
        (∑ k : Fin n, (((k : ℤ) * (n : ℤ) + 1) * (n / 2 : ℤ))) := by
    apply Finset.sum_congr rfl
    intro k _
    have hrowInt :
        (∑ l : Fin n, (if colors k l = c then (1 : ℤ) else 0)) = (n / 2 : ℤ) := by
      exact_mod_cast hrows k
    calc
      (∑ l : Fin n, if colors k l = c then ((k : ℤ) * (n : ℤ) + 1) else 0)
          = (∑ l : Fin n, (if colors k l = c then (1 : ℤ) else 0)) *
              ((k : ℤ) * (n : ℤ) + 1) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro l _
            by_cases h : colors k l = c <;> simp [h]
      _ = (n / 2 : ℤ) * ((k : ℤ) * (n : ℤ) + 1) := by rw [hrowInt]
      _ = ((k : ℤ) * (n : ℤ) + 1) * (n / 2 : ℤ) := by ring
  have hcolPart :
      (∑ k : Fin n, ∑ l : Fin n,
          (if colors k l = c then (l : ℤ) else 0)) =
        (∑ l : Fin n, ((l : ℤ) * (n / 2 : ℤ))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    have hcolInt :
        (∑ k : Fin n, (if colors k l = c then (1 : ℤ) else 0)) = (n / 2 : ℤ) := by
      exact_mod_cast hcols l
    calc
      (∑ k : Fin n, if colors k l = c then (l : ℤ) else 0)
          = (∑ k : Fin n, (if colors k l = c then (1 : ℤ) else 0)) * (l : ℤ) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            by_cases h : colors k l = c <;> simp [h]
      _ = (n / 2 : ℤ) * (l : ℤ) := by rw [hcolInt]
      _ = (l : ℤ) * (n / 2 : ℤ) := by ring
  calc
    (∑ k : Fin n, ∑ l : Fin n, (if colors k l = c then nums k l else 0))
        = (∑ k : Fin n, ∑ l : Fin n,
            ((if colors k l = c then ((k : ℤ) * (n : ℤ) + 1) else 0) +
              (if colors k l = c then (l : ℤ) else 0))) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          by_cases h : colors k l = c
          · simp [h, hnums k l]
            ring
          · simp [h]
    _ = (∑ k : Fin n, ∑ l : Fin n,
            (if colors k l = c then ((k : ℤ) * (n : ℤ) + 1) else 0)) +
          (∑ k : Fin n, ∑ l : Fin n,
            (if colors k l = c then (l : ℤ) else 0)) := by
          simp [Finset.sum_add_distrib]
    _ = (∑ k : Fin n, (((k : ℤ) * (n : ℤ) + 1) * (n / 2 : ℤ))) +
        (∑ l : Fin n, ((l : ℤ) * (n / 2 : ℤ))) := by
          rw [hrowPart, hcolPart]

/--
Let $n$ be an even positive integer. Write the numbers $1,2,\ldots,n^2$ in the squares of an $n \times n$ grid so that the $k$-th row, from left to right, is $(k-1)n+1,(k-1)n+2,\ldots,(k-1)n+n$. Color the squares of the grid so that half of the squares in each row and in each column are red and the other half are black (a checkerboard coloring is one possibility). Prove that for each coloring, the sum of the numbers on the red squares is equal to the sum of the numbers on the black squares.
-/
theorem putnam_2001_b1
  (n : ℕ)
  (hn : n > 0) (hn' : Even n)
  (nums : Fin n → Fin n → ℤ)
  (colors : Fin n → Fin n → Fin 2)
  (hnums : ∀ k l, nums k l = k * n + l + 1)
  (hcolorsrows : ∀ k, (∑ l, (if (colors k l = 0) then 1 else 0)) = n / 2)
  (hcolorscols : ∀ l, (∑ k, (if (colors k l = 0) then 1 else 0)) = n / 2) :
  (∑ k, ∑ l, (if (colors k l = 0) then (nums k l) else 0)) = (∑ k, ∑ l, (if (colors k l = 1) then (nums k l) else 0)) :=
by
  have _hnpos := hn
  have hrowsOne :
      ∀ k, (∑ l, (if colors k l = 1 then 1 else 0)) = n / 2 :=
    putnam_2001_b1_complement_count hn' colors hcolorsrows
  have hcolsOne :
      ∀ l, (∑ k, (if colors k l = 1 then 1 else 0)) = n / 2 :=
    putnam_2001_b1_complement_count hn' (fun l k => colors k l) hcolorscols
  calc
    (∑ k, ∑ l, (if colors k l = 0 then nums k l else 0))
        = (∑ k : Fin n, (((k : ℤ) * (n : ℤ) + 1) * (n / 2 : ℤ))) +
            (∑ l : Fin n, ((l : ℤ) * (n / 2 : ℤ))) := by
          exact putnam_2001_b1_colored_sum_eq nums colors 0 hnums hcolorsrows hcolorscols
    _ = (∑ k, ∑ l, (if colors k l = 1 then nums k l else 0)) := by
          exact (putnam_2001_b1_colored_sum_eq nums colors 1 hnums hrowsOne hcolsOne).symm
