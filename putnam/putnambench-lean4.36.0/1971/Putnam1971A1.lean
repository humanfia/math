import Mathlib

open Set

/--
Let $S$ be a set of $9$ lattice points (points with integer coordinates) in $3$-dimensional Euclidean space. Prove that there exists a lattice point along the interior of some line segment that joins two distinct points in $S$.
-/
theorem putnam_1971_a1
(S : Set (ℤ × ℤ × ℤ))
(hS : S.ncard = 9)
(L : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → Set (ℝ × ℝ × ℝ))
(hL : L = fun ((a, b, c), (d, e, f)) =>
{(t*a + (1-t)*d, t*b + (1-t)*e, t*c + (1-t)*f) | t ∈ Ioo (0 : ℝ) 1})
: ∃ x y z : ℤ, ∃ P Q : ℤ × ℤ × ℤ, P ∈ S ∧ Q ∈ S ∧ P ≠ Q ∧ ((x : ℝ), (y : ℝ), (z : ℝ)) ∈ L (P, Q) :=
by
  classical
  let parity : ℤ × ℤ × ℤ → ZMod 2 × ZMod 2 × ZMod 2 := fun P =>
    ((P.1 : ZMod 2), (P.2.1 : ZMod 2), (P.2.2 : ZMod 2))
  have hcard : (Set.univ : Set (ZMod 2 × ZMod 2 × ZMod 2)).ncard < S.ncard := by
    rw [hS, Set.ncard_univ]
    norm_num [Nat.card_prod]
  obtain ⟨P, hPS, Q, hQS, hPQ, hparity⟩ :=
    Set.exists_ne_map_eq_of_ncard_lt_of_maps_to (s := S)
      (t := (Set.univ : Set (ZMod 2 × ZMod 2 × ZMod 2)))
      (f := parity) hcard (by intro A hA; simp)
  rcases P with ⟨a, b, c⟩
  rcases Q with ⟨d, e, f⟩
  have h_even_sum {m n : ℤ} (hmn : (m : ZMod 2) = (n : ZMod 2)) : Even (m + n) := by
    rw [← ZMod.intCast_eq_zero_iff_even]
    calc
      ((m + n : ℤ) : ZMod 2) = (m : ZMod 2) + (n : ZMod 2) := by norm_num
      _ = (n : ZMod 2) + (n : ZMod 2) := by rw [hmn]
      _ = 0 := by
        rw [← two_mul]
        rw [show (2 : ZMod 2) = 0 by exact ZMod.natCast_self 2, zero_mul]
  have hxa : (a : ZMod 2) = (d : ZMod 2) := by
    simpa [parity] using congrArg Prod.fst hparity
  have hyb : (b : ZMod 2) = (e : ZMod 2) := by
    simpa [parity] using congrArg (fun q : ZMod 2 × ZMod 2 × ZMod 2 => q.2.1) hparity
  have hzc : (c : ZMod 2) = (f : ZMod 2) := by
    simpa [parity] using congrArg (fun q : ZMod 2 × ZMod 2 × ZMod 2 => q.2.2) hparity
  obtain ⟨x, hx⟩ := h_even_sum hxa
  obtain ⟨y, hy⟩ := h_even_sum hyb
  obtain ⟨z, hz⟩ := h_even_sum hzc
  refine ⟨x, y, z, (a, b, c), (d, e, f), hPS, hQS, hPQ, ?_⟩
  have midpoint {m n r : ℤ} (h : m + n = r + r) :
      (r : ℝ) = (1 / 2 : ℝ) * m + (1 - (1 / 2 : ℝ)) * n := by
    have hR : (m : ℝ) + (n : ℝ) = (r : ℝ) + (r : ℝ) := by exact_mod_cast h
    nlinarith
  have hxmid := midpoint hx
  have hymid := midpoint hy
  have hzmid := midpoint hz
  rw [hL]
  refine ⟨(1 / 2 : ℝ), ?_, ?_⟩
  · norm_num
  · ext <;> simp [hxmid, hymid, hzmid]
