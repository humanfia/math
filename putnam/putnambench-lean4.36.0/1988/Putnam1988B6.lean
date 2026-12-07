import Mathlib

open Set Filter Topology

/--
Prove that there exist an infinite number of ordered pairs $(a,b)$ of integers such that for every positive integer $t$, the number $at+b$ is a triangular number if and only if $t$ is a triangular number. (The triangular numbers are the $t_n=n(n+1)/2$ with $n$ in $\{0,1,2,\dots\}$.)
-/
theorem putnam_1988_b6
(trinums : Set ℤ)
(htrinums : trinums = {t : ℤ | ∃ n : ℤ, t ≥ 0 ∧ t = (n * (n + 1)) / 2})
: {(a, b) : ℤ × ℤ | ∀ t > 0, (a * t + b) ∈ trinums ↔ t ∈ trinums}.encard = ⊤ := by
  have nat_dvd_of_sq_dvd_sq : ∀ {m y : ℕ}, m ^ 2 ∣ y ^ 2 → m ∣ y := by
    intro m y h
    by_cases hm : m = 0
    · subst m
      simpa using h
    by_cases hy : y = 0
    · subst y
      exact dvd_zero m
    rw [← Nat.factorization_le_iff_dvd hm hy]
    have hfac : (m ^ 2).factorization ≤ (y ^ 2).factorization := by
      exact (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hm) (pow_ne_zero 2 hy)).2 h
    rw [Nat.factorization_pow, Nat.factorization_pow] at hfac
    intro p
    have hp := hfac p
    simp at hp ⊢
    omega
  have int_sq_factor_cancel :
      ∀ {m x y : ℤ}, 0 < m → 0 < x → m ^ 2 * x = y ^ 2 → ∃ z : ℤ, x = z ^ 2 := by
    intro m x y hmpos hxpos h
    let d := m.natAbs
    let X := x.natAbs
    let Y := y.natAbs
    have hnat : d ^ 2 * X = Y ^ 2 := by
      have h' := congrArg Int.natAbs h
      dsimp [d, X, Y]
      simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc] using h'
    have hdvdY : d ∣ Y := nat_dvd_of_sq_dvd_sq (by
      use X
      exact hnat.symm)
    rcases hdvdY with ⟨q, hq⟩
    refine ⟨(q : ℤ), ?_⟩
    have hdpos : 0 < d := by
      dsimp [d]
      exact Int.natAbs_pos.mpr (ne_of_gt hmpos)
    have hX : X = q ^ 2 := by
      rw [hq] at hnat
      nlinarith [hdpos]
    have hxnat : x = (X : ℤ) := by
      dsimp [X]
      exact Int.eq_natAbs_of_nonneg (le_of_lt hxpos)
    rw [hxnat, hX]
    norm_num
  have tri_mem_square : ∀ {x : ℤ}, x ∈ trinums → ∃ y : ℤ, 8 * x + 1 = y ^ 2 := by
    intro x hx
    rw [htrinums] at hx
    rcases hx with ⟨k, _hk_nonneg, hk⟩
    refine ⟨2 * k + 1, ?_⟩
    rw [hk]
    have hdiv : (2 : ℤ) ∣ k * (k + 1) := by
      simpa [even_iff_two_dvd] using (Int.even_mul_succ_self k)
    calc
      8 * ((k * (k + 1)) / 2) + 1 = 4 * (((k * (k + 1)) / 2) * 2) + 1 := by ring
      _ = 4 * (k * (k + 1)) + 1 := by rw [Int.ediv_mul_cancel hdiv]
      _ = (2 * k + 1) ^ 2 := by ring
  have square_mem_tri : ∀ {x y : ℤ}, 0 < x → 8 * x + 1 = y ^ 2 → x ∈ trinums := by
    intro x y hxpos h
    rw [htrinums]
    have hodd_sq : Odd (y ^ 2) := by
      rw [← h]
      use 4 * x
      ring
    have hyodd : Odd y := by
      rw [← Int.not_even_iff_odd]
      intro hyeven
      rcases hyeven with ⟨k, hk⟩
      rcases hodd_sq with ⟨l, hl⟩
      rw [hk] at hl
      ring_nf at hl
      omega
    rcases Odd.exists_bit1 hyodd with ⟨k, hk⟩
    refine ⟨k, le_of_lt hxpos, ?_⟩
    have hdiv : (2 : ℤ) ∣ k * (k + 1) := by
      simpa [even_iff_two_dvd] using (Int.even_mul_succ_self k)
    have h8 : 8 * x = 8 * ((k * (k + 1)) / 2) := by
      have h1 : 8 * x + 1 = 4 * (k * (k + 1)) + 1 := by
        rw [h, hk]
        ring
      have h2 : 8 * x = 4 * (k * (k + 1)) := by omega
      calc
        8 * x = 4 * (k * (k + 1)) := h2
        _ = 4 * (((k * (k + 1)) / 2) * 2) := by rw [Int.ediv_mul_cancel hdiv]
        _ = 8 * ((k * (k + 1)) / 2) := by ring
    exact mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) h8
  let F : ℕ → ℤ × ℤ := fun n =>
    (((8 * (n : ℤ) + 1) ^ 2), 8 * (n : ℤ) ^ 2 + 2 * (n : ℤ))
  have hFmem : ∀ n, F n ∈ {(a, b) : ℤ × ℤ | ∀ t > 0, (a * t + b) ∈ trinums ↔ t ∈ trinums} := by
    intro n
    change ∀ t > 0,
      (((8 * (n : ℤ) + 1) ^ 2) * t + (8 * (n : ℤ) ^ 2 + 2 * (n : ℤ))) ∈ trinums ↔
        t ∈ trinums
    intro t ht
    let m : ℤ := 8 * (n : ℤ) + 1
    let b : ℤ := 8 * (n : ℤ) ^ 2 + 2 * (n : ℤ)
    have hmpos : 0 < m := by
      dsimp [m]
      omega
    have hxpos : 0 < 8 * t + 1 := by nlinarith
    have hbnonneg : 0 ≤ b := by
      dsimp [b]
      positivity
    have hvalpos : 0 < m ^ 2 * t + b := by
      have hm2pos : 0 < m ^ 2 := by positivity
      have hprodpos : 0 < m ^ 2 * t := mul_pos hm2pos ht
      nlinarith
    have hkey : 8 * (m ^ 2 * t + b) + 1 = m ^ 2 * (8 * t + 1) := by
      dsimp [m, b]
      ring
    constructor
    · intro htri
      rcases tri_mem_square htri with ⟨y, hy⟩
      rcases int_sq_factor_cancel hmpos hxpos (hkey.symm.trans hy) with ⟨z, hz⟩
      exact square_mem_tri ht hz
    · intro httri
      rcases tri_mem_square httri with ⟨y, hy⟩
      have hsq : 8 * (m ^ 2 * t + b) + 1 = (m * y) ^ 2 := by
        rw [hkey, hy]
        ring
      exact square_mem_tri hvalpos hsq
  have hFinj : Function.Injective F := by
    intro n l h
    have hfst : (8 * (n : ℤ) + 1) ^ 2 = (8 * (l : ℤ) + 1) ^ 2 := congrArg Prod.fst h
    have hposn : 0 < 8 * (n : ℤ) + 1 := by omega
    have hposl : 0 < 8 * (l : ℤ) + 1 := by omega
    have hlin : (n : ℤ) = (l : ℤ) := by nlinarith
    exact_mod_cast hlin
  exact (Set.infinite_of_injective_forall_mem hFinj hFmem).encard_eq
