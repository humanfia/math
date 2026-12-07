import Mathlib

open Finset Int

private lemma putnam_2006_b2_partial_sums
    (n : ℕ) (npos : n > 0) (p : ℕ → ℝ) (hp0 : p 0 = 0) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ∧
      ∃ m : ℤ, |(m : ℝ) + (p j - p i)| ≤ 1 / (n + 1 : ℝ) := by
  classical
  let f : ℕ → ℤ := fun k => ⌊Int.fract (p k) * (n + 1 : ℝ)⌋
  let D : Finset ℕ := Finset.range (n + 1)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hfract_mul_lt : ∀ k : ℕ, Int.fract (p k) * (n + 1 : ℝ) < (n : ℝ) + 1 := by
    intro k
    exact mul_lt_of_lt_one_left hn (Int.fract_lt_one (p k))
  have hf_le : ∀ k : ℕ, f k ≤ (n : ℤ) := by
    intro k
    exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by exact_mod_cast hfract_mul_lt k))
  by_cases hlast : ∃ k ∈ D, f k = (n : ℤ)
  · rcases hlast with ⟨k, hkD, hfk⟩
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkD)
    have hk_pos : 0 < k := by
      by_cases hk0 : k = 0
      · have hf0 : f 0 = 0 := by simp [f, hp0]
        have hn0 : (n : ℤ) = 0 := by simpa [hk0, hf0] using hfk.symm
        have hnnz : (n : ℤ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt npos)
        exact False.elim (hnnz hn0)
      · exact Nat.pos_of_ne_zero hk0
    have hfloor_le :
        (n : ℝ) ≤ Int.fract (p k) * (n + 1 : ℝ) := by
      simpa [f, hfk] using
        (Int.floor_le (Int.fract (p k) * (n + 1 : ℝ)))
    have hgap : 1 - Int.fract (p k) ≤ 1 / (n + 1 : ℝ) := by
      rw [le_div_iff₀ hn]
      nlinarith
    refine ⟨0, k, hk_pos, hk_le, - (⌊p k⌋ + 1), ?_⟩
    have hcalc :
        ((- (⌊p k⌋ + 1) : ℤ) : ℝ) + (p k - p 0) =
          Int.fract (p k) - 1 := by
      calc
        ((- (⌊p k⌋ + 1) : ℤ) : ℝ) + (p k - p 0)
            = ((- (⌊p k⌋ + 1) : ℤ) : ℝ) + p k := by rw [hp0, sub_zero]
        _ = p k - (⌊p k⌋ : ℝ) - 1 := by
          push_cast
          ring
        _ = Int.fract (p k) - 1 := by rw [Int.self_sub_floor]
    rw [hcalc, abs_of_nonpos]
    · simpa [sub_eq_add_neg] using hgap
    · exact sub_nonpos.mpr (Int.fract_lt_one (p k)).le
  · have hcard : (Finset.Ico (0 : ℤ) (n : ℤ)).card < D.card := by
      dsimp [D]
      rw [Int.card_Ico, Finset.card_range]
      simp
    have hmaps : ∀ k : ℕ, k ∈ D → f k ∈ Finset.Ico (0 : ℤ) (n : ℤ) := by
      intro k hk
      exact Finset.mem_Ico.mpr
        ⟨Int.floor_nonneg.mpr
            (mul_nonneg (Int.fract_nonneg (p k)) hn.le),
          lt_of_le_of_ne (hf_le k) (by
            intro h
            exact hlast ⟨k, hk, h⟩)⟩
    obtain ⟨x, hxD, y, hyD, hxy_ne, hxy_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    have close_pair {i j : ℕ} (hij : i < j) (hij_eq : f i = f j) (hjD : j ∈ D) :
        ∃ a b : ℕ, a < b ∧ b ≤ n ∧
          ∃ m : ℤ, |(m : ℝ) + (p b - p a)| ≤ 1 / (n + 1 : ℝ) := by
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjD)
      have hfloor :
          ⌊Int.fract (p j) * (n + 1 : ℝ)⌋ =
            ⌊Int.fract (p i) * (n + 1 : ℝ)⌋ := by
        simpa [f] using hij_eq.symm
      have hclose_mul :
          |Int.fract (p j) * (n + 1 : ℝ) -
              Int.fract (p i) * (n + 1 : ℝ)| ≤ 1 :=
        (Int.abs_sub_lt_one_of_floor_eq_floor hfloor).le
      have hclose :
          |Int.fract (p j) - Int.fract (p i)| ≤ 1 / (n + 1 : ℝ) := by
        have hmul :
            Int.fract (p j) * (n + 1 : ℝ) -
                Int.fract (p i) * (n + 1 : ℝ) =
              (Int.fract (p j) - Int.fract (p i)) * (n + 1 : ℝ) := by
          ring
        rw [hmul, abs_mul, abs_of_pos hn] at hclose_mul
        rw [le_div_iff₀ hn]
        exact hclose_mul
      refine ⟨i, j, hij, hj_le, ⌊p i⌋ - ⌊p j⌋, ?_⟩
      have hcalc :
          (((⌊p i⌋ - ⌊p j⌋ : ℤ) : ℝ) + (p j - p i)) =
            Int.fract (p j) - Int.fract (p i) := by
        calc
          (((⌊p i⌋ - ⌊p j⌋ : ℤ) : ℝ) + (p j - p i))
              = (p j - (⌊p j⌋ : ℝ)) - (p i - (⌊p i⌋ : ℝ)) := by
            push_cast
            ring
          _ = Int.fract (p j) - Int.fract (p i) := by
            rw [Int.self_sub_floor, Int.self_sub_floor]
      rw [hcalc]
      exact hclose
    rcases Nat.lt_or_gt_of_ne hxy_ne with hxy_lt | hyx_lt
    · exact close_pair hxy_lt hxy_eq hyD
    · exact close_pair hyx_lt hxy_eq.symm hxD

/--
Prove that, for every set $X = \{x_1, x_2, \dots, x_n\}$ of $n$ real numbers, there exists a non-empty subset $S$ of $X$ and an integer $m$ such that
\[
\left| m + \sum_{s \in S} s \right| \leq \frac{1}{n+1}.
\]
-/
theorem putnam_2006_b2
(n : ℕ)
(npos : n > 0)
(X : Finset ℝ)
(hXcard : X.card = n)
: (∃ S ⊆ X, S ≠ ∅ ∧ ∃ m : ℤ, |m + ∑ s ∈ S, s| ≤ 1 / (n + 1)) :=
by
  classical
  have hcard_subtype : Fintype.card X = n := by
    simpa using hXcard
  let e : X ≃ Fin n := Fintype.equivFinOfCardEq hcard_subtype
  let xAt : ℕ → ℝ := fun k =>
    if hk : k < n then ((e.symm ⟨k, hk⟩ : X) : ℝ) else 0
  let p : ℕ → ℝ := fun k => ∑ r ∈ Finset.range k, xAt r
  have hp0 : p 0 = 0 := by simp [p]
  obtain ⟨i, j, hij, hj_le, m, hm⟩ :=
    putnam_2006_b2_partial_sums n npos p hp0
  let S : Finset ℝ := (Finset.Ico i j).image xAt
  have hSsub : S ⊆ X := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
    have hr_lt_n : r < n := (Finset.mem_Ico.mp hr).2.trans_le hj_le
    dsimp [xAt]
    rw [dif_pos hr_lt_n]
    exact (e.symm ⟨r, hr_lt_n⟩).2
  have hSne : S ≠ ∅ := by
    have hi_mem : xAt i ∈ S :=
      Finset.mem_image.mpr ⟨i, by simpa [Finset.mem_Ico] using hij, rfl⟩
    exact Finset.ne_empty_of_mem hi_mem
  have hxAt_inj : Set.InjOn xAt (↑(Finset.Ico i j) : Set ℕ) := by
    intro a ha b hb hab
    have ha_lt_n : a < n := (Finset.mem_Ico.mp ha).2.trans_le hj_le
    have hb_lt_n : b < n := (Finset.mem_Ico.mp hb).2.trans_le hj_le
    have hsub :
        (e.symm ⟨a, ha_lt_n⟩ : X) = e.symm ⟨b, hb_lt_n⟩ := by
      apply Subtype.ext
      simpa [xAt, ha_lt_n, hb_lt_n] using hab
    exact congrArg Fin.val (e.symm.injective hsub)
  have hsum_image :
      ∑ s ∈ S, s = ∑ r ∈ Finset.Ico i j, xAt r := by
    simpa [S] using
      (Finset.sum_image (s := Finset.Ico i j) (g := xAt)
        (f := fun y : ℝ => y) hxAt_inj)
  have hsum_Ico :
      ∑ r ∈ Finset.Ico i j, xAt r = p j - p i := by
    simpa [p] using (Finset.sum_Ico_eq_sub xAt hij.le)
  refine ⟨S, hSsub, hSne, m, ?_⟩
  simpa [hsum_image, hsum_Ico] using hm
