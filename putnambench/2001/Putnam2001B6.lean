import Mathlib

open Topology Filter Polynomial Set

private def putnam_2001_b6_good (a : ℤ → ℝ) (n : ℤ) : Prop :=
  n > 0 ∧ ∀ i ∈ Set.Icc 1 (n - 1), a (n - i) + a (n + i) < 2 * a n

private lemma putnam_2001_b6_exists_pos_lt_finset {α : Type*} (s : Finset α) (b : α → ℝ)
    (hb : ∀ x ∈ s, 0 < b x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ε < b x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, by norm_num, by simp⟩
  | insert x s hx ih =>
      have hb_tail : ∀ y ∈ s, 0 < b y := by
        intro y hy
        exact hb y (by simp [hy])
      rcases ih hb_tail with ⟨ε, hεpos, hεlt⟩
      have hbx : 0 < b x := hb x (by simp)
      refine ⟨min (ε / 2) (b x / 2), ?_, ?_⟩
      · exact lt_min (by linarith) (by linarith)
      · intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        · exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hεlt y hy])

private lemma putnam_2001_b6_strict_mono_on_pos {a : ℤ → ℝ}
    (hinc : ∀ n ≥ 1, a n > 0 ∧ a n < a (n + 1)) :
    StrictMonoOn a (Set.Ici (1 : ℤ)) := by
  refine strictMonoOn_of_lt_add_one Set.ordConnected_Ici ?_
  intro n _ hn _
  exact (hinc n hn).2

private lemma putnam_2001_b6_good_of_support {a : ℤ → ℝ} {ε : ℝ} {n : ℤ}
    (hn : 1 ≤ n)
    (hmax : ∀ k : ℤ, 1 ≤ k → a k - ε * (k : ℝ) ≤ a n - ε * (n : ℝ))
    (hmax_strict_right : ∀ k : ℤ, n < k → a k - ε * (k : ℝ) < a n - ε * (n : ℝ)) :
    putnam_2001_b6_good a n := by
  constructor
  · linarith
  · intro i hi
    have hleft : 1 ≤ n - i := by linarith [hi.2]
    have hright_gt : n < n + i := by linarith [hi.1]
    have hL := hmax (n - i) hleft
    have hR := hmax_strict_right (n + i) hright_gt
    have hsum :
        (a (n - i) - ε * ((n - i : ℤ) : ℝ)) +
            (a (n + i) - ε * ((n + i : ℤ) : ℝ)) <
          (a n - ε * (n : ℝ)) + (a n - ε * (n : ℝ)) :=
      add_lt_add_of_le_of_lt hL hR
    norm_num at hsum ⊢
    nlinarith

private lemma putnam_2001_b6_exists_good_gt {a : ℤ → ℝ}
    (hinc : ∀ n ≥ 1, a n > 0 ∧ a n < a (n + 1))
    (hlim : Tendsto (fun n : ℤ => a (n + 1) / (n + 1)) atTop (𝓝 0))
    (B : ℤ) :
    ∃ n : ℤ, B < n ∧ putnam_2001_b6_good a n := by
  classical
  let j : ℤ := max 1 (B + 1)
  have hj₁ : 1 ≤ j := le_max_left _ _
  have hBj : B < j := lt_of_lt_of_le (lt_add_one B) (le_max_right _ _)
  have hjpos : 0 < (j : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hj₁)
  have haj_pos : 0 < a j := (hinc j hj₁).1
  have hmono := putnam_2001_b6_strict_mono_on_pos hinc
  let P : Finset ℤ := Finset.Ico 1 j
  have hbounds_pos :
      ∀ k ∈ P, 0 < (a j - a k) / (((j - k : ℤ) : ℝ)) := by
    intro k hk
    have hk₁ : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkj : k < j := (Finset.mem_Ico.mp hk).2
    have hakj : a k < a j := hmono hk₁ hj₁ hkj
    have hden : 0 < (((j - k : ℤ) : ℝ)) := by
      exact_mod_cast sub_pos.mpr hkj
    exact div_pos (sub_pos.mpr hakj) hden
  rcases putnam_2001_b6_exists_pos_lt_finset P
      (fun k : ℤ => (a j - a k) / (((j - k : ℤ) : ℝ))) hbounds_pos with
    ⟨δ, hδpos, hδlt⟩
  let ε : ℝ := min (δ / 2) (a j / (2 * (j : ℝ)))
  have hεpos : 0 < ε := by
    have hden : 0 < 2 * (j : ℝ) := by nlinarith
    exact lt_min (by linarith) (div_pos haj_pos hden)
  have hε_lt_δ : ε < δ := by
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_j : ε ≤ a j / (2 * (j : ℝ)) := min_le_right _ _
  have hfj_pos : 0 < a j - ε * (j : ℝ) := by
    have hmul_le : ε * (j : ℝ) ≤ a j / 2 := by
      calc
        ε * (j : ℝ) ≤ (a j / (2 * (j : ℝ))) * (j : ℝ) :=
          mul_le_mul_of_nonneg_right hε_le_j hjpos.le
        _ = a j / 2 := by field_simp [ne_of_gt hjpos]
    nlinarith
  have hprev_lt :
      ∀ k ∈ P, a k - ε * (k : ℝ) < a j - ε * (j : ℝ) := by
    intro k hk
    have hkj : k < j := (Finset.mem_Ico.mp hk).2
    have hden : 0 < (((j - k : ℤ) : ℝ)) := by
      exact_mod_cast sub_pos.mpr hkj
    have hεratio : ε < (a j - a k) / (((j - k : ℤ) : ℝ)) :=
      lt_trans hε_lt_δ (hδlt k hk)
    have hmul : ε * (((j - k : ℤ) : ℝ)) < a j - a k := by
      exact (lt_div_iff₀ hden).mp hεratio
    norm_num at hmul ⊢
    nlinarith
  have hratio_tendsto : Tendsto (fun k : ℤ => a k / (k : ℝ)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℤ => k - 1) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro C
      refine ⟨C + 1, ?_⟩
      intro k hk
      linarith
    refine (hlim.comp hshift).congr' ?_
    exact Eventually.of_forall fun k => by
      change a ((k - 1) + 1) / (((k - 1 : ℤ) : ℝ) + 1) = a k / (k : ℝ)
      have hk_int : (k - 1 + 1 : ℤ) = k := by omega
      have hk_real : (((k - 1 : ℤ) : ℝ) + 1) = (k : ℝ) := by
        norm_num [Int.cast_sub]
      rw [hk_int, hk_real]
  have hevent : ∀ᶠ k in atTop, a k / (k : ℝ) < ε / 2 :=
    hratio_tendsto.eventually_lt_const (by linarith)
  rcases eventually_atTop.mp hevent with ⟨K, hK⟩
  let M : ℤ := max K j
  have hKM : K ≤ M := le_max_left _ _
  have hjM : j ≤ M := le_max_right _ _
  let f : ℤ → ℝ := fun k => a k - ε * (k : ℝ)
  have htail_neg : ∀ k : ℤ, M < k → f k < 0 := by
    intro k hkM
    have hkK : K ≤ k := hKM.trans hkM.le
    have hratio := hK k hkK
    have hkpos_int : 0 < k := by
      have hj_int_pos : 0 < j := (show (0 : ℤ) < 1 by norm_num).trans_le hj₁
      exact hj_int_pos.trans (hjM.trans_lt hkM)
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast hkpos_int
    have hmul : a k < (ε / 2) * (k : ℝ) := by
      have h := mul_lt_mul_of_pos_right hratio hkpos
      field_simp [ne_of_gt hkpos] at h
      nlinarith
    dsimp [f]
    nlinarith
  let S : Finset ℤ := Finset.Icc 1 M
  have hjS : j ∈ S := by
    simp [S, hj₁, hjM]
  let vals : Finset ℝ := S.image f
  have hvals_ne : vals.Nonempty := ⟨f j, by exact Finset.mem_image.mpr ⟨j, hjS, rfl⟩⟩
  let v : ℝ := vals.max' hvals_ne
  have hv_mem : v ∈ vals := Finset.max'_mem vals hvals_ne
  let T : Finset ℤ := S.filter fun k => f k = v
  have hT_ne : T.Nonempty := by
    rcases Finset.mem_image.mp hv_mem with ⟨k, hkS, hk⟩
    exact ⟨k, by simp [T, hkS, hk]⟩
  let n : ℤ := T.max' hT_ne
  have hnT : n ∈ T := Finset.max'_mem T hT_ne
  have hnS : n ∈ S := (Finset.mem_filter.mp hnT).1
  have hfn : f n = v := (Finset.mem_filter.mp hnT).2
  have hn₁ : 1 ≤ n := (Finset.mem_Icc.mp hnS).1
  have hfj_le_fn : f j ≤ f n := by
    have hfj_vals : f j ∈ vals := Finset.mem_image.mpr ⟨j, hjS, rfl⟩
    have hle : f j ≤ v := Finset.le_max' vals (f j) hfj_vals
    simpa [hfn]
  have hfn_pos : 0 < f n := by
    exact lt_of_lt_of_le (by simpa [f] using hfj_pos) hfj_le_fn
  have hmax_fin : ∀ k ∈ S, f k ≤ f n := by
    intro k hkS
    have hfk_vals : f k ∈ vals := Finset.mem_image.mpr ⟨k, hkS, rfl⟩
    have hle : f k ≤ v := Finset.le_max' vals (f k) hfk_vals
    simpa [hfn]
  have hmax_all : ∀ k : ℤ, 1 ≤ k → f k ≤ f n := by
    intro k hk₁
    by_cases hkMle : k ≤ M
    · exact hmax_fin k (by simp [S, hk₁, hkMle])
    · have hMk : M < k := lt_of_not_ge hkMle
      exact (htail_neg k hMk).le.trans (le_of_lt hfn_pos)
  have hstrict_right : ∀ k : ℤ, n < k → f k < f n := by
    intro k hnk
    by_cases hkMle : k ≤ M
    · have hk₁ : 1 ≤ k := hn₁.trans hnk.le
      have hkS : k ∈ S := by simp [S, hk₁, hkMle]
      have hle : f k ≤ f n := hmax_fin k hkS
      have hne : f k ≠ f n := by
        intro heq
        have hkT : k ∈ T := by
          simp [T, hkS, heq, hfn]
        have hk_le_n : k ≤ n := Finset.le_max' T k hkT
        linarith
      exact lt_of_le_of_ne hle hne
    · exact (htail_neg k (lt_of_not_ge hkMle)).trans hfn_pos
  have hn_gt_B : B < n := by
    by_contra hnot
    have hnleB : n ≤ B := le_of_not_gt hnot
    have hnltj : n < j := hnleB.trans_lt hBj
    have hnP : n ∈ P := by
      simp [P, hn₁, hnltj]
    have hlt := hprev_lt n hnP
    linarith
  refine ⟨n, hn_gt_B, ?_⟩
  simpa [f] using putnam_2001_b6_good_of_support (a := a) (ε := ε) hn₁
    (by simpa [f] using hmax_all)
    (by simpa [f] using hstrict_right)

-- Note: uses (ℤ → ℝ) instead of (Set.Ici 1 → ℝ)
abbrev putnam_2001_b6_solution : Prop := True
-- True
/--
Assume that $(a_n)_{n \geq 1}$ is an increasing sequence of positive real numbers such that $\lim a_n/n=0$. Must there exist infinitely many positive integers $n$ such that $a_{n-i}+a_{n+i}<2a_n$ for $i=1,2,\ldots,n-1$?
-/
theorem putnam_2001_b6 :
  (∀ a : ℤ → ℝ,
    (∀ n ≥ 1, a n > 0 ∧ a n < a (n + 1)) →
    (Tendsto (fun n : ℤ => a (n + 1) / (n + 1)) atTop (𝓝 0)) →
    {n : ℤ | n > 0 ∧ (∀ i ∈ Set.Icc 1 (n - 1), a (n - i) + a (n + i) < 2 * a n)}.Infinite)
  ↔ putnam_2001_b6_solution :=
by
  constructor
  · intro _
    trivial
  · intro _ a hinc hlim
    refine Set.infinite_of_forall_exists_gt ?_
    intro B
    rcases putnam_2001_b6_exists_good_gt hinc hlim B with ⟨n, hnB, hgood⟩
    exact ⟨n, by simpa [putnam_2001_b6_good] using hgood, hnB⟩
