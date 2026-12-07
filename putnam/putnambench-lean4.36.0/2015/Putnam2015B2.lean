import Mathlib

set_option linter.unusedSimpArgs false

namespace Putnam2015B2

def nextC (d r : ℕ) : ℕ :=
  match r with
  | 0 => 6
  | 1 => match d with | 5 => 7 | 6 => 6 | _ => 5
  | _ => 7

def c : ℕ → ℕ
  | n => if h : n = 0 then 6 else nextC (c (n / 3)) (n % 3)
termination_by n => n
decreasing_by
  have hn : 0 < n := Nat.pos_of_ne_zero h
  exact Nat.div_lt_self hn (by norm_num : 1 < 3)

lemma c_zero : c 0 = 6 := by
  rw [c]
  simp

lemma c_three_mul (q : ℕ) : c (3 * q) = 6 := by
  by_cases hq : q = 0
  · subst q
    rw [c]
    simp
  · rw [c]
    have hne : 3 * q ≠ 0 := by omega
    have hmod : (3 * q) % 3 = 0 := by omega
    simp [hne, hmod, nextC]

lemma c_three_mul_add_one (q : ℕ) :
    c (3 * q + 1) = match c q with | 5 => 7 | 6 => 6 | _ => 5 := by
  rw [c]
  have hdiv : (3 * q + 1) / 3 = q := by omega
  have hmod : (3 * q + 1) % 3 = 1 := by omega
  simp [hdiv, hmod, nextC]

lemma c_three_mul_add_two (q : ℕ) : c (3 * q + 2) = 7 := by
  rw [c]
  have hmod : (3 * q + 2) % 3 = 2 := by omega
  simp [hmod, nextC]

lemma c_mem (n : ℕ) : c n = 5 ∨ c n = 6 ∨ c n = 7 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases h0 : n = 0
      · subst n
        rw [c]
        simp
      · rw [c]
        have hn : 0 < n := Nat.pos_of_ne_zero h0
        have hlt : n / 3 < n := Nat.div_lt_self hn (by norm_num : 1 < 3)
        have ih' := ih (n / 3) hlt
        have hmod : n % 3 < 3 := Nat.mod_lt n (by norm_num)
        rcases ih' with h5 | h6 | h7
        · interval_cases n % 3 <;> simp [h0, nextC, h5]
        · interval_cases n % 3 <;> simp [h0, nextC, h6]
        · interval_cases n % 3 <;> simp [h0, nextC, h7]

lemma c_ge_five (n : ℕ) : 5 ≤ c n := by
  rcases c_mem n with h | h | h <;> omega

lemma c_le_seven (n : ℕ) : c n ≤ 7 := by
  rcases c_mem n with h | h | h <;> omega

def sumRange (sums : ℕ → ℕ) (lo hi : ℕ) : Set ℕ :=
  sums '' Set.Ico lo hi

def blockTaken (q d r : ℕ) : Set ℕ :=
  {x | ∃ o, x = 10 * q + o ∧ 1 ≤ o ∧
    match r with
    | 0 => False
    | 1 => o ≤ 3
    | 2 => o ≤ 7 ∧ o ≠ d
    | _ => o ≤ 10 ∧ o ≠ d}

lemma mem_blockTaken_one {q d x : ℕ} :
    x ∈ blockTaken q d 1 ↔ ∃ o, x = 10 * q + o ∧ 1 ≤ o ∧ o ≤ 3 := Iff.rfl

def stageSet (sums : ℕ → ℕ) (q r : ℕ) : Set ℕ :=
  Set.Ici (10 * q + 1) \ (sumRange sums q (3 * q + r) ∪ blockTaken q (c q) r)

lemma sInf_eq_of_min {S : Set ℕ} {a : ℕ} (ha : a ∈ S)
    (hmin : ∀ x, x ∈ S → a ≤ x) : sInf S = a := by
  exact le_antisymm (Nat.sInf_le ha) (hmin _ (Nat.sInf_mem ⟨a, ha⟩))

lemma encard_ge_three_of_mem {S : Set ℕ} {a b c' : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc' : c' ∈ S)
    (hab : a ≠ b) (hac : a ≠ c') (hbc : b ≠ c') : 3 ≤ S.encard := by
  have hsub : ({a, b, c'} : Set ℕ) ⊆ S := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc'
  have hcard : ({a, b, c'} : Set ℕ).encard = 3 := by
    rw [Set.encard_eq_three]
    exact ⟨a, b, c', hab, hac, hbc, rfl⟩
  calc
    (3 : ℕ∞) = ({a, b, c'} : Set ℕ).encard := hcard.symm
    _ ≤ S.encard := Set.encard_le_encard hsub

lemma not_mem_sumRange_of_offset {sums : ℕ → ℕ} {q r o : ℕ}
    (hform : ∀ m, m < 3 * q + r → sums m = 10 * m + c m)
    (ho : o ≤ 10) (hone : o ≠ c q) :
    10 * q + o ∉ sumRange sums q (3 * q + r) := by
  rintro ⟨m, hm, hmx⟩
  rcases hm with ⟨hmq, hmlt⟩
  have hfm := hform m hmlt
  by_cases hmqeq : m = q
  · subst m
    rw [hfm] at hmx
    have : o = c q := by omega
    exact hone this
  · have hmgt : q < m := by omega
    have hge := c_ge_five m
    rw [hfm] at hmx
    omega

lemma mem_stageSet_of_offset {sums : ℕ → ℕ} {q r o : ℕ}
    (hform : ∀ m, m < 3 * q + r → sums m = 10 * m + c m)
    (ho1 : 1 ≤ o) (ho10 : o ≤ 10) (hone : o ≠ c q)
    (hnotTaken : 10 * q + o ∉ blockTaken q (c q) r) :
    10 * q + o ∈ stageSet sums q r := by
  refine ⟨by simp [Set.mem_Ici]; omega, ?_⟩
  rintro (hsum | htaken)
  · exact not_mem_sumRange_of_offset hform ho10 hone hsum
  · exact hnotTaken htaken

lemma blockTaken_one_of_lt {q d x : ℕ} (hxge : 10 * q + 1 ≤ x)
    (hxlt : x < 10 * q + 4) : x ∈ blockTaken q d 1 := by
  simp [blockTaken]
  refine ⟨x - 10 * q, ?_, ?_, ?_⟩ <;> omega

lemma blockTaken_two_of_lt_ne {q d x : ℕ} (hxge : 10 * q + 1 ≤ x)
    (hxlt : x < 10 * q + 8) (hxd : x ≠ 10 * q + d) :
    x ∈ blockTaken q d 2 := by
  simp [blockTaken]
  refine ⟨x - 10 * q, ?_, ?_, ?_, ?_⟩ <;> omega

lemma not_blockTaken_one_of_offset {q d o : ℕ} (ho : 4 ≤ o) :
    10 * q + o ∉ blockTaken q d 1 := by
  intro hmem
  rcases mem_blockTaken_one.1 hmem with ⟨o', hEq, ho1, ho3⟩
  omega

lemma not_blockTaken_two_of_offset {q d o : ℕ} (ho : 8 ≤ o) :
    10 * q + o ∉ blockTaken q d 2 := by
  rintro ⟨o', hEq, ho1, ho7, hne⟩
  omega

lemma sum_mem_sumRange_self {sums : ℕ → ℕ} {q r : ℕ} (hr : q < 3 * q + r) :
    sums q ∈ sumRange sums q (3 * q + r) := by
  exact ⟨q, ⟨le_rfl, hr⟩, rfl⟩

lemma stageSet_not_sum {sums : ℕ → ℕ} {q r x : ℕ}
    (hx : x ∈ stageSet sums q r) : x ∉ sumRange sums q (3 * q + r) := by
  exact fun h => hx.2 (Or.inl h)

lemma stageSet_not_taken {sums : ℕ → ℕ} {q r x : ℕ}
    (hx : x ∈ stageSet sums q r) : x ∉ blockTaken q (c q) r := by
  exact fun h => hx.2 (Or.inr h)

lemma stageSet_ne_skip {sums : ℕ → ℕ} {q r x : ℕ}
    (hform : ∀ m, m < 3 * q + r → sums m = 10 * m + c m)
    (hr : q < 3 * q + r) (hx : x ∈ stageSet sums q r) :
    x ≠ 10 * q + c q := by
  intro h
  have hsq := hform q hr
  have hmem : x ∈ sumRange sums q (3 * q + r) := by
    rw [h, ← hsq]
    exact sum_mem_sumRange_self hr
  exact stageSet_not_sum hx hmem

lemma stage0_mem_one {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q → sums m = 10 * m + c m) :
    10 * q + 1 ∈ stageSet sums q 0 := by
  refine mem_stageSet_of_offset (r := 0) hform (by omega) (by omega) ?_ ?_
  · have hge := c_ge_five q
    omega
  · simp [blockTaken]

lemma stage0_mem_two {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q → sums m = 10 * m + c m) :
    10 * q + 2 ∈ stageSet sums q 0 := by
  refine mem_stageSet_of_offset (r := 0) hform (by omega) (by omega) ?_ ?_
  · have hge := c_ge_five q
    omega
  · simp [blockTaken]

lemma stage0_mem_three {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q → sums m = 10 * m + c m) :
    10 * q + 3 ∈ stageSet sums q 0 := by
  refine mem_stageSet_of_offset (r := 0) hform (by omega) (by omega) ?_ ?_
  · have hge := c_ge_five q
    omega
  · simp [blockTaken]

lemma stage0_encard {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q → sums m = 10 * m + c m) :
    3 ≤ (stageSet sums q 0).encard := by
  exact encard_ge_three_of_mem (stage0_mem_one hform) (stage0_mem_two hform)
    (stage0_mem_three hform) (by omega) (by omega) (by omega)

lemma stage0_sInf0 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q → sums m = 10 * m + c m) :
    sInf (stageSet sums q 0) = 10 * q + 1 := by
  refine sInf_eq_of_min (stage0_mem_one hform) ?_
  intro x hx
  exact hx.1

lemma stage0_sInf1 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q → sums m = 10 * m + c m) :
    sInf (stageSet sums q 0 \ {10 * q + 1}) = 10 * q + 2 := by
  refine sInf_eq_of_min ?_ ?_
  · exact ⟨stage0_mem_two hform, by simp⟩
  · intro x hx
    have hxge : 10 * q + 1 ≤ x := hx.1.1
    have hne : x ≠ 10 * q + 1 := by
      intro h
      exact hx.2 (by simp [h])
    omega

lemma stage0_sInf2 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q → sums m = 10 * m + c m) :
    sInf (stageSet sums q 0 \ {10 * q + 1, 10 * q + 2}) = 10 * q + 3 := by
  refine sInf_eq_of_min ?_ ?_
  · exact ⟨stage0_mem_three hform, by simp⟩
  · intro x hx
    have hxge : 10 * q + 1 ≤ x := hx.1.1
    have hne1 : x ≠ 10 * q + 1 := by
      intro h
      exact hx.2 (by simp [h])
    have hne2 : x ≠ 10 * q + 2 := by
      intro h
      exact hx.2 (by simp [h])
    omega

lemma stage1_mem_offset {sums : ℕ → ℕ} {q o : ℕ}
    (hform : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m)
    (ho4 : 4 ≤ o) (ho10 : o ≤ 10) (hone : o ≠ c q) :
    10 * q + o ∈ stageSet sums q 1 := by
  exact mem_stageSet_of_offset (r := 1) hform (by omega) ho10 hone
    (not_blockTaken_one_of_offset ho4)

lemma stage1_lower_four {sums : ℕ → ℕ} {q x : ℕ}
    (hx : x ∈ stageSet sums q 1) : 10 * q + 4 ≤ x := by
  have hxge : 10 * q + 1 ≤ x := hx.1
  by_contra hlt
  exact stageSet_not_taken hx (blockTaken_one_of_lt hxge (by omega))

lemma stage1_sInf0 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m) :
    sInf (stageSet sums q 1) = 10 * q + 4 := by
  refine sInf_eq_of_min ?_ ?_
  · refine stage1_mem_offset hform (by omega) (by omega) ?_
    have hge := c_ge_five q
    omega
  · intro x hx
    exact stage1_lower_four hx

lemma stage1_sInf1_of_c5 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m)
    (hcq : c q = 5) :
    sInf (stageSet sums q 1 \ {10 * q + 4}) = 10 * q + 6 := by
  refine sInf_eq_of_min ?_ ?_
  · refine ⟨stage1_mem_offset hform (by omega) (by omega) ?_, by simp⟩
    omega
  · intro x hx
    have hxS : x ∈ stageSet sums q 1 := hx.1
    have hge4 := stage1_lower_four hxS
    have hne4 : x ≠ 10 * q + 4 := by
      intro h
      exact hx.2 (by simp [h])
    have hne5 : x ≠ 10 * q + 5 := by
      have hskip := stageSet_ne_skip hform (q := q) (r := 1) (x := x) (by omega) hxS
      omega
    omega

lemma stage1_sInf2_of_c5 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m)
    (hcq : c q = 5) :
    sInf (stageSet sums q 1 \ {10 * q + 4, 10 * q + 6}) = 10 * q + 7 := by
  refine sInf_eq_of_min ?_ ?_
  · refine ⟨stage1_mem_offset hform (by omega) (by omega) ?_, by simp⟩
    omega
  · intro x hx
    have hxS : x ∈ stageSet sums q 1 := hx.1
    have hge4 := stage1_lower_four hxS
    have hne4 : x ≠ 10 * q + 4 := by
      intro h
      exact hx.2 (by simp [h])
    have hne5 : x ≠ 10 * q + 5 := by
      have hskip := stageSet_ne_skip hform (q := q) (r := 1) (x := x) (by omega) hxS
      omega
    have hne6 : x ≠ 10 * q + 6 := by
      intro h
      exact hx.2 (by simp [h])
    omega

lemma stage1_sInf1_of_c6 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m)
    (hcq : c q = 6) :
    sInf (stageSet sums q 1 \ {10 * q + 4}) = 10 * q + 5 := by
  refine sInf_eq_of_min ?_ ?_
  · refine ⟨stage1_mem_offset hform (by omega) (by omega) ?_, by simp⟩
    omega
  · intro x hx
    have hxS : x ∈ stageSet sums q 1 := hx.1
    have hge4 := stage1_lower_four hxS
    have hne4 : x ≠ 10 * q + 4 := by
      intro h
      exact hx.2 (by simp [h])
    omega

lemma stage1_sInf2_of_c6 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m)
    (hcq : c q = 6) :
    sInf (stageSet sums q 1 \ {10 * q + 4, 10 * q + 5}) = 10 * q + 7 := by
  refine sInf_eq_of_min ?_ ?_
  · refine ⟨stage1_mem_offset hform (by omega) (by omega) ?_, by simp⟩
    omega
  · intro x hx
    have hxS : x ∈ stageSet sums q 1 := hx.1
    have hge4 := stage1_lower_four hxS
    have hne4 : x ≠ 10 * q + 4 := by
      intro h
      exact hx.2 (by simp [h])
    have hne5 : x ≠ 10 * q + 5 := by
      intro h
      exact hx.2 (by simp [h])
    have hne6 : x ≠ 10 * q + 6 := by
      have hskip := stageSet_ne_skip hform (q := q) (r := 1) (x := x) (by omega) hxS
      omega
    omega

lemma stage1_sInf1_of_c7 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m)
    (hcq : c q = 7) :
    sInf (stageSet sums q 1 \ {10 * q + 4}) = 10 * q + 5 := by
  refine sInf_eq_of_min ?_ ?_
  · refine ⟨stage1_mem_offset hform (by omega) (by omega) ?_, by simp⟩
    omega
  · intro x hx
    have hxS : x ∈ stageSet sums q 1 := hx.1
    have hge4 := stage1_lower_four hxS
    have hne4 : x ≠ 10 * q + 4 := by
      intro h
      exact hx.2 (by simp [h])
    omega

lemma stage1_sInf2_of_c7 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m)
    (hcq : c q = 7) :
    sInf (stageSet sums q 1 \ {10 * q + 4, 10 * q + 5}) = 10 * q + 6 := by
  refine sInf_eq_of_min ?_ ?_
  · refine ⟨stage1_mem_offset hform (by omega) (by omega) ?_, by simp⟩
    omega
  · intro x hx
    have hxS : x ∈ stageSet sums q 1 := hx.1
    have hge4 := stage1_lower_four hxS
    have hne4 : x ≠ 10 * q + 4 := by
      intro h
      exact hx.2 (by simp [h])
    have hne5 : x ≠ 10 * q + 5 := by
      intro h
      exact hx.2 (by simp [h])
    omega

lemma stage1_encard_of_c5 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m)
    (hcq : c q = 5) : 3 ≤ (stageSet sums q 1).encard := by
  exact encard_ge_three_of_mem
    (stage1_mem_offset hform (o := 4) (by omega) (by omega) (by omega))
    (stage1_mem_offset hform (o := 6) (by omega) (by omega) (by omega))
    (stage1_mem_offset hform (o := 7) (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)

lemma stage1_encard_of_c6 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m)
    (hcq : c q = 6) : 3 ≤ (stageSet sums q 1).encard := by
  exact encard_ge_three_of_mem
    (stage1_mem_offset hform (o := 4) (by omega) (by omega) (by omega))
    (stage1_mem_offset hform (o := 5) (by omega) (by omega) (by omega))
    (stage1_mem_offset hform (o := 7) (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)

lemma stage1_encard_of_c7 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m)
    (hcq : c q = 7) : 3 ≤ (stageSet sums q 1).encard := by
  exact encard_ge_three_of_mem
    (stage1_mem_offset hform (o := 4) (by omega) (by omega) (by omega))
    (stage1_mem_offset hform (o := 5) (by omega) (by omega) (by omega))
    (stage1_mem_offset hform (o := 6) (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)

lemma stage2_mem_offset {sums : ℕ → ℕ} {q o : ℕ}
    (hform : ∀ m, m < 3 * q + 2 → sums m = 10 * m + c m)
    (ho8 : 8 ≤ o) (ho10 : o ≤ 10) :
    10 * q + o ∈ stageSet sums q 2 := by
  refine mem_stageSet_of_offset (r := 2) hform (by omega) ho10 ?_
    (not_blockTaken_two_of_offset ho8)
  have hle := c_le_seven q
  omega

lemma stage2_lower_eight {sums : ℕ → ℕ} {q x : ℕ}
    (hform : ∀ m, m < 3 * q + 2 → sums m = 10 * m + c m)
    (hx : x ∈ stageSet sums q 2) : 10 * q + 8 ≤ x := by
  have hxge : 10 * q + 1 ≤ x := hx.1
  by_contra hlt
  have hskip := stageSet_ne_skip hform (q := q) (r := 2) (x := x) (by omega) hx
  exact stageSet_not_taken hx (blockTaken_two_of_lt_ne hxge (by omega) hskip)

lemma stage2_sInf0 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 2 → sums m = 10 * m + c m) :
    sInf (stageSet sums q 2) = 10 * q + 8 := by
  refine sInf_eq_of_min (stage2_mem_offset hform (o := 8) (by omega) (by omega)) ?_
  intro x hx
  exact stage2_lower_eight hform hx

lemma stage2_sInf1 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 2 → sums m = 10 * m + c m) :
    sInf (stageSet sums q 2 \ {10 * q + 8}) = 10 * q + 9 := by
  refine sInf_eq_of_min ?_ ?_
  · exact ⟨stage2_mem_offset hform (o := 9) (by omega) (by omega), by simp⟩
  · intro x hx
    have hxS : x ∈ stageSet sums q 2 := hx.1
    have hge8 := stage2_lower_eight hform hxS
    have hne8 : x ≠ 10 * q + 8 := by
      intro h
      exact hx.2 (by simp [h])
    omega

lemma stage2_sInf2 {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 2 → sums m = 10 * m + c m) :
    sInf (stageSet sums q 2 \ {10 * q + 8, 10 * q + 9}) = 10 * q + 10 := by
  refine sInf_eq_of_min ?_ ?_
  · exact ⟨stage2_mem_offset hform (o := 10) (by omega) (by omega), by simp⟩
  · intro x hx
    have hxS : x ∈ stageSet sums q 2 := hx.1
    have hge8 := stage2_lower_eight hform hxS
    have hne8 : x ≠ 10 * q + 8 := by
      intro h
      exact hx.2 (by simp [h])
    have hne9 : x ≠ 10 * q + 9 := by
      intro h
      exact hx.2 (by simp [h])
    omega

lemma stage2_encard {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 2 → sums m = 10 * m + c m) :
    3 ≤ (stageSet sums q 2).encard := by
  exact encard_ge_three_of_mem
    (stage2_mem_offset hform (o := 8) (by omega) (by omega))
    (stage2_mem_offset hform (o := 9) (by omega) (by omega))
    (stage2_mem_offset hform (o := 10) (by omega) (by omega))
    (by omega) (by omega) (by omega)

lemma stage0_remove_eq_stage1 {sums : ℕ → ℕ} {q : ℕ} :
    stageSet sums q 0 \ {10 * q + 1, 10 * q + 2, 10 * q + 3, sums (3 * q)} =
      stageSet sums q 1 := by
  ext x
  constructor
  · rintro ⟨hxS, hxnot⟩
    refine ⟨hxS.1, ?_⟩
    intro hbad
    rcases hbad with hsum | htaken
    · rcases hsum with ⟨m, hm, hmx⟩
      have hmq : q ≤ m := hm.1
      have hmlt : m < 3 * q + 1 := hm.2
      by_cases hmold : m < 3 * q
      · exact hxS.2 (Or.inl ⟨m, ⟨hm.1, hmold⟩, hmx⟩)
      · have hm_eq : m = 3 * q := by omega
        subst m
        exact hxnot (by simp [hmx])
    · rcases mem_blockTaken_one.1 htaken with ⟨o, hxo, ho1, ho3⟩
      interval_cases o <;> exact hxnot (by simp [hxo])
  · intro hx
    refine ⟨?_, ?_⟩
    · refine ⟨hx.1, ?_⟩
      intro hbad
      rcases hbad with hsum | htaken
      · rcases hsum with ⟨m, hm, hmx⟩
        have hmq : q ≤ m := hm.1
        have hmlt : m < 3 * q := hm.2
        exact hx.2 (Or.inl ⟨m, ⟨hmq, by omega⟩, hmx⟩)
      · rcases htaken with ⟨o, hxo, ho1, hfalse⟩
        exact False.elim hfalse
    · intro hrem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem
      rcases hrem with h | h | h | h
      · exact hx.2 (Or.inr (mem_blockTaken_one.2 ⟨1, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inr (mem_blockTaken_one.2 ⟨2, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inr (mem_blockTaken_one.2 ⟨3, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inl (by rw [h]; exact ⟨3 * q, ⟨by omega, by omega⟩, rfl⟩))

lemma stage1_remove_eq_stage2_of_c5 {sums : ℕ → ℕ} {q : ℕ} (hcq : c q = 5) :
    stageSet sums q 1 \ {10 * q + 4, 10 * q + 6, 10 * q + 7, sums (3 * q + 1)} =
      stageSet sums q 2 := by
  ext x
  constructor
  · rintro ⟨hxS, hxnot⟩
    refine ⟨hxS.1, ?_⟩
    intro hbad
    rcases hbad with hsum | htaken
    · rcases hsum with ⟨m, hm, hmx⟩
      have hmq : q ≤ m := hm.1
      have hmlt : m < 3 * q + 2 := hm.2
      by_cases hmold : m < 3 * q + 1
      · exact hxS.2 (Or.inl ⟨m, ⟨hmq, hmold⟩, hmx⟩)
      · have hm_eq : m = 3 * q + 1 := by omega
        subst m
        exact hxnot (by simp [hmx])
    · rcases htaken with ⟨o, hxo, ho1, ho7, hne⟩
      by_cases ho3 : o ≤ 3
      · exact hxS.2 (Or.inr ⟨o, hxo, ho1, ho3⟩)
      · have ho_gt : 3 < o := by omega
        interval_cases o
        · exact hxnot (by simp [hxo])
        · omega
        · exact hxnot (by simp [hxo])
        · exact hxnot (by simp [hxo])
  · intro hx
    refine ⟨?_, ?_⟩
    · refine ⟨hx.1, ?_⟩
      intro hbad
      rcases hbad with hsum | htaken
      · rcases hsum with ⟨m, hm, hmx⟩
        have hmq : q ≤ m := hm.1
        have hmlt : m < 3 * q + 1 := hm.2
        exact hx.2 (Or.inl ⟨m, ⟨hmq, by omega⟩, hmx⟩)
      · rcases mem_blockTaken_one.1 htaken with ⟨o, hxo, ho1, ho3⟩
        exact hx.2 (Or.inr ⟨o, hxo, ho1, by omega, by omega⟩)
    · intro hrem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem
      rcases hrem with h | h | h | h
      · exact hx.2 (Or.inr (by rw [h]; exact ⟨4, by omega, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inr (by rw [h]; exact ⟨6, by omega, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inr (by rw [h]; exact ⟨7, by omega, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inl (by rw [h]; exact ⟨3 * q + 1, ⟨by omega, by omega⟩, rfl⟩))

lemma stage1_remove_eq_stage2_of_c6 {sums : ℕ → ℕ} {q : ℕ} (hcq : c q = 6) :
    stageSet sums q 1 \ {10 * q + 4, 10 * q + 5, 10 * q + 7, sums (3 * q + 1)} =
      stageSet sums q 2 := by
  ext x
  constructor
  · rintro ⟨hxS, hxnot⟩
    refine ⟨hxS.1, ?_⟩
    intro hbad
    rcases hbad with hsum | htaken
    · rcases hsum with ⟨m, hm, hmx⟩
      have hmq : q ≤ m := hm.1
      have hmlt : m < 3 * q + 2 := hm.2
      by_cases hmold : m < 3 * q + 1
      · exact hxS.2 (Or.inl ⟨m, ⟨hmq, hmold⟩, hmx⟩)
      · have hm_eq : m = 3 * q + 1 := by omega
        subst m
        exact hxnot (by simp [hmx])
    · rcases htaken with ⟨o, hxo, ho1, ho7, hne⟩
      by_cases ho3 : o ≤ 3
      · exact hxS.2 (Or.inr ⟨o, hxo, ho1, ho3⟩)
      · have ho_gt : 3 < o := by omega
        interval_cases o
        · exact hxnot (by simp [hxo])
        · exact hxnot (by simp [hxo])
        · omega
        · exact hxnot (by simp [hxo])
  · intro hx
    refine ⟨?_, ?_⟩
    · refine ⟨hx.1, ?_⟩
      intro hbad
      rcases hbad with hsum | htaken
      · rcases hsum with ⟨m, hm, hmx⟩
        have hmq : q ≤ m := hm.1
        have hmlt : m < 3 * q + 1 := hm.2
        exact hx.2 (Or.inl ⟨m, ⟨hmq, by omega⟩, hmx⟩)
      · rcases mem_blockTaken_one.1 htaken with ⟨o, hxo, ho1, ho3⟩
        exact hx.2 (Or.inr ⟨o, hxo, ho1, by omega, by omega⟩)
    · intro hrem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem
      rcases hrem with h | h | h | h
      · exact hx.2 (Or.inr (by rw [h]; exact ⟨4, by omega, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inr (by rw [h]; exact ⟨5, by omega, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inr (by rw [h]; exact ⟨7, by omega, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inl (by rw [h]; exact ⟨3 * q + 1, ⟨by omega, by omega⟩, rfl⟩))

lemma stage1_remove_eq_stage2_of_c7 {sums : ℕ → ℕ} {q : ℕ} (hcq : c q = 7) :
    stageSet sums q 1 \ {10 * q + 4, 10 * q + 5, 10 * q + 6, sums (3 * q + 1)} =
      stageSet sums q 2 := by
  ext x
  constructor
  · rintro ⟨hxS, hxnot⟩
    refine ⟨hxS.1, ?_⟩
    intro hbad
    rcases hbad with hsum | htaken
    · rcases hsum with ⟨m, hm, hmx⟩
      have hmq : q ≤ m := hm.1
      have hmlt : m < 3 * q + 2 := hm.2
      by_cases hmold : m < 3 * q + 1
      · exact hxS.2 (Or.inl ⟨m, ⟨hmq, hmold⟩, hmx⟩)
      · have hm_eq : m = 3 * q + 1 := by omega
        subst m
        exact hxnot (by simp [hmx])
    · rcases htaken with ⟨o, hxo, ho1, ho7, hne⟩
      by_cases ho3 : o ≤ 3
      · exact hxS.2 (Or.inr ⟨o, hxo, ho1, ho3⟩)
      · have ho_gt : 3 < o := by omega
        interval_cases o
        · exact hxnot (by simp [hxo])
        · exact hxnot (by simp [hxo])
        · exact hxnot (by simp [hxo])
        · omega
  · intro hx
    refine ⟨?_, ?_⟩
    · refine ⟨hx.1, ?_⟩
      intro hbad
      rcases hbad with hsum | htaken
      · rcases hsum with ⟨m, hm, hmx⟩
        have hmq : q ≤ m := hm.1
        have hmlt : m < 3 * q + 1 := hm.2
        exact hx.2 (Or.inl ⟨m, ⟨hmq, by omega⟩, hmx⟩)
      · rcases mem_blockTaken_one.1 htaken with ⟨o, hxo, ho1, ho3⟩
        exact hx.2 (Or.inr ⟨o, hxo, ho1, by omega, by omega⟩)
    · intro hrem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem
      rcases hrem with h | h | h | h
      · exact hx.2 (Or.inr (by rw [h]; exact ⟨4, by omega, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inr (by rw [h]; exact ⟨5, by omega, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inr (by rw [h]; exact ⟨6, by omega, by omega, by omega, by omega⟩))
      · exact hx.2 (Or.inl (by rw [h]; exact ⟨3 * q + 1, ⟨by omega, by omega⟩, rfl⟩))

lemma stage2_remove_eq_next {sums : ℕ → ℕ} {q : ℕ}
    (hform : ∀ m, m < 3 * q + 2 → sums m = 10 * m + c m) :
    stageSet sums q 2 \ {10 * q + 8, 10 * q + 9, 10 * q + 10, sums (3 * q + 2)} =
      stageSet sums (q + 1) 0 := by
  ext x
  constructor
  · rintro ⟨hxS, hxnot⟩
    have hxge : 10 * q + 1 ≤ x := hxS.1
    have hge_next : 10 * (q + 1) + 1 ≤ x := by
      by_contra hlt
      have hskip := stageSet_ne_skip hform (q := q) (r := 2) (x := x) (by omega) hxS
      by_cases hlt8 : x < 10 * q + 8
      · exact stageSet_not_taken hxS (blockTaken_two_of_lt_ne hxge hlt8 hskip)
      · by_cases h8 : x = 10 * q + 8
        · exact hxnot (by simp [h8])
        · by_cases h9 : x = 10 * q + 9
          · exact hxnot (by simp [h9])
          · have h10 : x = 10 * q + 10 := by omega
            exact hxnot (by simp [h10])
    refine ⟨hge_next, ?_⟩
    intro hbad
    rcases hbad with hsum | htaken
    · rcases hsum with ⟨m, hm, hmx⟩
      have hmq1 : q + 1 ≤ m := hm.1
      have hmlt : m < 3 * (q + 1) + 0 := hm.2
      by_cases hmold : m < 3 * q + 2
      · exact hxS.2 (Or.inl ⟨m, ⟨by omega, hmold⟩, hmx⟩)
      · have hm_eq : m = 3 * q + 2 := by omega
        subst m
        exact hxnot (by simp [hmx])
    · rcases htaken with ⟨o, hxo, ho1, hfalse⟩
      exact False.elim hfalse
  · intro hx
    have hxge_next : 10 * (q + 1) + 1 ≤ x := hx.1
    refine ⟨?_, ?_⟩
    · refine ⟨(by simpa [Set.mem_Ici] using (show 10 * q + 1 ≤ x by omega)), ?_⟩
      intro hbad
      rcases hbad with hsum | htaken
      · rcases hsum with ⟨m, hm, hmx⟩
        have hmq : q ≤ m := hm.1
        have hmlt : m < 3 * q + 2 := hm.2
        by_cases hmqeq : m = q
        · subst m
          have hsq := hform q (by omega)
          have hle := c_le_seven q
          rw [hsq] at hmx
          omega
        · exact hx.2 (Or.inl ⟨m, ⟨by omega, by omega⟩, hmx⟩)
      · rcases htaken with ⟨o, hxo, ho1, ho7, hne⟩
        omega
    · intro hrem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem
      rcases hrem with h | h | h | h
      · rw [h] at hxge_next
        omega
      · rw [h] at hxge_next
        omega
      · rw [h] at hxge_next
        omega
      · exact hx.2 (Or.inl (by rw [h]; exact ⟨3 * q + 2, ⟨by omega, by omega⟩, rfl⟩))

lemma process_invariant
    (sets : ℕ → Set ℕ)
    (Smin3 : Set ℕ → (Fin 3 → ℕ))
    (sums : ℕ → ℕ)
    (hsets0 : sets 0 = Set.Ici 1)
    (hmin3 : ∀ S : Set ℕ, S.encard ≥ 3 → ((Smin3 S) 0 = sInf S ∧ (Smin3 S) 1 = sInf (S \ {(Smin3 S) 0}) ∧ (Smin3 S) 2 = sInf (S \ {(Smin3 S) 0, (Smin3 S) 1})))
    (hsums : ∀ n : ℕ, sums n = (Smin3 (sets n)) 0 + (Smin3 (sets n)) 1 + (Smin3 (sets n)) 2)
    (hsetsn : ∀ n : ℕ, sets (n + 1) = sets n \ {(Smin3 (sets n)) 0, (Smin3 (sets n)) 1, (Smin3 (sets n)) 2, sums n}) :
    ∀ q : ℕ,
      sets (3 * q) = stageSet sums q 0 ∧
      ∀ m, m < 3 * q → sums m = 10 * m + c m := by
  intro q
  induction q with
  | zero =>
      constructor
      · rw [hsets0]
        ext x
        simp [stageSet, sumRange, blockTaken, c_zero]
      · intro m hm
        omega
  | succ q ih =>
      rcases ih with ⟨hS0, hform0⟩
      have hcard0 : (sets (3 * q)).encard ≥ 3 := by
        rw [hS0]
        exact stage0_encard hform0
      have hmins0 := hmin3 (sets (3 * q)) hcard0
      have ht00 : (Smin3 (sets (3 * q))) 0 = 10 * q + 1 := by
        rw [hmins0.1, hS0, stage0_sInf0 hform0]
      have ht01 : (Smin3 (sets (3 * q))) 1 = 10 * q + 2 := by
        rw [hmins0.2.1, ht00, hS0, stage0_sInf1 hform0]
      have ht02 : (Smin3 (sets (3 * q))) 2 = 10 * q + 3 := by
        rw [hmins0.2.2, ht00, ht01, hS0, stage0_sInf2 hform0]
      have hsum0 : sums (3 * q) = 10 * (3 * q) + c (3 * q) := by
        rw [hsums (3 * q), ht00, ht01, ht02, c_three_mul]
        omega
      have hS1 : sets (3 * q + 1) = stageSet sums q 1 := by
        rw [hsetsn (3 * q), ht00, ht01, ht02, hS0, stage0_remove_eq_stage1]
      have hform1 : ∀ m, m < 3 * q + 1 → sums m = 10 * m + c m := by
        intro m hm
        by_cases h_old : m < 3 * q
        · exact hform0 m h_old
        · have hm_eq : m = 3 * q := by omega
          subst m
          exact hsum0
      rcases c_mem q with hcq | hcq | hcq
      · have hcard1 : (sets (3 * q + 1)).encard ≥ 3 := by
          rw [hS1]
          exact stage1_encard_of_c5 hform1 hcq
        have hmins1 := hmin3 (sets (3 * q + 1)) hcard1
        have ht10 : (Smin3 (sets (3 * q + 1))) 0 = 10 * q + 4 := by
          rw [hmins1.1, hS1, stage1_sInf0 hform1]
        have ht11 : (Smin3 (sets (3 * q + 1))) 1 = 10 * q + 6 := by
          rw [hmins1.2.1, ht10, hS1, stage1_sInf1_of_c5 hform1 hcq]
        have ht12 : (Smin3 (sets (3 * q + 1))) 2 = 10 * q + 7 := by
          rw [hmins1.2.2, ht10, ht11, hS1, stage1_sInf2_of_c5 hform1 hcq]
        have hsum1 : sums (3 * q + 1) = 10 * (3 * q + 1) + c (3 * q + 1) := by
          have hcnext : c (3 * q + 1) = 7 := by
            rw [c_three_mul_add_one, hcq] <;> rfl
          rw [hsums (3 * q + 1), ht10, ht11, ht12, hcnext]
          omega
        have hS2 : sets (3 * q + 2) = stageSet sums q 2 := by
          rw [show 3 * q + 2 = (3 * q + 1) + 1 by omega, hsetsn (3 * q + 1),
            ht10, ht11, ht12, hS1, stage1_remove_eq_stage2_of_c5 hcq]
        have hform2 : ∀ m, m < 3 * q + 2 → sums m = 10 * m + c m := by
          intro m hm
          by_cases h_old : m < 3 * q + 1
          · exact hform1 m h_old
          · have hm_eq : m = 3 * q + 1 := by omega
            subst m
            exact hsum1
        have hcard2 : (sets (3 * q + 2)).encard ≥ 3 := by
          rw [hS2]
          exact stage2_encard hform2
        have hmins2 := hmin3 (sets (3 * q + 2)) hcard2
        have ht20 : (Smin3 (sets (3 * q + 2))) 0 = 10 * q + 8 := by
          rw [hmins2.1, hS2, stage2_sInf0 hform2]
        have ht21 : (Smin3 (sets (3 * q + 2))) 1 = 10 * q + 9 := by
          rw [hmins2.2.1, ht20, hS2, stage2_sInf1 hform2]
        have ht22 : (Smin3 (sets (3 * q + 2))) 2 = 10 * q + 10 := by
          rw [hmins2.2.2, ht20, ht21, hS2, stage2_sInf2 hform2]
        have hsum2 : sums (3 * q + 2) = 10 * (3 * q + 2) + c (3 * q + 2) := by
          rw [hsums (3 * q + 2), ht20, ht21, ht22, c_three_mul_add_two]
          omega
        constructor
        · rw [show 3 * (q + 1) = (3 * q + 2) + 1 by omega, hsetsn (3 * q + 2),
            ht20, ht21, ht22, hS2, stage2_remove_eq_next hform2]
        · intro m hm
          by_cases h_old : m < 3 * q + 2
          · exact hform2 m h_old
          · have hm_eq : m = 3 * q + 2 := by omega
            subst m
            exact hsum2
      · have hcard1 : (sets (3 * q + 1)).encard ≥ 3 := by
          rw [hS1]
          exact stage1_encard_of_c6 hform1 hcq
        have hmins1 := hmin3 (sets (3 * q + 1)) hcard1
        have ht10 : (Smin3 (sets (3 * q + 1))) 0 = 10 * q + 4 := by
          rw [hmins1.1, hS1, stage1_sInf0 hform1]
        have ht11 : (Smin3 (sets (3 * q + 1))) 1 = 10 * q + 5 := by
          rw [hmins1.2.1, ht10, hS1, stage1_sInf1_of_c6 hform1 hcq]
        have ht12 : (Smin3 (sets (3 * q + 1))) 2 = 10 * q + 7 := by
          rw [hmins1.2.2, ht10, ht11, hS1, stage1_sInf2_of_c6 hform1 hcq]
        have hsum1 : sums (3 * q + 1) = 10 * (3 * q + 1) + c (3 * q + 1) := by
          have hcnext : c (3 * q + 1) = 6 := by
            rw [c_three_mul_add_one, hcq] <;> rfl
          rw [hsums (3 * q + 1), ht10, ht11, ht12, hcnext]
          omega
        have hS2 : sets (3 * q + 2) = stageSet sums q 2 := by
          rw [show 3 * q + 2 = (3 * q + 1) + 1 by omega, hsetsn (3 * q + 1),
            ht10, ht11, ht12, hS1, stage1_remove_eq_stage2_of_c6 hcq]
        have hform2 : ∀ m, m < 3 * q + 2 → sums m = 10 * m + c m := by
          intro m hm
          by_cases h_old : m < 3 * q + 1
          · exact hform1 m h_old
          · have hm_eq : m = 3 * q + 1 := by omega
            subst m
            exact hsum1
        have hcard2 : (sets (3 * q + 2)).encard ≥ 3 := by
          rw [hS2]
          exact stage2_encard hform2
        have hmins2 := hmin3 (sets (3 * q + 2)) hcard2
        have ht20 : (Smin3 (sets (3 * q + 2))) 0 = 10 * q + 8 := by
          rw [hmins2.1, hS2, stage2_sInf0 hform2]
        have ht21 : (Smin3 (sets (3 * q + 2))) 1 = 10 * q + 9 := by
          rw [hmins2.2.1, ht20, hS2, stage2_sInf1 hform2]
        have ht22 : (Smin3 (sets (3 * q + 2))) 2 = 10 * q + 10 := by
          rw [hmins2.2.2, ht20, ht21, hS2, stage2_sInf2 hform2]
        have hsum2 : sums (3 * q + 2) = 10 * (3 * q + 2) + c (3 * q + 2) := by
          rw [hsums (3 * q + 2), ht20, ht21, ht22, c_three_mul_add_two]
          omega
        constructor
        · rw [show 3 * (q + 1) = (3 * q + 2) + 1 by omega, hsetsn (3 * q + 2),
            ht20, ht21, ht22, hS2, stage2_remove_eq_next hform2]
        · intro m hm
          by_cases h_old : m < 3 * q + 2
          · exact hform2 m h_old
          · have hm_eq : m = 3 * q + 2 := by omega
            subst m
            exact hsum2
      · have hcard1 : (sets (3 * q + 1)).encard ≥ 3 := by
          rw [hS1]
          exact stage1_encard_of_c7 hform1 hcq
        have hmins1 := hmin3 (sets (3 * q + 1)) hcard1
        have ht10 : (Smin3 (sets (3 * q + 1))) 0 = 10 * q + 4 := by
          rw [hmins1.1, hS1, stage1_sInf0 hform1]
        have ht11 : (Smin3 (sets (3 * q + 1))) 1 = 10 * q + 5 := by
          rw [hmins1.2.1, ht10, hS1, stage1_sInf1_of_c7 hform1 hcq]
        have ht12 : (Smin3 (sets (3 * q + 1))) 2 = 10 * q + 6 := by
          rw [hmins1.2.2, ht10, ht11, hS1, stage1_sInf2_of_c7 hform1 hcq]
        have hsum1 : sums (3 * q + 1) = 10 * (3 * q + 1) + c (3 * q + 1) := by
          have hcnext : c (3 * q + 1) = 5 := by
            rw [c_three_mul_add_one, hcq] <;> rfl
          rw [hsums (3 * q + 1), ht10, ht11, ht12, hcnext]
          omega
        have hS2 : sets (3 * q + 2) = stageSet sums q 2 := by
          rw [show 3 * q + 2 = (3 * q + 1) + 1 by omega, hsetsn (3 * q + 1),
            ht10, ht11, ht12, hS1, stage1_remove_eq_stage2_of_c7 hcq]
        have hform2 : ∀ m, m < 3 * q + 2 → sums m = 10 * m + c m := by
          intro m hm
          by_cases h_old : m < 3 * q + 1
          · exact hform1 m h_old
          · have hm_eq : m = 3 * q + 1 := by omega
            subst m
            exact hsum1
        have hcard2 : (sets (3 * q + 2)).encard ≥ 3 := by
          rw [hS2]
          exact stage2_encard hform2
        have hmins2 := hmin3 (sets (3 * q + 2)) hcard2
        have ht20 : (Smin3 (sets (3 * q + 2))) 0 = 10 * q + 8 := by
          rw [hmins2.1, hS2, stage2_sInf0 hform2]
        have ht21 : (Smin3 (sets (3 * q + 2))) 1 = 10 * q + 9 := by
          rw [hmins2.2.1, ht20, hS2, stage2_sInf1 hform2]
        have ht22 : (Smin3 (sets (3 * q + 2))) 2 = 10 * q + 10 := by
          rw [hmins2.2.2, ht20, ht21, hS2, stage2_sInf2 hform2]
        have hsum2 : sums (3 * q + 2) = 10 * (3 * q + 2) + c (3 * q + 2) := by
          rw [hsums (3 * q + 2), ht20, ht21, ht22, c_three_mul_add_two]
          omega
        constructor
        · rw [show 3 * (q + 1) = (3 * q + 2) + 1 by omega, hsetsn (3 * q + 2),
            ht20, ht21, ht22, hS2, stage2_remove_eq_next hform2]
        · intro m hm
          by_cases h_old : m < 3 * q + 2
          · exact hform2 m h_old
          · have hm_eq : m = 3 * q + 2 := by omega
            subst m
            exact hsum2

lemma c_1201 : c 1201 = 5 := by
  have h44 : c 44 = 7 := by
    simpa using c_three_mul_add_two 14
  have h133 : c 133 = 5 := by
    simpa [h44] using c_three_mul_add_one 44
  have h400 : c 400 = 7 := by
    simpa [h133] using c_three_mul_add_one 133
  simpa [h400] using c_three_mul_add_one 400

end Putnam2015B2

-- True
/--
Given a list of the positive integers $1,2,3,4,\dots$, take the first three numbers $1,2,3$ and their sum $6$ and cross all four numbers off the list. Repeat with the three smallest remaining numbers $4,5,7$ and their sum $16$. Continue in this way, crossing off the three smallest remaining numbers and their sum, and consider the sequence of sums produced: $6,16,27,36,\dots$. Prove or disprove that there is some number in the sequence whose base $10$ representation ends with $2015$.
-/
theorem putnam_2015_b2
(sets : ℕ → Set ℕ)
(Smin3 : Set ℕ → (Fin 3 → ℕ))
(sums : ℕ → ℕ)
(hsets0 : sets 0 = Set.Ici 1)
(hmin3 : ∀ S : Set ℕ, S.encard ≥ 3 → ((Smin3 S) 0 = sInf S ∧ (Smin3 S) 1 = sInf (S \ {(Smin3 S) 0}) ∧ (Smin3 S) 2 = sInf (S \ {(Smin3 S) 0, (Smin3 S) 1})))
(hsums : ∀ n : ℕ, sums n = (Smin3 (sets n)) 0 + (Smin3 (sets n)) 1 + (Smin3 (sets n)) 2)
(hsetsn : ∀ n : ℕ, sets (n + 1) = sets n \ {(Smin3 (sets n)) 0, (Smin3 (sets n)) 1, (Smin3 (sets n)) 2, sums n})
: (∃ n : ℕ, List.IsPrefix [5, 1, 0, 2] (Nat.digits 10 (sums n))) ↔ ((True) : Prop ) := by
  constructor
  · intro _
    trivial
  · intro _
    have hInv := Putnam2015B2.process_invariant sets Smin3 sums hsets0 hmin3 hsums hsetsn 401
    have hsum1201 : sums 1201 = 12015 := by
      have hform := hInv.2
      have h := hform 1201 (by norm_num)
      rw [h, Putnam2015B2.c_1201]
    refine ⟨1201, ?_⟩
    rw [hsum1201]
    have hdigits : Nat.digits 10 12015 = [5, 1, 0, 2, 1] := by
      norm_num [Nat.digits_of_two_le_of_pos, Nat.digits_zero]
    rw [hdigits]
    decide
