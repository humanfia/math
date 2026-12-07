import Mathlib

set_option autoImplicit false

open Finset

namespace Submission.Alg

/-! ## Rank distributions

A *distribution of length* `j` is a function `e : ℕ → ℕ`; only the values at `0, …, j-1`
matter.  It records how many partial permutations have their last element equal to a given
value.  -/

/-- Appending an element larger than the current last one. -/
def Atr (e : ℕ → ℕ) : ℕ → ℕ := fun k => ∑ i ∈ range k, e i

/-- Appending an element smaller than the current last one (from length `j`). -/
def Dtr (j : ℕ) (e : ℕ → ℕ) : ℕ → ℕ := fun k => ∑ i ∈ range (j - k), e (k + i)

/-- Transpose of `Atr` (length `j+1` to length `j`). -/
def AtrT (j : ℕ) (y : ℕ → ℕ) : ℕ → ℕ := fun k => ∑ i ∈ range (j - k), y (k + 1 + i)

/-- Transpose of `Dtr` (length `j+1` to length `j`). -/
def DtrT (y : ℕ → ℕ) : ℕ → ℕ := fun k => ∑ i ∈ range (k + 1), y i

/-- Reversal of a vector of length `j`. -/
def rev (j : ℕ) (y : ℕ → ℕ) : ℕ → ℕ := fun k => y (j - 1 - k)

/-- Dot product of the first `j` coordinates. -/
def dot (j : ℕ) (a b : ℕ → ℕ) : ℕ := ∑ i ∈ range j, a i * b i

/-- Total mass of a distribution of length `j`. -/
def tot (j : ℕ) (e : ℕ → ℕ) : ℕ := ∑ i ∈ range j, e i

/-! ## Elementary sum lemmas -/

lemma sum_range_ite_lt (N k : ℕ) (hk : k ≤ N) (f : ℕ → ℕ) :
    (∑ i ∈ range N, (if i < k then f i else 0)) = ∑ i ∈ range k, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨lt_of_lt_of_le h hk, h⟩

lemma sum_range_ite_gt (N i : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ range N, (if i < k then f k else 0)) = ∑ k ∈ Ico (i + 1) N, f k := by
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨hN, hik⟩; exact ⟨hik, hN⟩
  · rintro ⟨hik, hN⟩; exact ⟨hN, hik⟩

lemma sum_range_ite_le (N i : ℕ) (hi : i < N) (f : ℕ → ℕ) :
    (∑ k ∈ range N, (if k ≤ i then f k else 0)) = ∑ k ∈ range (i + 1), f k := by
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, h⟩; omega
  · intro h; exact ⟨by omega, by omega⟩

lemma sum_range_ite_Ico (N k j : ℕ) (h : j ≤ N) (f : ℕ → ℕ) :
    (∑ i ∈ range N, (if k ≤ i ∧ i < j then f i else 0)) = ∑ i ∈ Ico k j, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨_, hki, hij⟩; exact ⟨hki, hij⟩
  · rintro ⟨hki, hij⟩; exact ⟨by omega, hki, hij⟩

lemma sum_range_eq_of_eq {N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N, f i = g i) :
    (∑ i ∈ range N, f i) = ∑ i ∈ range N, g i :=
  sum_congr rfl fun i hi => h i (mem_range.mp hi)

lemma mul_sum_ite (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (a : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ s, (if p k then a * f k else 0)) = a * ∑ k ∈ s, (if p k then f k else 0) := by
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : p k <;> simp [h]

/-! ## The transpose identities -/

lemma dot_Atr (j : ℕ) (e y : ℕ → ℕ) :
    dot (j + 1) (Atr e) y = dot j e (AtrT j y) := by
  have hinner : ∀ i ≤ j, (∑ k ∈ range (j + 1), (if i < k then e i * y k else 0))
      = e i * ∑ t ∈ range (j - i), y (i + 1 + t) := by
    intro i hi
    rw [sum_range_ite_gt (j + 1) i (fun k => e i * y k), mul_sum,
      sum_Ico_eq_sum_range (fun k => e i * y k) (i + 1) (j + 1)]
    rw [show j + 1 - (i + 1) = j - i by omega]
  calc dot (j + 1) (Atr e) y
      = ∑ k ∈ range (j + 1), ∑ i ∈ range (j + 1), (if i < k then e i * y k else 0) := by
        simp only [dot, Atr]
        refine sum_congr rfl fun k hk => ?_
        simp only [mem_range] at hk
        rw [sum_mul, ← sum_range_ite_lt (j + 1) k (by omega) (fun i => e i * y k)]
    _ = ∑ i ∈ range (j + 1), ∑ k ∈ range (j + 1), (if i < k then e i * y k else 0) :=
        sum_comm
    _ = ∑ i ∈ range j, ∑ k ∈ range (j + 1), (if i < k then e i * y k else 0) := by
        rw [sum_range_succ]
        have h0 : (∑ k ∈ range (j + 1), (if j < k then e j * y k else 0)) = 0 := by
          apply sum_eq_zero
          intro k hk
          simp only [mem_range] at hk
          have hjk : ¬ (j < k) := by omega
          rw [if_neg hjk]
        rw [h0, add_zero]
    _ = ∑ i ∈ range j, e i * ∑ t ∈ range (j - i), y (i + 1 + t) := by
        refine sum_congr rfl fun i hi => ?_
        simp only [mem_range] at hi
        exact hinner i (by omega)
    _ = dot j e (AtrT j y) := by simp only [dot, AtrT]

lemma dot_Dtr (j : ℕ) (e y : ℕ → ℕ) :
    dot (j + 1) (Dtr j e) y = dot j e (DtrT y) := by
  have hinner : ∀ i < j, (∑ k ∈ range (j + 1), (if k ≤ i ∧ i < j then e i * y k else 0))
      = e i * ∑ k ∈ range (i + 1), y k := by
    intro i hij
    have h1 : (∑ k ∈ range (j + 1), (if k ≤ i ∧ i < j then e i * y k else 0))
        = ∑ k ∈ range (j + 1), (if k ≤ i then e i * y k else 0) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k ≤ i <;> simp [h, hij]
    rw [h1, mul_sum_ite, sum_range_ite_le (j + 1) i (by omega) y]
  calc dot (j + 1) (Dtr j e) y
      = ∑ k ∈ range (j + 1), ∑ i ∈ range (j + 1), (if k ≤ i ∧ i < j then e i * y k else 0) := by
        simp only [dot, Dtr]
        refine sum_congr rfl fun k hk => ?_
        simp only [mem_range] at hk
        rw [sum_mul, sum_range_ite_Ico (j + 1) k j (by omega) (fun i => e i * y k),
          sum_Ico_eq_sum_range]
    _ = ∑ i ∈ range (j + 1), ∑ k ∈ range (j + 1), (if k ≤ i ∧ i < j then e i * y k else 0) :=
        sum_comm
    _ = ∑ i ∈ range j, ∑ k ∈ range (j + 1), (if k ≤ i ∧ i < j then e i * y k else 0) := by
        rw [sum_range_succ]
        have h0 : (∑ k ∈ range (j + 1), (if k ≤ j ∧ j < j then e j * y k else 0)) = 0 := by
          apply sum_eq_zero
          intro k hk
          have hjj : ¬ (k ≤ j ∧ j < j) := by omega
          rw [if_neg hjj]
        rw [h0, add_zero]
    _ = ∑ i ∈ range j, e i * ∑ k ∈ range (i + 1), y k := by
        refine sum_congr rfl fun i hi => ?_
        simp only [mem_range] at hi
        exact hinner i hi
    _ = dot j e (DtrT y) := by simp only [dot, DtrT]

/-- `AtrT` is the conjugate of `DtrT` by reversal. -/
lemma AtrT_eq_rev_DtrT_rev (j : ℕ) (y : ℕ → ℕ) :
    ∀ k < j, AtrT j y k = rev j (DtrT (rev (j + 1) y)) k := by
  intro k hk
  simp only [AtrT, rev, DtrT]
  rw [show j - 1 - k + 1 = j - k by omega]
  rw [show (∑ i ∈ range (j - k), y (j + 1 - 1 - i)) = ∑ i ∈ range (j - k), y (j - i) by
        refine sum_range_eq_of_eq fun i _ => congrArg y (by omega)]
  rw [← sum_range_reflect (fun i => y (j - i)) (j - k)]
  exact sum_range_eq_of_eq fun i _ => congrArg y (by omega)

/-- `AtrT` applied to the reversal is the reversal of `DtrT`. -/
lemma AtrT_rev_eq_rev_DtrT (j : ℕ) (y : ℕ → ℕ) :
    ∀ k < j, AtrT j (rev (j + 1) y) k = rev j (DtrT y) k := by
  intro k hk
  simp only [AtrT, rev, DtrT]
  rw [show j - 1 - k + 1 = j - k by omega]
  rw [← sum_range_reflect y (j - k)]
  exact sum_range_eq_of_eq fun i _ => congrArg y (by omega)

/-! ## Monotonicity -/

/-- Nondecreasing on the range `[0,j)`. -/
def MonoUpto (j : ℕ) (y : ℕ → ℕ) : Prop := ∀ a b, a ≤ b → b < j → y a ≤ y b

/-- Strictly increasing on the range `[0,j)`. -/
def StrictMonoUpto (j : ℕ) (y : ℕ → ℕ) : Prop := ∀ a b, a < b → b < j → y a < y b

lemma DtrT_mono (z : ℕ → ℕ) : ∀ a b, a ≤ b → DtrT z a ≤ DtrT z b := by
  intro a b hab
  simp only [DtrT]
  exact sum_le_sum_of_subset_of_nonneg
    (fun x hx => by simp only [mem_range] at *; omega) (fun x _ _ => Nat.zero_le _)

lemma DtrT_mono_upto (j : ℕ) (z : ℕ → ℕ) : MonoUpto j (DtrT z) :=
  fun a b hab _ => DtrT_mono z a b hab

/-- `DtrT` is strictly increasing as soon as the input is positive. -/
lemma DtrT_strict {z : ℕ → ℕ} (hz : ∀ i, 0 < z i) : ∀ a b, a < b → DtrT z a < DtrT z b := by
  intro a b hab
  have h1 : DtrT z (a + 1) = DtrT z a + z (a + 1) := by
    simp only [DtrT]
    rw [sum_range_succ]
  have h2 : DtrT z a < DtrT z (a + 1) := by
    rw [h1]
    exact Nat.lt_add_of_pos_right (hz (a + 1))
  exact lt_of_lt_of_le h2 (DtrT_mono z (a + 1) b (by omega))

/-! ## The extremal vectors -/

/-- The extremal vector `c m j`. -/
def cvec : (m : ℕ) → (j : ℕ) → (ℕ → ℕ)
  | 0, _ => fun _ => 1
  | (m + 1), j => DtrT (rev (j + 1) (cvec m (j + 1)))

lemma cvec_zero (j : ℕ) : cvec 0 j = fun _ => 1 := rfl

lemma cvec_succ (m j : ℕ) :
    cvec (m + 1) j = DtrT (rev (j + 1) (cvec m (j + 1))) := rfl

lemma cvec_mono (m j : ℕ) : MonoUpto j (cvec m j) := by
  induction m generalizing j with
  | zero => intro a b _ _; simp [cvec]
  | succ m _ => rw [cvec_succ]; exact DtrT_mono_upto j _

lemma cvec_pos (m j : ℕ) : ∀ k, 0 < cvec m j k := by
  induction m generalizing j with
  | zero => intro k; simp [cvec]
  | succ m ih =>
    intro k
    rw [cvec_succ]
    simp only [DtrT]
    have hmem : 0 ∈ range (k + 1) := by simp
    have hle : rev (j + 1) (cvec m (j + 1)) 0
        ≤ ∑ i ∈ range (k + 1), rev (j + 1) (cvec m (j + 1)) i :=
      single_le_sum (fun i _ => Nat.zero_le _) hmem
    refine lt_of_lt_of_le ?_ hle
    simp only [rev]
    exact ih (j + 1) (j + 1 - 1 - 0)

lemma cvec_strict (m j : ℕ) (hm : 1 ≤ m) : StrictMonoUpto j (cvec m j) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [cvec_succ]
  exact fun a b hab _ => DtrT_strict (fun i => cvec_pos m' (j + 1) _) a b hab

/-! ## The key inequalities -/

lemma sum_range_le_rev {j k : ℕ} (y : ℕ → ℕ) (hy : MonoUpto (j + 1) y) (hk : k ≤ j) :
    (∑ i ∈ range (k + 1), y i) ≤ (∑ i ∈ range (k + 1), y (j - i)) := by
  have h1 : (∑ i ∈ range (k + 1), y (j - i)) = ∑ i ∈ range (k + 1), y (j - k + i) := by
    rw [← sum_range_reflect (fun i => y (j - i)) (k + 1)]
    exact sum_range_eq_of_eq fun i _ => congrArg y (by omega)
  rw [h1]
  exact sum_le_sum fun i hi => by
    simp only [mem_range] at hi
    exact hy i (j - k + i) (by omega) (by omega)

/-- Key inequality (i): `DtrT y ≤ DtrT (rev (j+1) y)` for nondecreasing `y`. -/
lemma DtrT_le_DtrT_rev (j : ℕ) (y : ℕ → ℕ) (hy : MonoUpto (j + 1) y) :
    ∀ k ≤ j, DtrT y k ≤ DtrT (rev (j + 1) y) k := by
  intro k hk
  have h2 : DtrT (rev (j + 1) y) k = ∑ i ∈ range (k + 1), y (j - i) := by
    simp only [DtrT, rev]
    refine sum_range_eq_of_eq fun i _ => congrArg y (by omega)
  rw [h2]
  exact sum_range_le_rev y hy hk

/-- Strict key inequality: the sum of the lowest `m` terms is strictly smaller than the sum of
the highest `m` terms, for a strictly increasing sequence. -/
lemma sum_range_lt_sum_Ico {j m : ℕ} (c : ℕ → ℕ) (hc : StrictMonoUpto j c)
    (hm : 0 < m) (hmj : m < j) :
    (∑ i ∈ range m, c i) < ∑ i ∈ Ico (j - m) j, c i := by
  rw [sum_Ico_eq_sum_range]
  rw [show j - (j - m) = m by omega]
  refine sum_lt_sum_of_nonempty ⟨0, by simp only [mem_range]; omega⟩ ?_
  intro i hi
  simp only [mem_range] at hi
  exact hc i (j - m + i) (by omega) (by omega)


/-! ## The rearrangement inequality -/

/-- Pairing identity underlying the rearrangement inequality. -/
lemma two_mul_rearrange (j : ℕ) (a b : ℕ → ℤ) :
    (2 : ℤ) * (∑ i ∈ range j, (a i - a (j - 1 - i)) * b i)
      = ∑ i ∈ range j, (a (j - 1 - i) - a i) * (b (j - 1 - i) - b i) := by
  have expand : ∀ i : ℕ, (a (j - 1 - i) - a i) * (b (j - 1 - i) - b i)
      = (a (j - 1 - i) - a i) * b (j - 1 - i) - (a (j - 1 - i) - a i) * b i := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => expand i), sum_sub_distrib]
  have h2 : (∑ i ∈ range j, (a (j - 1 - i) - a i) * b (j - 1 - i))
      = ∑ i ∈ range j, (a i - a (j - 1 - i)) * b i := by
    rw [← sum_range_reflect (fun i => (a i - a (j - 1 - i)) * b i) j]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    rw [show j - 1 - (j - 1 - i) = i by omega]
  rw [h2, ← sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun i _ =>
        show (a i - a (j - 1 - i)) * b i - (a (j - 1 - i) - a i) * b i
          = 2 * ((a i - a (j - 1 - i)) * b i) by ring), ← mul_sum]

/-- `dot j (rev j a) b = dot j a (rev j b)`. -/
lemma dot_rev_comm (j : ℕ) (a b : ℕ → ℕ) : dot j (rev j a) b = dot j a (rev j b) := by
  simp only [dot, rev]
  rw [← sum_range_reflect (fun i => a i * b (j - 1 - i)) j]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  rw [show j - 1 - (j - 1 - i) = i by omega]

/-- Termwise nonnegativity of the paired rearrangement terms. -/
lemma rearrange_term_nonneg {j : ℕ} {a b : ℕ → ℕ} (ha : StrictMonoUpto j a) (hb : MonoUpto j b)
    {i : ℕ} (hi : i < j) :
    (0 : ℤ) ≤ ((a (j - 1 - i) : ℤ) - a i) * ((b (j - 1 - i) : ℤ) - b i) := by
  rcases lt_trichotomy i (j - 1 - i) with h | h | h
  · have h1 : (a i : ℤ) ≤ a (j - 1 - i) := by
      exact_mod_cast le_of_lt (ha i (j - 1 - i) h (by omega))
    have h3 : (b i : ℤ) ≤ b (j - 1 - i) := by
      exact_mod_cast hb i (j - 1 - i) (by omega) (by omega)
    nlinarith
  · rw [← h]; simp
  · have h1 : (a (j - 1 - i) : ℤ) ≤ a i := by
      exact_mod_cast le_of_lt (ha (j - 1 - i) i h (by omega))
    have h3 : (b (j - 1 - i) : ℤ) ≤ b i := by
      exact_mod_cast hb (j - 1 - i) i (by omega) (by omega)
    nlinarith

/-- The `ℤ`-valued difference of the two pairings. -/
lemma rearrange_diff (j : ℕ) (a b : ℕ → ℕ) :
    (∑ i ∈ range j, ((a i : ℤ) - a (j - 1 - i)) * b i)
      = (∑ i ∈ range j, (a i : ℤ) * b i) - ∑ i ∈ range j, (a (j - 1 - i) : ℤ) * b i := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma dot_cast (j : ℕ) (a b : ℕ → ℕ) :
    ((dot j a b : ℕ) : ℤ) = ∑ i ∈ range j, (a i : ℤ) * b i := by
  simp only [dot, Nat.cast_sum, Nat.cast_mul]

/-- Rearrangement: for `a` strictly increasing and `b` nondecreasing on `[0,j)`, the
"reversed" pairing is at most the "sorted" pairing. -/
lemma dot_rev_le {j : ℕ} {a b : ℕ → ℕ} (ha : StrictMonoUpto j a) (hb : MonoUpto j b) :
    dot j (rev j a) b ≤ dot j a b := by
  have hpair := two_mul_rearrange j (fun i => (a i : ℤ)) (fun i => (b i : ℤ))
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ range j,
      ((a (j - 1 - i) : ℤ) - a i) * ((b (j - 1 - i) : ℤ) - b i) :=
    sum_nonneg fun i hi => rearrange_term_nonneg ha hb (mem_range.mp hi)
  have hD := rearrange_diff j a b
  have key : (0 : ℤ) ≤ ∑ i ∈ range j, ((a i : ℤ) - a (j - 1 - i)) * b i := by
    linarith
  have h3 : ((dot j (rev j a) b : ℕ) : ℤ) ≤ ((dot j a b : ℕ) : ℤ) := by
    rw [dot_cast, dot_cast]
    have hL : (∑ i ∈ range j, ((rev j a i : ℕ) : ℤ) * (b i : ℤ))
        = ∑ i ∈ range j, (a (j - 1 - i) : ℤ) * (b i : ℤ) :=
      sum_congr rfl fun i _ => by simp only [rev]
    rw [hL]
    linarith
  exact_mod_cast h3

/-- Strict rearrangement: if moreover `b` is not constant on `[0,j)` and `j ≥ 2`, the
inequality is strict. -/
lemma dot_rev_lt {j : ℕ} (hj : 2 ≤ j) {a b : ℕ → ℕ} (ha : StrictMonoUpto j a)
    (hb : MonoUpto j b) (hne : b 0 < b (j - 1)) :
    dot j (rev j a) b < dot j a b := by
  have hpair := two_mul_rearrange j (fun i => (a i : ℤ)) (fun i => (b i : ℤ))
  have hnonneg : ∀ i ∈ range j, (0 : ℤ) ≤
      ((a (j - 1 - i) : ℤ) - a i) * ((b (j - 1 - i) : ℤ) - b i) :=
    fun i hi => rearrange_term_nonneg ha hb (mem_range.mp hi)
  have hpos : (0 : ℤ) < ((a (j - 1 - 0) : ℤ) - a 0) * ((b (j - 1 - 0) : ℤ) - b 0) := by
    have h1 : (a 0 : ℤ) < a (j - 1) := by
      exact_mod_cast ha 0 (j - 1) (by omega) (by omega)
    have h3 : (b 0 : ℤ) < b (j - 1) := by exact_mod_cast hne
    have h4 : j - 1 - 0 = j - 1 := by omega
    rw [h4]
    nlinarith
  have hsum : (0 : ℤ) < ∑ i ∈ range j,
      ((a (j - 1 - i) : ℤ) - a i) * ((b (j - 1 - i) : ℤ) - b i) :=
    sum_pos' hnonneg ⟨0, by simp only [mem_range]; omega, by simpa using hpos⟩
  have hD := rearrange_diff j a b
  have key : (0 : ℤ) < ∑ i ∈ range j, ((a i : ℤ) - a (j - 1 - i)) * b i := by
    linarith
  have h3 : ((dot j (rev j a) b : ℕ) : ℤ) < ((dot j a b : ℕ) : ℤ) := by
    rw [dot_cast, dot_cast]
    have hL : (∑ i ∈ range j, ((rev j a i : ℕ) : ℤ) * (b i : ℤ))
        = ∑ i ∈ range j, (a (j - 1 - i) : ℤ) * (b i : ℤ) :=
      sum_congr rfl fun i _ => by simp only [rev]
    rw [hL]
    linarith
  exact_mod_cast h3


/-! ## Applying patterns to states, and the dual vectors -/

/-- Applying the pattern `w` (of length `r`) to a rank distribution of length `j`. -/
def E : (r : ℕ) → (Fin r → Bool) → (j : ℕ) → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, _, _, e => e
  | (r + 1), w, j, e => E r (Fin.tail w) (j + 1) ((if w 0 then Atr else Dtr j) e)

/-- The adjoint of `E`. -/
def dualOp : (r : ℕ) → (Fin r → Bool) → (j : ℕ) → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, _, _, y => y
  | (r + 1), w, j, y => (if w 0 then AtrT j else DtrT) (dualOp r (Fin.tail w) (j + 1) y)

/-- The dual vector of a pattern of length `r` at length `j`. -/
def dual (r : ℕ) (w : Fin r → Bool) (j : ℕ) : ℕ → ℕ := dualOp r w j (fun _ => 1)

/-- The alternating pattern `D U D U …` of length `r`. -/
def altD : (r : ℕ) → Fin r → Bool
  | 0, i => Fin.elim0 i
  | (r + 1), i => Fin.cases false (fun j => Bool.not (altD r j)) i

/-- The alternating pattern `U D U D …` of length `r`. -/
def altU (r : ℕ) : Fin r → Bool := fun i => Bool.not (altD r i)

lemma E_zero (j : ℕ) (e : ℕ → ℕ) : E 0 (Fin.elim0) j e = e := rfl

lemma E_succ (r j : ℕ) (w : Fin (r + 1) → Bool) (e : ℕ → ℕ) :
    E (r + 1) w j e = E r (Fin.tail w) (j + 1) ((if w 0 then Atr else Dtr j) e) := rfl

lemma dualOp_succ (r j : ℕ) (w : Fin (r + 1) → Bool) (y : ℕ → ℕ) :
    dualOp (r + 1) w j y
      = (if w 0 then AtrT j else DtrT) (dualOp r (Fin.tail w) (j + 1) y) := rfl

lemma dual_succ (r j : ℕ) (w : Fin (r + 1) → Bool) :
    dual (r + 1) w j = (if w 0 then AtrT j else DtrT) (dual r (Fin.tail w) (j + 1)) := rfl

lemma altD_zero_val (r : ℕ) : altD (r + 1) 0 = false := Fin.cases_zero

lemma altD_succ_val (r : ℕ) (i : Fin r) : altD (r + 1) i.succ = Bool.not (altD r i) := by
  simp only [altD, Fin.cases_succ]

lemma altD_tail (r : ℕ) : Fin.tail (altD (r + 1)) = altU r := by
  funext i
  simp only [Fin.tail, altD_succ_val, altU]

lemma altU_zero_val (r : ℕ) : altU (r + 1) 0 = true := by
  simp only [altU, altD_zero_val, Bool.not_false]

lemma altU_succ_val (r : ℕ) (i : Fin r) : altU (r + 1) i.succ = Bool.not (altU r i) := by
  simp only [altU, altD_succ_val, Bool.not_not]

lemma altU_tail (r : ℕ) : Fin.tail (altU (r + 1)) = altD r := by
  funext i
  simp only [Fin.tail, altU, altD_succ_val, Bool.not_not]

/-! ## Transpose helpers -/

lemma dot_comm (j : ℕ) (a b : ℕ → ℕ) : dot j a b = dot j b a := by
  simp only [dot]
  exact sum_congr rfl fun i _ => Nat.mul_comm _ _

lemma dot_AtrT (j : ℕ) (e y : ℕ → ℕ) : dot j (AtrT j y) e = dot (j + 1) (Atr e) y := by
  rw [dot_comm, dot_Atr, dot_comm]

lemma dot_DtrT (j : ℕ) (e y : ℕ → ℕ) : dot j (DtrT y) e = dot (j + 1) (Dtr j e) y := by
  rw [dot_comm, dot_Dtr, dot_comm]

/-- The adjunction identity: `dualOp` is the adjoint of `E`. -/
lemma dot_E (r j : ℕ) (w : Fin r → Bool) (e y : ℕ → ℕ) :
    dot (j + r) (E r w j e) y = dot j e (dualOp r w j y) := by
  induction r generalizing j e y with
  | zero => rfl
  | succ r ih =>
    rw [E_succ, dualOp_succ]
    have h1 : dot (j + (r + 1)) (E r (Fin.tail w) (j + 1) ((if w 0 then Atr else Dtr j) e)) y
        = dot (j + 1) ((if w 0 then Atr else Dtr j) e) (dualOp r (Fin.tail w) (j + 1) y) := by
      have := ih (j + 1) (Fin.tail w) ((if w 0 then Atr else Dtr j) e) y
      rwa [show j + 1 + r = j + (r + 1) by omega] at this
    rw [h1]
    by_cases hw : w 0 = true
    · rw [if_pos hw, if_pos hw]
      exact dot_Atr j e (dualOp r (Fin.tail w) (j + 1) y)
    · rw [if_neg hw, if_neg hw]
      exact dot_Dtr j e (dualOp r (Fin.tail w) (j + 1) y)

/-! ## Monotonicity helpers for the operators -/

/-- Nonincreasing on the range `[0,j)`. -/
def AntiMonoUpto (j : ℕ) (y : ℕ → ℕ) : Prop := ∀ a b, a ≤ b → b < j → y b ≤ y a

lemma Atr_mono (e : ℕ → ℕ) (j : ℕ) : MonoUpto j (Atr e) := by
  intro a b hab _
  simp only [Atr]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
      simp only [mem_range] at *; omega) (fun x _ _ => Nat.zero_le _)

lemma Atr_zero (e : ℕ → ℕ) : Atr e 0 = 0 := rfl

lemma Atr_tot (j : ℕ) (e : ℕ → ℕ) : Atr e j = tot j e := rfl

lemma Dtr_succ_le (j k : ℕ) (e : ℕ → ℕ) : Dtr j e (k + 1) ≤ Dtr j e k := by
  have h1 : Dtr j e k = ∑ i ∈ range (j - k), e (k + i) := rfl
  have h2 : Dtr j e (k + 1) = ∑ i ∈ range (j - (k + 1)), e (k + 1 + i) := rfl
  by_cases h : k < j
  · rw [h1, h2, show j - k = (j - (k + 1)) + 1 by omega, sum_range_succ']
    simp only [Nat.add_zero]
    have h3 : (∑ i ∈ range (j - (k + 1)), e (k + (i + 1)))
        = ∑ i ∈ range (j - (k + 1)), e (k + 1 + i) :=
      sum_congr rfl fun i _ => congrArg e (by omega)
    rw [h3]
    exact le_add_of_nonneg_right (Nat.zero_le _)
  · rw [h1, h2, show j - k = 0 by omega, show j - (k + 1) = 0 by omega]
    simp

lemma Dtr_anti (j : ℕ) (e : ℕ → ℕ) : AntiMonoUpto (j + 1) (Dtr j e) := by
  intro a b hab _
  exact Nat.le_induction le_rfl (fun n _ ih => le_trans (Dtr_succ_le j n e) ih) b hab

lemma Dtr_last (j : ℕ) (e : ℕ → ℕ) : Dtr j e j = 0 := by
  simp only [Dtr]
  rw [show j - j = 0 by omega]
  simp

lemma Dtr_zero (j : ℕ) (e : ℕ → ℕ) : Dtr j e 0 = tot j e := by
  simp only [Dtr, tot]
  refine sum_range_eq_of_eq fun i _ => ?_
  exact congrArg e (by omega)

lemma tot_pos {j : ℕ} {e : ℕ → ℕ} {i : ℕ} (hi : i < j) (h : 0 < e i) : 0 < tot j e := by
  simp only [tot]
  exact lt_of_lt_of_le h (single_le_sum (fun i _ => Nat.zero_le _) (mem_range.mpr hi))

lemma dot_le_dot {j : ℕ} {a b : ℕ → ℕ} (h : ∀ i < j, a i ≤ b i) (e : ℕ → ℕ) :
    dot j a e ≤ dot j b e := by
  simp only [dot]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (h i (mem_range.mp hi))

lemma dot_congr {j : ℕ} {a a' : ℕ → ℕ} (h : ∀ i < j, a i = a' i) (b : ℕ → ℕ) :
    dot j a b = dot j a' b := by
  simp only [dot]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

lemma rev_rev {j : ℕ} (a : ℕ → ℕ) : ∀ k < j, rev j (rev j a) k = a k := by
  intro k hk
  simp only [rev]
  rw [show j - 1 - (j - 1 - k) = k by omega]

lemma rev_anti_mono {j : ℕ} {e : ℕ → ℕ} (h : AntiMonoUpto j e) : MonoUpto j (rev j e) := by
  intro a b hab hb
  simp only [rev]
  exact h (j - 1 - b) (j - 1 - a) (by omega) (by omega)

lemma DtrT_congr {N : ℕ} {z z' : ℕ → ℕ} (h : ∀ i < N, z i = z' i) {k : ℕ} (hk : k < N) :
    DtrT z k = DtrT z' k := by
  simp only [DtrT]
  exact sum_congr rfl fun i hi => h i (by simp only [mem_range] at hi; omega)

lemma AtrT_congr {N : ℕ} {z z' : ℕ → ℕ} (h : ∀ i < N, z i = z' i) {j k : ℕ} (hj : j < N)
    (hk : k < j) : AtrT j z k = AtrT j z' k := by
  simp only [AtrT]
  exact sum_congr rfl fun i hi => h _ (by simp only [mem_range] at hi; omega)

/-- Strict rearrangement for nonincreasing `b`. -/
lemma dot_rev_lt_anti {j : ℕ} (hj : 2 ≤ j) {a b : ℕ → ℕ} (ha : StrictMonoUpto j a)
    (hb : AntiMonoUpto j b) (hne : b (j - 1) < b 0) :
    dot j a b < dot j (rev j a) b := by
  have hb' : MonoUpto j (rev j b) := rev_anti_mono hb
  have hne' : (rev j b) 0 < (rev j b) (j - 1) := by
    simp only [rev]
    rw [show j - 1 - 0 = j - 1 by omega, show j - 1 - (j - 1) = 0 by omega]
    exact hne
  have h := dot_rev_lt hj ha hb' hne'
  rw [← dot_rev_comm j (rev j a) b, dot_congr (fun i hi => rev_rev a i hi) b,
    ← dot_rev_comm j a b] at h
  exact h

/-! ## The dual vectors of the alternating patterns -/

lemma eq_altD_of_tail {r : ℕ} {w : Fin (r + 1) → Bool} (h0 : w 0 = false)
    (ht : Fin.tail w = altU r) : w = altD (r + 1) := by
  funext i
  induction i using Fin.cases with
  | zero => rw [altD_zero_val]; exact h0
  | succ i =>
    have h1 : w i.succ = altU r i := by
      have := congrFun ht i
      simpa only [Fin.tail] using this
    rw [h1, altD_succ_val]
    rfl

lemma eq_altU_of_tail {r : ℕ} {w : Fin (r + 1) → Bool} (h0 : w 0 = true)
    (ht : Fin.tail w = altD r) : w = altU (r + 1) := by
  funext i
  induction i using Fin.cases with
  | zero => rw [altU_zero_val]; exact h0
  | succ i =>
    have h1 : w i.succ = altD r i := by
      have := congrFun ht i
      simpa only [Fin.tail] using this
    rw [h1]
    show altD r i = Bool.not (altD (r + 1) i.succ)
    rw [altD_succ_val, Bool.not_not]

lemma dual_alt (r j : ℕ) :
    (∀ k < j, dual r (altD r) j k = cvec r j k) ∧
    (∀ k < j, dual r (altU r) j k = rev j (cvec r j) k) := by
  induction r generalizing j with
  | zero =>
    constructor
    · intro k _
      simp only [dual, dualOp, cvec_zero]
    · intro k _
      simp only [dual, dualOp, cvec_zero, rev]
  | succ r ih =>
    constructor
    · intro k hk
      have h0 : ¬ (altD (r + 1) 0 = true) := by rw [altD_zero_val]; simp
      rw [dual_succ, if_neg h0, altD_tail]
      rw [cvec_succ]
      refine DtrT_congr (N := j + 1) (fun i hi => ?_) (by omega)
      exact (ih (j + 1)).2 i hi
    · intro k hk
      have h0 : altU (r + 1) 0 = true := altU_zero_val r
      rw [dual_succ, if_pos h0, altU_tail]
      have hcongr : AtrT j (dual r (altD r) (j + 1)) k = AtrT j (cvec r (j + 1)) k :=
        AtrT_congr (fun i hi => (ih (j + 1)).1 i hi) (by omega) hk
      rw [hcongr, AtrT_eq_rev_DtrT_rev j (cvec r (j + 1)) k hk]
      rw [cvec_succ]

/-! ## The main comparison theorem

For a state `e` that is nondecreasing on `[0,j)`, the best continuation of any pattern of
length `r` is the alternating pattern starting with a descent, and it is the only one achieving
the bound; symmetrically for nonincreasing states. -/

theorem dual_main (r : ℕ) :
    (∀ (j : ℕ) (e : ℕ → ℕ), 2 ≤ j → MonoUpto j e → e 0 < e (j - 1) → ∀ w : Fin r → Bool,
        dot j (dual r w j) e ≤ dot j (cvec r j) e ∧
          (dot j (dual r w j) e = dot j (cvec r j) e → w = altD r)) ∧
    (∀ (j : ℕ) (e : ℕ → ℕ), 2 ≤ j → AntiMonoUpto j e → e (j - 1) < e 0 → ∀ w : Fin r → Bool,
        dot j (dual r w j) e ≤ dot j (rev j (cvec r j)) e ∧
          (dot j (dual r w j) e = dot j (rev j (cvec r j)) e → w = altU r)) := by
  induction r with
  | zero =>
    constructor
    · intro j e _ _ _ w
      have h : dual 0 w j = cvec 0 j := rfl
      exact ⟨le_of_eq (congrArg (fun z => dot j z e) h), fun _ => by
        funext i; exact Fin.elim0 i⟩
    · intro j e _ _ _ w
      have h : dual 0 w j = rev j (cvec 0 j) := rfl
      exact ⟨le_of_eq (congrArg (fun z => dot j z e) h), fun _ => by
        funext i; exact Fin.elim0 i⟩
  | succ r ih =>
    constructor
    · -- nondecreasing state: the descent-first alternating pattern is optimal
      intro j e hj hmono hne w
      have hpos : 0 < tot j e := tot_pos (i := j - 1) (show j - 1 < j by omega) (by omega)
      by_cases hw : w 0 = true
      · have hdual : dual (r + 1) w j = AtrT j (dual r (Fin.tail w) (j + 1)) := by
          rw [dual_succ, if_pos hw]
        have hstate_mono : MonoUpto (j + 1) (Atr e) := Atr_mono e (j + 1)
        have hstate_ne : (Atr e) 0 < (Atr e) ((j + 1) - 1) := by
          rw [show (j + 1) - 1 = j by omega, Atr_zero, Atr_tot]
          exact hpos
        obtain ⟨hle, _⟩ := (ih.1 (j + 1) (Atr e) (by omega) hstate_mono hstate_ne) (Fin.tail w)
        have h1 : dot (j + 1) (cvec r (j + 1)) (Atr e) = dot j (rev j (cvec (r + 1) j)) e := by
          rw [dot_comm, ← dot_AtrT j e (cvec r (j + 1))]
          exact dot_congr (fun k hk => by
            rw [AtrT_eq_rev_DtrT_rev j (cvec r (j + 1)) k hk, cvec_succ]) e
        have h2 : dot j (rev j (cvec (r + 1) j)) e < dot j (cvec (r + 1) j) e :=
          dot_rev_lt hj (cvec_strict (r + 1) j (by omega)) hmono hne
        have hchain : dot j (dual (r + 1) w j) e < dot j (cvec (r + 1) j) e := by
          rw [hdual, dot_AtrT, dot_comm]
          exact lt_of_le_of_lt hle (by rw [h1]; exact h2)
        exact ⟨le_of_lt hchain, fun heq => absurd heq (ne_of_lt hchain)⟩
      · have hw' : w 0 = false := by cases h : w 0 <;> simp_all
        have hdual : dual (r + 1) w j = DtrT (dual r (Fin.tail w) (j + 1)) := by
          rw [dual_succ, if_neg hw]
        have hstate_anti : AntiMonoUpto (j + 1) (Dtr j e) := Dtr_anti j e
        have hstate_ne : (Dtr j e) ((j + 1) - 1) < (Dtr j e) 0 := by
          rw [show (j + 1) - 1 = j by omega, Dtr_last, Dtr_zero]
          exact hpos
        obtain ⟨hle, heq⟩ := (ih.2 (j + 1) (Dtr j e) (by omega) hstate_anti hstate_ne) (Fin.tail w)
        have h1 : dot (j + 1) (rev (j + 1) (cvec r (j + 1))) (Dtr j e)
            = dot j (cvec (r + 1) j) e := by
          rw [dot_comm, ← dot_DtrT j e (rev (j + 1) (cvec r (j + 1)))]
          exact dot_congr (fun k hk => by rw [cvec_succ]) e
        have hval : dot j (dual (r + 1) w j) e
            = dot (j + 1) (dual r (Fin.tail w) (j + 1)) (Dtr j e) := by
          rw [hdual, dot_DtrT, dot_comm]
        refine ⟨by rw [hval, ← h1]; exact hle, fun heq2 => ?_⟩
        exact eq_altD_of_tail hw' (heq (by rw [hval, ← h1] at heq2; exact heq2))
    · -- nonincreasing state: the ascent-first alternating pattern is optimal
      intro j e hj hanti hne w
      have hpos : 0 < tot j e := tot_pos (i := 0) (show 0 < j by omega) (by omega)
      by_cases hw : w 0 = true
      · have hdual : dual (r + 1) w j = AtrT j (dual r (Fin.tail w) (j + 1)) := by
          rw [dual_succ, if_pos hw]
        have hstate_mono : MonoUpto (j + 1) (Atr e) := Atr_mono e (j + 1)
        have hstate_ne : (Atr e) 0 < (Atr e) ((j + 1) - 1) := by
          rw [show (j + 1) - 1 = j by omega, Atr_zero, Atr_tot]
          exact hpos
        obtain ⟨hle, heq⟩ := (ih.1 (j + 1) (Atr e) (by omega) hstate_mono hstate_ne) (Fin.tail w)
        have h1 : dot (j + 1) (cvec r (j + 1)) (Atr e) = dot j (rev j (cvec (r + 1) j)) e := by
          rw [dot_comm, ← dot_AtrT j e (cvec r (j + 1))]
          exact dot_congr (fun k hk => by
            rw [AtrT_eq_rev_DtrT_rev j (cvec r (j + 1)) k hk, cvec_succ]) e
        have hval : dot j (dual (r + 1) w j) e
            = dot (j + 1) (dual r (Fin.tail w) (j + 1)) (Atr e) := by
          rw [hdual, dot_AtrT, dot_comm]
        refine ⟨by rw [hval, ← h1]; exact hle, fun heq2 => ?_⟩
        exact eq_altU_of_tail hw (heq (by rw [hval, ← h1] at heq2; exact heq2))
      · have hdual : dual (r + 1) w j = DtrT (dual r (Fin.tail w) (j + 1)) := by
          rw [dual_succ, if_neg hw]
        have hstate_anti : AntiMonoUpto (j + 1) (Dtr j e) := Dtr_anti j e
        have hstate_ne : (Dtr j e) ((j + 1) - 1) < (Dtr j e) 0 := by
          rw [show (j + 1) - 1 = j by omega, Dtr_last, Dtr_zero]
          exact hpos
        obtain ⟨hle, _⟩ := (ih.2 (j + 1) (Dtr j e) (by omega) hstate_anti hstate_ne) (Fin.tail w)
        have h1 : dot (j + 1) (rev (j + 1) (cvec r (j + 1))) (Dtr j e)
            = dot j (cvec (r + 1) j) e := by
          rw [dot_comm, ← dot_DtrT j e (rev (j + 1) (cvec r (j + 1)))]
          exact dot_congr (fun k hk => by rw [cvec_succ]) e
        have h2 : dot j (cvec (r + 1) j) e < dot j (rev j (cvec (r + 1) j)) e :=
          dot_rev_lt_anti hj (cvec_strict (r + 1) j (by omega)) hanti hne
        have hchain : dot j (dual (r + 1) w j) e < dot j (rev j (cvec (r + 1) j)) e := by
          rw [hdual, dot_DtrT, dot_comm]
          exact lt_of_le_of_lt (by rw [← h1]; exact hle) h2
        exact ⟨le_of_lt hchain, fun heq => absurd heq (ne_of_lt hchain)⟩
end Submission.Alg
