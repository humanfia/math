import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-!
# `Submission.large_count`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.large_count`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/large_count/`
belong to this obligation.
-/

namespace Submission.Obl.large_count

/-! ## Counting occurrences -/

def cnt (a : ℕ → ℕ) (v n : ℕ) : ℕ := ((Finset.range n).filter (fun i => a i = v)).card

lemma cnt_succ (a : ℕ → ℕ) (v n : ℕ) :
    cnt a v (n + 1) = cnt a v n + if a n = v then 1 else 0 := by
  rw [cnt, cnt, Finset.range_add_one, Finset.filter_insert]
  by_cases h : a n = v
  · simp [h]
  · simp [h]

lemma cnt_mono (a : ℕ → ℕ) (v : ℕ) : Monotone (cnt a v) := by
  intro n m hnm
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.range_subset_range.mpr hnm

lemma cnt_succ_of_ne (a : ℕ → ℕ) {x n : ℕ} (h : a n ≠ x) :
    cnt a x (n + 1) = cnt a x n := by
  rw [cnt_succ]; simp [h]

lemma mem_image_of_cnt_pos (a : ℕ → ℕ) {x n : ℕ} (h : 0 < cnt a x n) :
    x ∈ (Finset.range n).image a := by
  rw [cnt, Finset.card_pos] at h
  obtain ⟨i, hi⟩ := h
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi.1, hi.2⟩

lemma cnt_eq_of_forall_no_occ (a : ℕ → ℕ) (v : ℕ) {s t : ℕ} (hst : s ≤ t)
    (h : ∀ i, s ≤ i → i < t → a i ≠ v) : cnt a v t = cnt a v s := by
  unfold cnt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hit, hi⟩
    refine ⟨?_, hi⟩
    by_contra hlt
    exact h i (by omega) hit hi
  · rintro ⟨his, hi⟩
    exact ⟨by omega, hi⟩

/-! ## The recurrence -/

lemma a_succ_eq (a : ℕ → ℕ) (N : ℕ) (hcond : Imo2024P3.Condition a N) (n : ℕ) (hn : N < n) :
    a n = cnt a (a (n - 1)) (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := hcond.2 (m + 1) (by omega)
  have h' : a (m + 1) = cnt a (a m) (m + 1) := by simpa [cnt] using h
  rw [cnt_succ] at h'
  simpa using h'

/-! ## The set of values with at least `v` occurrences by time `n` -/

def Sset (a : ℕ → ℕ) (v n : ℕ) : Finset ℕ :=
  ((Finset.range n).image a).filter (fun x => v ≤ cnt a x n)

lemma mem_Sset (a : ℕ → ℕ) (v n x : ℕ) :
    x ∈ Sset a v n ↔ x ∈ (Finset.range n).image a ∧ v ≤ cnt a x n := by
  simp [Sset]

lemma Sset_mono (a : ℕ → ℕ) (v : ℕ) : Monotone (Sset a v) := by
  intro n m hnm x hx
  rw [mem_Sset] at hx ⊢
  obtain ⟨i, hi, hai⟩ := Finset.mem_image.mp hx.1
  have hir : i < n := Finset.mem_range.mp hi
  exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hai⟩,
    le_trans hx.2 (cnt_mono a x hnm)⟩

lemma Sset_succ_card (a : ℕ → ℕ) (N : ℕ) (hcond : Imo2024P3.Condition a N)
    (v : ℕ) (hv : 1 ≤ v) {n : ℕ} (hn : N ≤ n) :
    (Sset a v (n + 1)).card = (Sset a v n).card + (if a (n + 1) = v then 1 else 0) := by
  have hrec : a (n + 1) = cnt a (a n) n + 1 := by
    have h := a_succ_eq a N hcond (n + 1) (by omega)
    simpa using h
  have himg_mono : ∀ x, x ∈ (Finset.range n).image a → x ∈ (Finset.range (n+1)).image a := by
    intro x hx
    obtain ⟨i, hi, hai⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), hai⟩

  have hstep : ∀ x, x ≠ a n →
      (x ∈ Sset a v (n + 1) ↔ x ∈ Sset a v n) := by
    intro x hx
    have hne : a n ≠ x := fun h => hx h.symm
    rw [mem_Sset, mem_Sset]
    constructor
    · rintro ⟨himg, hc⟩
      obtain ⟨i, hi, hai⟩ := Finset.mem_image.mp himg
      have hir : i < n + 1 := Finset.mem_range.mp hi
      have hi' : i < n := by
        rcases Nat.lt_or_ge i n with h | h
        · exact h
        · have : i = n := by omega
          exact absurd (by rw [← hai, this]) hx
      exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi', hai⟩,
        by rwa [cnt_succ_of_ne a hne] at hc⟩
    · rintro ⟨himg, hc⟩
      exact ⟨himg_mono x himg, by rwa [cnt_succ_of_ne a hne]⟩
  by_cases hcross : cnt a (a n) n = v - 1
  · have hval : a (n + 1) = v := by omega
    have hmem : a n ∈ Sset a v (n + 1) := by
      rw [mem_Sset]
      exact ⟨Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩,
        by rw [cnt_succ]; simp; omega⟩
    have hnotmem : a n ∉ Sset a v n := by
      rw [mem_Sset]
      rintro ⟨-, hc⟩
      omega
    have hS : Sset a v (n + 1) = insert (a n) (Sset a v n) := by
      ext x
      by_cases hx : x = a n
      · subst x; simp [hmem]
      · rw [hstep x hx]; simp [hx]
    rw [hS, Finset.card_insert_of_notMem hnotmem, if_pos hval]
  · have hval : a (n + 1) ≠ v := by omega
    have hS : Sset a v (n + 1) = Sset a v n := by
      ext x
      by_cases hx : x = a n
      · subst x
        rw [mem_Sset, mem_Sset]
        constructor
        · rintro ⟨-, hc⟩
          rw [cnt_succ] at hc
          simp only [ite_true] at hc
          have hcv : v ≤ cnt a (a n) n := by omega
          exact ⟨mem_image_of_cnt_pos a (by omega), hcv⟩
        · rintro ⟨-, hc⟩
          exact ⟨Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩,
            by rw [cnt_succ]; simp only [ite_true]; omega⟩
      · exact hstep x hx
    rw [hS, if_neg hval, Nat.add_zero]

end Submission.Obl.large_count

namespace Submission.Obl.large_count

/-! ## Counting zero and positivity -/

lemma cnt_zero_of_pos (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) (n : ℕ) : cnt a 0 n = 0 := by
  rw [cnt]
  apply Finset.card_eq_zero.mpr
  rw [Finset.filter_eq_empty_iff]
  intro i _
  have := ha i
  omega

lemma cnt_le_self (a : ℕ → ℕ) (x n : ℕ) : cnt a x n ≤ n := by
  rw [cnt]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-! ## Bound from the hypotheses -/

lemma exists_bound_all (a : ℕ → ℕ) (C : ℕ)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v) :
    ∀ v, ∃ M, C < v → ∀ n, M ≤ n → a n ≠ v := by
  intro v
  by_cases hv : C < v
  · obtain ⟨M, hM⟩ := hfin v hv
    exact ⟨M, fun _ => hM⟩
  · exact ⟨0, fun h => absurd h hv⟩

noncomputable def mfun (a : ℕ → ℕ) (C : ℕ)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v) (v : ℕ) : ℕ :=
  Classical.choose (exists_bound_all a C hfin v)

lemma mfun_spec (a : ℕ → ℕ) (C : ℕ)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v) {v : ℕ} (hv : C < v) :
    ∀ n, mfun a C hfin v ≤ n → a n ≠ v :=
  Classical.choose_spec (exists_bound_all a C hfin v) hv

noncomputable def T (a : ℕ → ℕ) (C : ℕ)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v) (v : ℕ) : ℕ :=
  cnt a v (mfun a C hfin v)

lemma cnt_eq_T (a : ℕ → ℕ) (C : ℕ)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v)
    {v : ℕ} (hv : C < v) {n : ℕ} (hn : mfun a C hfin v ≤ n) :
    cnt a v n = T a C hfin v := by
  rw [T]
  exact cnt_eq_of_forall_no_occ a v hn (fun i hi _ => mfun_spec a C hfin hv i hi)

lemma cnt_le_T (a : ℕ → ℕ) (C : ℕ)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v)
    {v : ℕ} (hv : C < v) (n : ℕ) : cnt a v n ≤ T a C hfin v := by
  have h1 : cnt a v n ≤ cnt a v (max n (mfun a C hfin v)) := cnt_mono a v (le_max_left _ _)
  have h2 : cnt a v (max n (mfun a C hfin v)) = T a C hfin v :=
    cnt_eq_T a C hfin hv (le_max_right _ _)
  exact h1.trans_eq h2

/-! ## The main bound `B` -/

def Bconst (a : ℕ → ℕ) (N C : ℕ) : ℕ :=
  max C (max N ((Finset.range (N + 1)).sup a))

lemma lt_of_Bconst {a : ℕ → ℕ} {N C v : ℕ} (h : Bconst a N C < v) :
    C < v ∧ N < v ∧ (Finset.range (N + 1)).sup a < v := by
  unfold Bconst at h
  omega

/-! ## The identity `cnt v (n+1) = card Sset v n` -/

lemma J (a : ℕ → ℕ) (N C : ℕ) (hcond : Imo2024P3.Condition a N)
    (v : ℕ) (hv : Bconst a N C < v) :
    ∀ n, N ≤ n → cnt a v (n + 1) = (Sset a v n).card := by
  obtain ⟨hvC, hvN, hvMax⟩ := lt_of_Bconst hv
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hzero : cnt a v (N + 1) = 0 := by
      rw [cnt]
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro i hi
      rw [Finset.mem_range] at hi
      have hle : a i ≤ (Finset.range (N + 1)).sup a :=
        Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
      omega
    have hempty : Sset a v N = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_Sset] at hx
      have hle := cnt_le_self a x N
      omega
    rw [hzero, hempty, Finset.card_empty]
  | succ n hn ih =>
    calc cnt a v (n + 1 + 1)
        = cnt a v (n + 1) + (if a (n + 1) = v then 1 else 0) := cnt_succ a v (n + 1)
      _ = (Sset a v n).card + (if a (n + 1) = v then 1 else 0) := by rw [ih]
      _ = (Sset a v (n + 1)).card := (Sset_succ_card a N hcond v (by omega) hn).symm

end Submission.Obl.large_count

namespace Submission.Obl.large_count

/-! ## Reaching a given count for the small values -/

lemma exists_cnt_ge_of_inf (a : ℕ → ℕ) (C : ℕ)
    (hinf : ∀ v, 0 < v → v ≤ C → ∀ M, ∃ n, M ≤ n ∧ a n = v)
    {x : ℕ} (hx0 : 0 < x) (hxC : x ≤ C) (k : ℕ) : ∃ m, k ≤ cnt a x m := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := hinf x hx0 hxC (m + 1)
    refine ⟨n + 1, ?_⟩
    have h1 : cnt a x (n + 1) = cnt a x n + 1 := by
      rw [cnt_succ]; simp [hn.2]
    have h2 : cnt a x m ≤ cnt a x n := cnt_mono a x (by omega : m ≤ n)
    omega

lemma exists_cnt_ge (a : ℕ → ℕ) (C : ℕ)
    (hinf : ∀ v, 0 < v → v ≤ C → ∀ M, ∃ n, M ≤ n ∧ a n = v) (k : ℕ) :
    ∀ x, ∃ m, (0 < x → x ≤ C → k ≤ cnt a x m) := by
  intro x
  by_cases hx : 0 < x ∧ x ≤ C
  · obtain ⟨m, hm⟩ := exists_cnt_ge_of_inf a C hinf hx.1 hx.2 k
    exact ⟨m, fun _ _ => hm⟩
  · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩

noncomputable def reach (a : ℕ → ℕ) (C : ℕ)
    (hinf : ∀ v, 0 < v → v ≤ C → ∀ M, ∃ n, M ≤ n ∧ a n = v) (k x : ℕ) : ℕ :=
  Nat.find (exists_cnt_ge a C hinf k x)

lemma reach_le_cnt (a : ℕ → ℕ) (C : ℕ)
    (hinf : ∀ v, 0 < v → v ≤ C → ∀ M, ∃ n, M ≤ n ∧ a n = v)
    {k x : ℕ} (hx0 : 0 < x) (hxC : x ≤ C) :
    k ≤ cnt a x (reach a C hinf k x) :=
  Nat.find_spec (exists_cnt_ge a C hinf k x) hx0 hxC

noncomputable def n0 (a : ℕ → ℕ) (N C : ℕ)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v)
    (hinf : ∀ v, 0 < v → v ≤ C → ∀ M, ∃ n, M ≤ n ∧ a n = v) (v : ℕ) : ℕ :=
  max (max N (mfun a C hfin v)) ((Finset.Icc 1 C).sup (fun x => reach a C hinf v x))

noncomputable def Sf (a : ℕ → ℕ) (N C : ℕ)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v)
    (hinf : ∀ v, 0 < v → v ≤ C → ∀ M, ∃ n, M ≤ n ∧ a n = v) (v : ℕ) : Finset ℕ :=
  (Sset a v (n0 a N C hfin hinf v)).filter (fun x => C < x)

lemma n0_ge_N (a : ℕ → ℕ) (N C : ℕ)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v)
    (hinf : ∀ v, 0 < v → v ≤ C → ∀ M, ∃ n, M ≤ n ∧ a n = v) (v : ℕ) :
    N ≤ n0 a N C hfin hinf v := by
  unfold n0
  exact le_trans (le_max_left N _) (le_max_left _ _)

lemma mfun_le_n0 (a : ℕ → ℕ) (N C : ℕ)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v)
    (hinf : ∀ v, 0 < v → v ≤ C → ∀ M, ∃ n, M ≤ n ∧ a n = v) (v : ℕ) :
    mfun a C hfin v ≤ n0 a N C hfin hinf v := by
  unfold n0
  exact le_trans (le_max_right N _) (le_max_left _ _)

lemma reach_le_n0 (a : ℕ → ℕ) (N C : ℕ)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v)
    (hinf : ∀ v, 0 < v → v ≤ C → ∀ M, ∃ n, M ≤ n ∧ a n = v)
    {k x : ℕ} (hx : x ∈ Finset.Icc 1 C) :
    reach a C hinf k x ≤ n0 a N C hfin hinf k := by
  unfold n0
  exact le_trans (Finset.le_sup (f := fun y => reach a C hinf k y) hx) (le_max_right _ _)

lemma T_eq (a : ℕ → ℕ) (N C : ℕ) (hcond : Imo2024P3.Condition a N)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v)
    (hinf : ∀ v, 0 < v → v ≤ C → ∀ M, ∃ n, M ≤ n ∧ a n = v)
    (v : ℕ) (hv : Bconst a N C < v) :
    T a C hfin v = C + (Sf a N C hfin hinf v).card := by
  obtain ⟨hvC, hvN, hvMax⟩ := lt_of_Bconst hv
  have hv1 : 1 ≤ v := by omega
  have hNn0 := n0_ge_N a N C hfin hinf v
  have hmfn0 := mfun_le_n0 a N C hfin hinf v
  have hcardS : (Sset a v (n0 a N C hfin hinf v)).card = T a C hfin v := by
    rw [← J a N C hcond v hv (n0 a N C hfin hinf v) hNn0]
    exact cnt_eq_T a C hfin hvC (by omega)
  have hS_eq : Sset a v (n0 a N C hfin hinf v)
      = Finset.Icc 1 C ∪ Sf a N C hfin hinf v := by
    ext x
    rw [Finset.mem_union, Finset.mem_Icc, mem_Sset, Sf, Finset.mem_filter, mem_Sset]
    constructor
    · rintro ⟨himg, hc⟩
      by_cases hx : x ≤ C
      · left
        refine ⟨?_, hx⟩
        rcases Nat.eq_zero_or_pos x with h0 | hpos
        · exfalso
          rw [h0, cnt_zero_of_pos a hcond.1] at hc
          omega
        · exact hpos
      · exact Or.inr ⟨⟨himg, hc⟩, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨himg, hc⟩, hgt⟩)
      · have hreach : v ≤ cnt a x (reach a C hinf v x) :=
          reach_le_cnt a C hinf (k := v) h1 h2
        have hle : reach a C hinf v x ≤ n0 a N C hfin hinf v := by
          unfold n0
          exact le_trans
            (Finset.le_sup (f := fun y => reach a C hinf v y) (Finset.mem_Icc.mpr ⟨h1, h2⟩))
            (le_max_right _ _)
        have hmono : cnt a x (reach a C hinf v x) ≤ cnt a x (n0 a N C hfin hinf v) :=
          cnt_mono a x hle
        refine ⟨mem_image_of_cnt_pos a (by omega), by omega⟩
      · exact ⟨himg, hc⟩
  have hdisj : Disjoint (Finset.Icc 1 C) (Sf a N C hfin hinf v) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1
    rw [Sf, Finset.mem_filter] at hx2
    omega
  have hcard_eq : (Sset a v (n0 a N C hfin hinf v)).card
      = C + (Sf a N C hfin hinf v).card := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj, Nat.card_Icc]
    omega
  rw [← hcardS, hcard_eq]

lemma mem_Sf (a : ℕ → ℕ) (N C : ℕ) (hcond : Imo2024P3.Condition a N)
    (hfin : ∀ v, C < v → ∃ M, ∀ n, M ≤ n → a n ≠ v)
    (hinf : ∀ v, 0 < v → v ≤ C → ∀ M, ∃ n, M ≤ n ∧ a n = v)
    {v : ℕ} (hv : Bconst a N C < v) (x : ℕ) :
    x ∈ Sf a N C hfin hinf v ↔ C < x ∧ v ≤ T a C hfin x := by
  obtain ⟨hvC, hvN, hvMax⟩ := lt_of_Bconst hv
  have hNn0 := n0_ge_N a N C hfin hinf v
  have hmfn0 := mfun_le_n0 a N C hfin hinf v
  have hcardS : (Sset a v (n0 a N C hfin hinf v)).card = T a C hfin v := by
    rw [← J a N C hcond v hv (n0 a N C hfin hinf v) hNn0]
    exact cnt_eq_T a C hfin hvC (by omega)
  constructor
  · intro hx
    rw [Sf, Finset.mem_filter] at hx
    obtain ⟨hxS, hxC⟩ := hx
    rw [mem_Sset] at hxS
    exact ⟨hxC, le_trans hxS.2 (cnt_le_T a C hfin hxC _)⟩
  · rintro ⟨hxC, hvTx⟩
    rw [Sf, Finset.mem_filter]
    refine ⟨?_, hxC⟩
    rw [mem_Sset]
    have hn0n1 : n0 a N C hfin hinf v ≤ max (n0 a N C hfin hinf v) (mfun a C hfin x) :=
      le_max_left _ _
    have hn1N : N ≤ max (n0 a N C hfin hinf v) (mfun a C hfin x) :=
      le_trans hNn0 hn0n1
    have hcntx : cnt a x (max (n0 a N C hfin hinf v) (mfun a C hfin x)) = T a C hfin x :=
      cnt_eq_T a C hfin hxC (le_max_right _ _)
    have hxS1 : x ∈ Sset a v (max (n0 a N C hfin hinf v) (mfun a C hfin x)) := by
      rw [mem_Sset]
      exact ⟨mem_image_of_cnt_pos a (by rw [hcntx]; omega), by rw [hcntx]; exact hvTx⟩
    have hcard1 : (Sset a v (max (n0 a N C hfin hinf v) (mfun a C hfin x))).card
        = T a C hfin v := by
      rw [← J a N C hcond v hv _ hn1N]
      exact cnt_eq_T a C hfin hvC (by omega)
    have hEq : Sset a v (n0 a N C hfin hinf v)
        = Sset a v (max (n0 a N C hfin hinf v) (mfun a C hfin x)) :=
      Finset.eq_of_subset_of_card_le (Sset_mono a v hn0n1) (by rw [hcard1, hcardS])
    have : x ∈ Sset a v (n0 a N C hfin hinf v) := by rw [hEq]; exact hxS1
    exact (mem_Sset a v _ x).mp this

end Submission.Obl.large_count

namespace Submission.Obl.large_count

end Submission.Obl.large_count

open Submission.Obl.large_count

theorem Submission.large_count : ∀ (a : ℕ → ℕ) (N C : ℕ), Imo2024P3.Condition a N → (∀ v : ℕ, C < v → ∃ M : ℕ, ∀ n : ℕ, M ≤ n → a n ≠ v) → (∀ v : ℕ, 0 < v → v ≤ C → ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ a n = v) → ∃ V : ℕ, ∀ v : ℕ, V < v → ∃ M : ℕ, (∀ n : ℕ, M ≤ n → a n ≠ v) ∧ (Finset.filter (fun n : ℕ => a n = v) (Finset.range M)).card = C := by
  intro a N C hcond hfin hinf
  by_cases hA : ∃ v, Bconst a N C < v ∧ C < T a C hfin v
  · let m := Nat.find hA
    have hmB : Bconst a N C < m := (Nat.find_spec hA).1
    have hmC : C < T a C hfin m := (Nat.find_spec hA).2
    have hmin : ∀ x, Bconst a N C < x → C < T a C hfin x → m ≤ x := by
      intro x hxB hxC
      by_contra hlt
      push_neg at hlt
      exact Nat.find_min hA hlt ⟨hxB, hxC⟩
    have hmono : ∀ x y : ℕ, Bconst a N C < x → C < T a C hfin x → x ≤ y →
        Bconst a N C < y → C < T a C hfin y → T a C hfin y ≤ T a C hfin x := by
      intro x y hxB hxC hxy hyB hyC
      have hx := T_eq a N C hcond hfin hinf x hxB
      have hy := T_eq a N C hcond hfin hinf y hyB
      rw [hx, hy]
      have hsub : Sf a N C hfin hinf y ⊆ Sf a N C hfin hinf x := by
        intro z hz
        have hz' := (mem_Sf a N C hcond hfin hinf hyB z).mp hz
        exact (mem_Sf a N C hcond hfin hinf hxB z).mpr ⟨hz'.1, le_trans hxy hz'.2⟩
      have := Finset.card_le_card hsub
      omega
    let V := max (max (Bconst a N C) ((Finset.Icc (C + 1) (Bconst a N C)).sup (fun x => T a C hfin x))) (T a C hfin m)
    refine ⟨V, ?_⟩
    intro v hvV
    have hvB : Bconst a N C < v := by
      have h1 : Bconst a N C ≤ V := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    have hVsup : (Finset.Icc (C + 1) (Bconst a N C)).sup (fun x => T a C hfin x) ≤ V :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hVtm : T a C hfin m ≤ V := le_max_right _ _
    have hTvC : T a C hfin v = C := by
      have heq := T_eq a N C hcond hfin hinf v hvB
      have hle : T a C hfin v ≤ C := by
        by_contra hcon
        push_neg at hcon
        have hpos : 0 < (Sf a N C hfin hinf v).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hx' := (mem_Sf a N C hcond hfin hinf hvB x).mp hx
        obtain ⟨hxCx, hvTx⟩ := hx'
        have hxB : Bconst a N C < x := by
          by_contra hxBle
          push_neg at hxBle
          have hmemI : x ∈ Finset.Icc (C + 1) (Bconst a N C) :=
            Finset.mem_Icc.mpr ⟨by omega, hxBle⟩
          have hle := Finset.le_sup (f := fun y => T a C hfin y) hmemI
          omega
        have hCbad : C < T a C hfin x := by omega
        have hmx : m ≤ x := hmin x hxB hCbad
        have hmon := hmono m x hmB hmC hmx hxB hCbad
        omega
      omega
    exact ⟨mfun a C hfin v, mfun_spec a C hfin (lt_of_Bconst hvB).1, hTvC⟩
  · have hno : ∀ v, ¬(Bconst a N C < v ∧ C < T a C hfin v) := fun v h => hA ⟨v, h⟩
    refine ⟨Bconst a N C, ?_⟩
    intro v hv
    have hvB : Bconst a N C < v := hv
    have heq := T_eq a N C hcond hfin hinf v hvB
    have hle : T a C hfin v ≤ C := by
      by_contra hcon
      push_neg at hcon
      exact hno v ⟨hvB, hcon⟩
    have hTvC : T a C hfin v = C := by omega
    exact ⟨mfun a C hfin v, mfun_spec a C hfin (lt_of_Bconst hvB).1, hTvC⟩
