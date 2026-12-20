import Mathlib
import ChallengeDeps
import Submission.Obl.rank_periodic
set_option linter.unusedVariables false

/-!
# `Submission.periodic_parity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.periodic_parity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/periodic_parity/`
belong to this obligation.
-/

namespace Submission.Obl.periodic_parity

open Imo2024P3

/-- Number of occurrences of `v` among `a 0, ..., a (n-1)`. -/
def cnt (a : ℕ → ℕ) (v n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => a i = v)).card

@[simp]
lemma cnt_zero (a : ℕ → ℕ) (v : ℕ) : cnt a v 0 = 0 := by
  simp [cnt]

lemma cnt_succ (a : ℕ → ℕ) (v n : ℕ) :
    cnt a v (n + 1) = cnt a v n + if a n = v then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : a n = v
  · simp [h]
  · simp [h]

lemma cnt_mono (a : ℕ → ℕ) (v : ℕ) : Monotone (cnt a v) := by
  intro n m hnm
  unfold cnt
  exact Finset.card_le_card
    (Finset.filter_subset_filter (fun i => a i = v) (Finset.range_mono hnm))

lemma cnt_le (a : ℕ → ℕ) (v n : ℕ) : cnt a v n ≤ n := by
  unfold cnt
  calc ((Finset.range n).filter (fun i => a i = v)).card ≤ (Finset.range n).card :=
        Finset.card_filter_le _ _
    _ = n := Finset.card_range n

lemma cnt_succ_of_eq {a : ℕ → ℕ} {v n : ℕ} (h : a n = v) :
    cnt a v (n + 1) = cnt a v n + 1 := by
  rw [cnt_succ, if_pos h]

/-- If `a (m-1) = v` and `n < m` then `cnt v` strictly grows between `n` and `m`. -/
lemma cnt_strict {a : ℕ → ℕ} {v n m : ℕ} (hnm : n < m) (h : a (m - 1) = v) :
    cnt a v n < cnt a v m := by
  have hm1 : 1 ≤ m := by omega
  have h1 : cnt a v m = cnt a v (m - 1) + 1 := by
    rw [← Nat.sub_add_cancel hm1]
    exact cnt_succ_of_eq h
  have h2 : cnt a v n ≤ cnt a v (m - 1) := cnt_mono a v (by omega)
  omega

/-- The recurrence of `Condition`, in terms of `cnt`. -/
lemma cond_step {a : ℕ → ℕ} {N : ℕ} (h : Condition a N) {n : ℕ} (hn : N < n) :
    a n = cnt a (a (n - 1)) n := by
  have := h.2 n hn
  simpa [cnt] using this

/-- Infinitely many occurrences give arbitrarily large counts. -/
lemma exists_cnt_ge (a : ℕ → ℕ) (v : ℕ) (hinf : ∀ M, ∃ n, M ≤ n ∧ a n = v) :
    ∀ K, ∃ m, K ≤ cnt a v m := by
  intro K
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn, han⟩ := hinf (m + 1)
    refine ⟨n + 1, ?_⟩
    have h1 : cnt a v (n + 1) = cnt a v n + 1 := cnt_succ_of_eq han
    have h2 : cnt a v m ≤ cnt a v n := cnt_mono a v (by omega)
    omega

/-- If `j` occurs at least `k ≥ 1` times before time `t`, then the `k`-th occurrence
of `j` is at some index `q < t`, with `a q = j` and `cnt j (q+1) = k`. -/
lemma exists_kth_occ {a : ℕ → ℕ} {j k t : ℕ} (hk : 0 < k) (ht : k ≤ cnt a j t) :
    ∃ q, q < t ∧ a q = j ∧ cnt a j (q + 1) = k := by
  have ht1 : 1 ≤ t := by
    have := cnt_le a j t
    omega
  have hex : ∃ q, k ≤ cnt a j (q + 1) := by
    refine ⟨t - 1, ?_⟩
    rw [Nat.sub_add_cancel ht1]
    exact ht
  set q := Nat.find hex with hqdef
  have hqspec : k ≤ cnt a j (q + 1) := Nat.find_spec hex
  have hqmin : ∀ q' < q, ¬ k ≤ cnt a j (q' + 1) := fun q' hq' => Nat.find_min hex hq'
  have hqle : q ≤ t - 1 := Nat.find_min' hex (by rw [Nat.sub_add_cancel ht1]; exact ht)
  have hqlt : q < t := by omega
  have haq : a q = j := by
    by_contra hne
    have hq1 : cnt a j (q + 1) = cnt a j q := by
      simp [cnt_succ, hne]
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · rw [hq0] at hq1 hqspec
      simp at hq1 hqspec
      omega
    · have h := hqmin (q - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h
      rw [hq1] at hqspec
      exact h hqspec
  have hqcnt : cnt a j (q + 1) = k := by
    have hq1 : cnt a j (q + 1) = cnt a j q + 1 := cnt_succ_of_eq haq
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · rw [hq0] at hq1 hqspec ⊢
      simp only [cnt_zero, Nat.zero_add] at hq1 hqspec ⊢
      omega
    · have hlt : cnt a j q < k := by
        have h := hqmin (q - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h
        exact Nat.lt_of_not_le h
      omega
  exact ⟨q, hqlt, haq, hqcnt⟩

lemma card_filter_range_succ (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((Finset.range (n + 1)).filter p).card =
      ((Finset.range n).filter p).card + (if p n then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : p n
  · simp [h]
  · simp [h]

/-- During the alternating phase, for a small value `v ≤ C`, the count up to time
`T2 + 2m + 1` equals the count up to time `T2` plus the number of even offsets `≤ m`
carrying `v`. -/
lemma cnt_odd_eq (a : ℕ → ℕ) {C T2 : ℕ}
    (hodd : ∀ m, C < a (T2 + 2 * m + 1)) {v : ℕ} (hv : v ≤ C) :
    ∀ m, cnt a v (T2 + 2 * m + 1) =
      cnt a v T2 + ((Finset.range (m + 1)).filter (fun i => a (T2 + 2 * i) = v)).card := by
  intro m
  induction m with
  | zero =>
    have h1 : T2 + 2 * 0 + 1 = T2 + 1 := by omega
    rw [h1, cnt_succ]
    rw [card_filter_range_succ (fun i => a (T2 + 2 * i) = v) 0]
    simp
  | succ m ih =>
    have e1 : T2 + 2 * (m + 1) + 1 = (T2 + 2 * m + 1) + 1 + 1 := by omega
    rw [e1, cnt_succ, cnt_succ]
    rw [ih]
    rw [card_filter_range_succ (fun i => a (T2 + 2 * i) = v) (m + 1)]
    have hzero : (if a (T2 + 2 * m + 1) = v then 1 else 0) = 0 := by
      rw [if_neg]
      have := hodd m
      omega
    rw [hzero]
    have hidx : T2 + 2 * m + 2 = T2 + 2 * (m + 1) := by omega
    rw [hidx]
    omega

/-- Core counting identity.  `k > C` exceeds all values occurring up to time `T`, and
`T` is the start of the alternating phase.  Then the number of occurrences of `k` up to
the "large time" `T + 2m + 1` equals the number of small values `j ∈ {1,...,C}` whose
count up to time `T + 2m + 1` is at least `k`. -/
lemma card_occ_eq {a : ℕ → ℕ} {N C T k : ℕ}
    (hcond : Condition a N)
    (hTN : N < T)
    (halt : ∀ n, T ≤ n → ((a n ≤ C ∧ C < a (n + 1)) ∨ (C < a n ∧ a (n + 1) ≤ C)))
    (hCk : C < k)
    (hIk : ∀ i, i ≤ T → a i < k)
    (hNk : N + 1 < k)
    (m : ℕ) :
    cnt a k (T + 2 * m + 1 + 1) =
      ((Finset.Icc 1 C).filter (fun j => k ≤ cnt a j (T + 2 * m + 1))).card := by
  unfold cnt
  refine Finset.card_nbij (fun s => a (s - 1)) ?_ ?_ ?_
  · -- the map sends occurrences of `k` to small values
    intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hst, hask⟩ := hs
    have hsT : T < s := by
      by_contra h
      have h1 : a s < k := hIk s (by omega)
      omega
    have hNs : N < s := by omega
    have hcnt : cnt a (a (s - 1)) s = k := by
      have h := cond_step hcond hNs
      omega
    have h1 : 1 ≤ a (s - 1) := hcond.1 (s - 1)
    have h2 : a (s - 1) ≤ C := by
      have halt' := halt (s - 1) (by omega)
      rw [show s - 1 + 1 = s from by omega] at halt'
      rcases halt' with ⟨h2, _⟩ | ⟨_, h2⟩
      · exact h2
      · omega
    have h3 : k ≤ cnt a (a (s - 1)) (T + 2 * m + 1) := by
      have h4 : cnt a (a (s - 1)) s ≤ cnt a (a (s - 1)) (T + 2 * m + 1) :=
        cnt_mono a _ (by omega)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩
  · -- the map is injective
    intro s1 hs1 s2 hs2 heq
    change a (s1 - 1) = a (s2 - 1) at heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs1 hs2
    obtain ⟨hs1t, has1⟩ := hs1
    obtain ⟨hs2t, has2⟩ := hs2
    have hsT1 : T < s1 := by
      by_contra h
      have h1 : a s1 < k := hIk s1 (by omega)
      omega
    have hsT2 : T < s2 := by
      by_contra h
      have h1 : a s2 < k := hIk s2 (by omega)
      omega
    rcases lt_trichotomy s1 s2 with hlt | heq' | hgt
    · exfalso
      have h1 : cnt a (a (s1 - 1)) s1 = k := by
        have h := cond_step hcond (by omega : N < s1)
        omega
      have h2 : cnt a (a (s1 - 1)) s2 = k := by
        have h := cond_step hcond (by omega : N < s2)
        rw [← heq] at h
        omega
      have h3 : cnt a (a (s1 - 1)) s1 < cnt a (a (s1 - 1)) s2 :=
        cnt_strict hlt heq.symm
      omega
    · exact heq'
    · exfalso
      have h1 : cnt a (a (s2 - 1)) s2 = k := by
        have h := cond_step hcond (by omega : N < s2)
        omega
      have h2 : cnt a (a (s2 - 1)) s1 = k := by
        have h := cond_step hcond (by omega : N < s1)
        rw [heq] at h
        omega
      have h3 : cnt a (a (s2 - 1)) s2 < cnt a (a (s2 - 1)) s1 :=
        cnt_strict hgt heq
      omega
  · -- the map is surjective
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter] at hj
    obtain ⟨hjIcc, hjk⟩ := hj
    obtain ⟨hj1, hjC⟩ := Finset.mem_Icc.mp hjIcc
    have hkpos : 0 < k := by omega
    obtain ⟨q, hqt, haq, hqcnt⟩ := exists_kth_occ hkpos hjk
    have hqN : N < q := by
      by_contra h
      have h1 := cnt_le a j (q + 1)
      omega
    have haq1 : a (q + 1) = k := by
      have h := cond_step hcond (by omega : N < q + 1)
      rw [show q + 1 - 1 = q from by omega] at h
      rw [haq] at h
      omega
    refine ⟨q + 1, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, haq1⟩
    · show a (q + 1 - 1) = j
      rw [show q + 1 - 1 = q from by omega]
      exact haq

/-- An eventually periodic sequence of even offsets of `b` gives eventual periodicity
of the even subsequence. -/
lemma eventuallyPeriodic_shift_even {b : ℕ → ℕ} {c k0 : ℕ} (hc : c = 2 * k0)
    (h : EventuallyPeriodic (fun m => b (c + 2 * m))) :
    EventuallyPeriodic (fun i => b (2 * i)) := by
  obtain ⟨p, M, hp, hM⟩ := h
  refine ⟨p, k0 + M, hp, fun i hi => ?_⟩
  have hm : M ≤ i - k0 := by omega
  have h1 : b (2 * (i + p)) = b (c + 2 * (i - k0 + p)) := by
    rw [hc]
    congr 1
    omega
  have h2 : b (c + 2 * (i - k0 + p)) = b (c + 2 * (i - k0)) := hM _ hm
  have h3 : b (c + 2 * (i - k0)) = b (2 * i) := by
    rw [hc]
    congr 1
    omega
  exact h1.trans (h2.trans h3)

/-- An eventually periodic sequence of odd offsets of `b` gives eventual periodicity
of the odd subsequence. -/
lemma eventuallyPeriodic_shift_odd {b : ℕ → ℕ} {c k0 : ℕ} (hc : c = 2 * k0 + 1)
    (h : EventuallyPeriodic (fun m => b (c + 2 * m))) :
    EventuallyPeriodic (fun i => b (2 * i + 1)) := by
  obtain ⟨p, M, hp, hM⟩ := h
  refine ⟨p, k0 + M, hp, fun i hi => ?_⟩
  have hm : M ≤ i - k0 := by omega
  have h1 : b (2 * (i + p) + 1) = b (c + 2 * (i - k0 + p)) := by
    rw [hc]
    congr 1
    omega
  have h2 : b (c + 2 * (i - k0 + p)) = b (c + 2 * (i - k0)) := hM _ hm
  have h3 : b (c + 2 * (i - k0)) = b (2 * i + 1) := by
    rw [hc]
    congr 1
    omega
  exact h1.trans (h2.trans h3)

end Submission.Obl.periodic_parity

open Submission.Obl.periodic_parity Imo2024P3

theorem Submission.periodic_parity : ∀ (a : ℕ → ℕ) (N C : ℕ), Imo2024P3.Condition a N → (∀ v : ℕ, 0 < v → v ≤ C → ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ a n = v) → (∃ T : ℕ, ∀ n : ℕ, T ≤ n → ((a n ≤ C ∧ C < a (n + 1)) ∨ (C < a n ∧ a (n + 1) ≤ C))) → (Imo2024P3.EventuallyPeriodic (fun i : ℕ => a (2 * i)) ∨ Imo2024P3.EventuallyPeriodic (fun i : ℕ => a (2 * i + 1))) := by
  intro a N C hcond hinf halt
  have hpos : ∀ i, 0 < a i := hcond.1
  rcases Nat.eq_zero_or_pos C with hC0 | hCpos
  · -- `C = 0`: the alternation hypothesis is contradictory
    subst C
    obtain ⟨T, hT⟩ := halt
    rcases hT T le_rfl with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 (not_le.mpr (hpos T))
    · exact absurd h2 (not_le.mpr (hpos (T + 1)))
  -- choose an alternation start `T` beyond `N` with `a T ≤ C`
  obtain ⟨T0, hT0⟩ := halt
  set T1 := max T0 (N + 1) with hT1def
  have hT1N : N < T1 := by
    have h := le_max_right T0 (N + 1)
    omega
  have hT1alt : ∀ n, T1 ≤ n → ((a n ≤ C ∧ C < a (n + 1)) ∨ (C < a n ∧ a (n + 1) ≤ C)) :=
    fun n hn => hT0 n (le_trans (le_max_left _ _) hn)
  have hmain : ∃ T, N < T ∧
      (∀ n, T ≤ n → ((a n ≤ C ∧ C < a (n + 1)) ∨ (C < a n ∧ a (n + 1) ≤ C))) ∧ a T ≤ C := by
    rcases le_or_gt (a T1) C with hle | hgt
    · exact ⟨T1, hT1N, hT1alt, hle⟩
    · refine ⟨T1 + 1, by omega, ?_, ?_⟩
      · exact fun n hn => hT1alt n (by omega)
      · rcases hT1alt T1 le_rfl with ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact h2
  obtain ⟨T, hTN, hTalt, haT⟩ := hmain
  -- the two sequences of values on the two sides of `C`
  have hsmall : ∀ n, T ≤ n → a n ≤ C → C < a (n + 1) := by
    intro n hn hle
    rcases hTalt n hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · omega
  have hlarge : ∀ n, T ≤ n → C < a n → a (n + 1) ≤ C := by
    intro n hn hlt
    rcases hTalt n hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · exact h2
  have hwle : ∀ m, a (T + 2 * m) ≤ C := by
    intro m
    induction m with
    | zero => simpa using haT
    | succ m ih =>
      have h1 : C < a (T + 2 * m + 1) := hsmall (T + 2 * m) (by omega) ih
      have h2 : a (T + 2 * m + 2) ≤ C := hlarge (T + 2 * m + 1) (by omega) h1
      rwa [show T + 2 * (m + 1) = T + 2 * m + 2 from by omega]
  have hvl : ∀ m, C < a (T + 2 * m + 1) := fun m =>
    hsmall (T + 2 * m) (by omega) (hwle m)
  -- a bound on early values and on `N`
  set B : ℕ := N + 1 + (Finset.range (T + 1)).sum a with hBdef
  have hBa : ∀ i, i ≤ T → a i ≤ B := by
    intro i hi
    have hmem : i ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
    have h1 : a i ≤ (Finset.range (T + 1)).sum a :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) hmem
    have h2 : (Finset.range (T + 1)).sum a ≤ B := by
      simp only [hBdef]
      omega
    omega
  have hBN : N + 1 ≤ B := by
    simp only [hBdef]
    omega
  -- choose a starting time at which all small values have huge counts
  have hchoose : ∀ j : ℕ, ∃ m : ℕ, j ∈ Finset.Icc 1 C → B + 1 ≤ cnt a j m := by
    intro j
    by_cases hj : j ∈ Finset.Icc 1 C
    · obtain ⟨hj1, hjC⟩ := Finset.mem_Icc.mp hj
      have hjpos : 0 < j := by omega
      obtain ⟨m, hm⟩ := exists_cnt_ge a j (hinf j hjpos hjC) (B + 1)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose mj hmj using hchoose
  set M0 : ℕ := (Finset.Icc 1 C).sum mj with hM0def
  have hmj_le : ∀ j ∈ Finset.Icc 1 C, mj j ≤ M0 := by
    intro j hj
    have h := Finset.single_le_sum (s := Finset.Icc 1 C) (f := mj)
      (fun i _ => Nat.zero_le _) hj
    simpa [hM0def] using h
  set M : ℕ := M0 + 1 with hMdef
  set T2 : ℕ := T + 2 * M with hT2def
  have hT2_ge : ∀ j ∈ Finset.Icc 1 C, mj j ≤ T2 := by
    intro j hj
    have := hmj_le j hj
    simp only [hT2def, hMdef]
    omega
  have hcbig : ∀ j ∈ Finset.Icc 1 C, B < cnt a j T2 := by
    intro j hj
    have h1 : B + 1 ≤ cnt a j (mj j) := hmj j hj
    have h2 : cnt a j (mj j) ≤ cnt a j T2 := cnt_mono a j (hT2_ge j hj)
    omega
  have hT2N : N < T2 := by
    simp only [hT2def]
    omega
  have hTalt2 : ∀ n, T2 ≤ n →
      ((a n ≤ C ∧ C < a (n + 1)) ∨ (C < a n ∧ a (n + 1) ≤ C)) :=
    fun n hn => hTalt n (by omega)
  have hodd2 : ∀ m, C < a (T2 + 2 * m + 1) := by
    intro m
    have h := hvl (M + m)
    rw [show T + 2 * (M + m) + 1 = T2 + 2 * m + 1 from by
      simp only [hT2def]; omega] at h
    exact h
  -- the rank dynamics on the small values
  set c : ℕ → ℕ := fun j => cnt a j T2 with hcdef
  set w : ℕ → ℕ := fun m => a (T2 + 2 * m) with hwdef
  have hw_pos : ∀ m, 0 < w m := fun m => hpos _
  have hw_le : ∀ m, w m ≤ C := by
    intro m
    have h : w m = a (T + 2 * (M + m)) := by
      simp only [hwdef]
      congr 1
      omega
    rw [h]
    exact hwle (M + m)
  have hrank : ∀ m, w (m + 1) = ((Finset.Icc 1 C).filter (fun j =>
      (Finset.filter (fun i => w i = w m) (Finset.range (m + 1))).card + c (w m) ≤
      (Finset.filter (fun i => w i = j) (Finset.range (m + 1))).card + c j)).card := by
    intro m
    have hcw : cnt a (w m) (T2 + 2 * m + 1) =
        c (w m) + ((Finset.range (m + 1)).filter (fun i => w i = w m)).card := by
      have h := cnt_odd_eq a hodd2 (v := w m) (hw_le m) m
      simpa [hwdef, hcdef] using h
    have hcj : ∀ j, j ≤ C → cnt a j (T2 + 2 * m + 1) =
        c j + ((Finset.range (m + 1)).filter (fun i => w i = j)).card := by
      intro j hj
      have h := cnt_odd_eq a hodd2 (v := j) hj m
      simpa [hwdef, hcdef] using h
    set k : ℕ := a (T2 + 2 * m + 1) with hkdef
    have hk_eq : k = c (w m) +
        ((Finset.range (m + 1)).filter (fun i => w i = w m)).card := by
      have h := cond_step hcond (n := T2 + 2 * m + 1) (by omega)
      rw [show T2 + 2 * m + 1 - 1 = T2 + 2 * m from by omega] at h
      rw [← hkdef] at h
      have hw : w m = a (T2 + 2 * m) := rfl
      rw [← hw] at h
      rw [h]
      simpa [hwdef] using hcw
    have hCk : C < k := by
      have h := hvl (M + m)
      rw [show T + 2 * (M + m) + 1 = T2 + 2 * m + 1 from by
        simp only [hT2def]; omega] at h
      rw [← hkdef] at h
      exact h
    have hIk : ∀ i, i ≤ T → a i < k := by
      intro i hi
      have h1 : a i ≤ B := hBa i hi
      have h2 : B < c (w m) :=
        hcbig (w m) (Finset.mem_Icc.mpr ⟨hw_pos m, hw_le m⟩)
      have h3 : c (w m) ≤ k := by omega
      omega
    have hNk : N + 1 < k := by
      have h2 : B < c (w m) :=
        hcbig (w m) (Finset.mem_Icc.mpr ⟨hw_pos m, hw_le m⟩)
      have h3 : c (w m) ≤ k := by omega
      omega
    have hbij := card_occ_eq hcond hTN hTalt hCk hIk hNk (M + m)
    have hbij' : cnt a k (T2 + 2 * m + 2) =
        ((Finset.Icc 1 C).filter (fun j => k ≤ cnt a j (T2 + 2 * m + 1))).card := by
      rw [show T + 2 * (M + m) + 1 + 1 = T2 + 2 * m + 2 from by
            simp only [hT2def]; omega,
          show T + 2 * (M + m) + 1 = T2 + 2 * m + 1 from by
            simp only [hT2def]; omega] at hbij
      exact hbij
    have hL : w (m + 1) = cnt a k (T2 + 2 * m + 2) := by
      have h := cond_step hcond (n := T2 + 2 * m + 2) (by omega)
      rw [show T2 + 2 * m + 2 - 1 = T2 + 2 * m + 1 from by omega] at h
      rw [← hkdef] at h
      have hw1 : w (m + 1) = a (T2 + 2 * m + 2) := by
        simp only [hwdef]
        congr 1
      rw [hw1]
      exact h
    have hfilt : ((Finset.Icc 1 C).filter (fun j => k ≤ cnt a j (T2 + 2 * m + 1))) =
        ((Finset.Icc 1 C).filter (fun j =>
          (Finset.filter (fun i => w i = w m) (Finset.range (m + 1))).card + c (w m) ≤
          (Finset.filter (fun i => w i = j) (Finset.range (m + 1))).card + c j)) := by
      refine Finset.filter_congr ?_
      intro j hj
      have hjC : j ≤ C := (Finset.mem_Icc.mp hj).2
      have h1 := hcj j hjC
      constructor <;> intro h <;> omega
    rw [hL, hbij', hfilt]
  have hrp : Imo2024P3.EventuallyPeriodic w :=
    Submission.rank_periodic C c w hCpos (fun m => ⟨hw_pos m, hw_le m⟩) hrank
  -- read off the parity subsequence
  have hrp' : Imo2024P3.EventuallyPeriodic (fun m => a (T2 + 2 * m)) := hrp
  obtain ⟨k0, hk0 | hk0⟩ := Nat.even_or_odd' T2
  · left
    exact eventuallyPeriodic_shift_even hk0 hrp'
  · right
    exact eventuallyPeriodic_shift_odd hk0 hrp'
