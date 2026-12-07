import Mathlib

open Topology Filter Nat

abbrev putnam_2014_b1_solution : Set ℕ :=
  {n : ℕ | n > 0 ∧ ¬∃ a ∈ Nat.digits 10 n, a = 0}
-- {n : ℕ | n > 0 ∧ ¬∃ a ∈ digits 10 n, a = 0}

private def putnam2014B1Valid (N : ℕ) (d : List ℕ) : Prop :=
  N = Nat.ofDigits 10 d ∧ d.getLastI ≠ 0 ∧ ∀ a ∈ d, a ∈ Finset.range 11

private lemma putnam2014B1_sum_eq_ofDigits (b : ℕ) (d : List ℕ) :
    (∑ i : Fin d.length, d.get i * b ^ i.1) = Nat.ofDigits b d := by
  rw [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.sum_ofFn]

private lemma putnam2014B1_digits_getLastI_ne_zero {N : ℕ} (hN : 0 < N) :
    (Nat.digits 10 N).getLastI ≠ 0 := by
  have hne : Nat.digits 10 N ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hN)
  have hlast : (Nat.digits 10 N).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hN)
  rw [List.getLastI_eq_getLast?_getD, List.getLast?_eq_some_getLast hne]
  simpa using hlast

private lemma putnam2014B1_tail_getLastI_ne_zero {a b : ℕ} {tl : List ℕ}
    (h : (a :: b :: tl).getLastI ≠ 0) : (b :: tl).getLastI ≠ 0 := by
  simpa [List.getLastI_eq_getLast?_getD, List.getLast?_cons] using h

private lemma putnam2014B1_cons_getLastI_ne_zero {a b : ℕ} {tl : List ℕ}
    (h : (b :: tl).getLastI ≠ 0) : (a :: b :: tl).getLastI ≠ 0 := by
  simpa [List.getLastI_eq_getLast?_getD, List.getLast?_cons] using h

private lemma putnam2014B1_ofDigits_pos_of_getLastI_ne_zero :
    ∀ d : List ℕ, d.getLastI ≠ 0 → 0 < Nat.ofDigits 10 d
  | [], h => by
      simp [List.getLastI_eq_getLast?_getD] at h
  | [a], h => by
      have ha : a ≠ 0 := by
        simpa [List.getLastI_eq_getLast?_getD, List.getLast?_cons] using h
      simpa [Nat.ofDigits_cons] using Nat.pos_of_ne_zero ha
  | a :: b :: tl, h => by
      have htail : (b :: tl).getLastI ≠ 0 :=
        putnam2014B1_tail_getLastI_ne_zero h
      have ih := putnam2014B1_ofDigits_pos_of_getLastI_ne_zero (b :: tl) htail
      rw [Nat.ofDigits_cons]
      nlinarith

private lemma putnam2014B1_standard_valid {N : ℕ} (hN : 0 < N) :
    putnam2014B1Valid N (Nat.digits 10 N) := by
  refine ⟨?_, putnam2014B1_digits_getLastI_ne_zero hN, ?_⟩
  · rw [Nat.ofDigits_digits]
  · intro a ha
    exact Finset.mem_range.mpr <|
      lt_trans (Nat.digits_lt_base (by norm_num) ha) (by norm_num)

private lemma putnam2014B1_digits_unique_of_no_zero :
    ∀ d : List ℕ, ∀ N : ℕ, N = Nat.ofDigits 10 d → d.getLastI ≠ 0 →
      (∀ a ∈ d, a ∈ Finset.range 11) →
      (∀ a ∈ Nat.digits 10 N, a ≠ 0) → d = Nat.digits 10 N
  | [], _N, _hval, hlast, _hd, _hno => by
      simp [List.getLastI_eq_getLast?_getD] at hlast
  | [a], N, hval, hlast, hd, hno => by
      have ha_mem : a ∈ Finset.range 11 := hd a (by simp)
      have ha_le10 : a ≤ 10 :=
        Nat.le_of_lt_succ (by simpa [Finset.mem_range] using ha_mem)
      have ha_ne0 : a ≠ 0 := by
        simpa [List.getLastI_eq_getLast?_getD, List.getLast?_cons] using hlast
      have hN_eq : N = a := by
        simpa [Nat.ofDigits_cons] using hval
      have ha_ne10 : a ≠ 10 := by
        intro ha10
        have hzero_mem : 0 ∈ Nat.digits 10 N := by
          rw [hN_eq, ha10]
          norm_num [Nat.digits_of_two_le_of_pos]
        exact hno 0 hzero_mem rfl
      have ha_lt10 : a < 10 := lt_of_le_of_ne ha_le10 ha_ne10
      rw [hN_eq]
      have hapos : 0 < a := Nat.pos_of_ne_zero ha_ne0
      simpa [Nat.mod_eq_of_lt ha_lt10, Nat.div_eq_of_lt ha_lt10]
        using (Nat.digits_of_two_le_of_pos (b := 10) (n := a) (by norm_num) hapos).symm
  | a :: b :: tl, N, hval, hlast, hd, hno => by
      let tail : List ℕ := b :: tl
      have htailLast : tail.getLastI ≠ 0 :=
        putnam2014B1_tail_getLastI_ne_zero hlast
      have htailPos : 0 < Nat.ofDigits 10 tail :=
        putnam2014B1_ofDigits_pos_of_getLastI_ne_zero tail htailLast
      have hNpos : 0 < N := by
        rw [hval, Nat.ofDigits_cons]
        nlinarith
      have ha_mem : a ∈ Finset.range 11 := hd a (by simp)
      have ha_le10 : a ≤ 10 :=
        Nat.le_of_lt_succ (by simpa [Finset.mem_range] using ha_mem)
      have ha_ne10 : a ≠ 10 := by
        intro ha10
        have hmod0 : N % 10 = 0 := by
          rw [hval, Nat.ofDigits_cons, ha10, Nat.add_mul_mod_self_left]
        have hzero_mem : 0 ∈ Nat.digits 10 N := by
          rw [Nat.digits_of_two_le_of_pos (by norm_num) hNpos, hmod0]
          simp
        exact hno 0 hzero_mem rfl
      have ha_lt10 : a < 10 := lt_of_le_of_ne ha_le10 ha_ne10
      have hmod : N % 10 = a := by
        rw [hval, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt10]
      have hdiv : N / 10 = Nat.ofDigits 10 tail := by
        rw [hval, Nat.ofDigits_cons, Nat.add_mul_div_left _ _ (by norm_num),
          Nat.div_eq_of_lt ha_lt10]
        simp [tail]
      have htailDigits : ∀ x ∈ tail, x ∈ Finset.range 11 := by
        intro x hx
        exact hd x (by simp [tail, hx])
      have hno_tail : ∀ x ∈ Nat.digits 10 (N / 10), x ≠ 0 := by
        intro x hx hzero
        have hxN : x ∈ Nat.digits 10 N := by
          rw [Nat.digits_of_two_le_of_pos (by norm_num) hNpos]
          simp [hx]
        exact hno x hxN hzero
      have ih :=
        putnam2014B1_digits_unique_of_no_zero tail (N / 10) hdiv htailLast
          htailDigits hno_tail
      rw [Nat.digits_of_two_le_of_pos (by norm_num) hNpos, hmod]
      simp [tail, ih]

private lemma putnam2014B1_existsUnique_valid_of_no_zero {N : ℕ} (hN : 0 < N)
    (hno : ∀ a ∈ Nat.digits 10 N, a ≠ 0) :
    ∃! d : List ℕ, putnam2014B1Valid N d := by
  refine ⟨Nat.digits 10 N, putnam2014B1_standard_valid hN, ?_⟩
  intro d hd
  exact putnam2014B1_digits_unique_of_no_zero d N hd.1 hd.2.1 hd.2.2 hno

private lemma putnam2014B1_valid_cons {N r M : ℕ} {e : List ℕ}
    (hN : N = r + 10 * M) (hr : r ∈ Finset.range 11)
    (he : putnam2014B1Valid M e) : putnam2014B1Valid N (r :: e) := by
  rcases he with ⟨hval, hlast, hdigits⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hN, Nat.ofDigits_cons, hval]
  · cases e with
    | nil =>
        simp [List.getLastI_eq_getLast?_getD] at hlast
    | cons b tl =>
        exact putnam2014B1_cons_getLastI_ne_zero hlast
  · intro a ha
    simp at ha
    rcases ha with rfl | ha
    · exact hr
    · exact hdigits a ha

private lemma putnam2014B1_alt_getLastI_ne_zero (M : ℕ) :
    (10 :: Nat.digits 10 M).getLastI ≠ 0 := by
  by_cases hzero : M = 0
  · simp [hzero, Nat.digits_zero, List.getLastI_eq_getLast?_getD, List.getLast?_cons]
  · have hne : Nat.digits 10 M ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hzero
    have hlast : (Nat.digits 10 M).getLast hne ≠ 0 :=
      Nat.getLast_digit_ne_zero 10 hzero
    rw [List.getLastI_eq_getLast?_getD, List.getLast?_cons,
      List.getLast?_eq_some_getLast hne]
    simpa using hlast

private lemma putnam2014B1_valid_alt_of_zero_mod {N : ℕ} (hNpos : 0 < N)
    (hr0 : N % 10 = 0) :
    putnam2014B1Valid N (10 :: Nat.digits 10 (N / 10 - 1)) := by
  have hN_eq : N = 10 * (N / 10) := by
    have h := Nat.mod_add_div N 10
    rw [hr0, zero_add] at h
    exact h.symm
  have hMpos : 0 < N / 10 := by
    have hMne : N / 10 ≠ 0 := by
      intro hM
      rw [hM, mul_zero] at hN_eq
      omega
    exact Nat.pos_of_ne_zero hMne
  refine ⟨?_, putnam2014B1_alt_getLastI_ne_zero (N / 10 - 1), ?_⟩
  · rw [hN_eq, Nat.ofDigits_cons, Nat.ofDigits_digits]
    omega
  · intro a ha
    simp at ha
    rcases ha with rfl | ha
    · simp
    · exact Finset.mem_range.mpr <|
        lt_trans (Nat.digits_lt_base (by norm_num) ha) (by norm_num)

private lemma putnam2014B1_alt_ne_digits_of_zero_mod {N : ℕ} (hNpos : 0 < N)
    (hr0 : N % 10 = 0) :
    10 :: Nat.digits 10 (N / 10 - 1) ≠ Nat.digits 10 N := by
  intro heq
  have hhead := congrArg List.head? heq
  rw [Nat.digits_of_two_le_of_pos (b := 10) (n := N) (by norm_num) hNpos,
    hr0] at hhead
  simp at hhead

private lemma putnam2014B1_no_zero_digits_of_unique_valid :
    ∀ N : ℕ, 0 < N → (∃! d : List ℕ, putnam2014B1Valid N d) →
      ∀ a ∈ Nat.digits 10 N, a ≠ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro hNpos huniq x hx hxzero
      by_cases hr0 : N % 10 = 0
      · have hstd : putnam2014B1Valid N (Nat.digits 10 N) :=
          putnam2014B1_standard_valid hNpos
        have halt : putnam2014B1Valid N (10 :: Nat.digits 10 (N / 10 - 1)) :=
          putnam2014B1_valid_alt_of_zero_mod hNpos hr0
        have heq := ExistsUnique.unique huniq halt hstd
        exact putnam2014B1_alt_ne_digits_of_zero_mod hNpos hr0 heq
      · let M : ℕ := N / 10
        have hdigits : Nat.digits 10 N = N % 10 :: Nat.digits 10 M := by
          exact Nat.digits_of_two_le_of_pos (b := 10) (n := N) (by norm_num) hNpos
        rw [hdigits] at hx
        simp at hx
        rcases hx with hxhead | hxtail
        · have : N % 10 = 0 := by rw [← hxhead, hxzero]
          exact hr0 this
        · by_cases hMpos : 0 < M
          · have hMlt : M < N := by
              exact Nat.div_lt_self hNpos (by norm_num)
            have huniqM : ∃! e : List ℕ, putnam2014B1Valid M e := by
              refine ⟨Nat.digits 10 M, putnam2014B1_standard_valid hMpos, ?_⟩
              intro e he
              have hdecomp : N = N % 10 + 10 * M := by
                exact (Nat.mod_add_div N 10).symm
              have hrange : N % 10 ∈ Finset.range 11 := by
                exact Finset.mem_range.mpr <|
                  lt_trans (Nat.mod_lt N (by norm_num)) (by norm_num)
              have hvalid_eN : putnam2014B1Valid N (N % 10 :: e) :=
                putnam2014B1_valid_cons hdecomp hrange he
              have hvalid_stdN : putnam2014B1Valid N (N % 10 :: Nat.digits 10 M) :=
                putnam2014B1_valid_cons hdecomp hrange
                  (putnam2014B1_standard_valid hMpos)
              have hcons := ExistsUnique.unique huniq hvalid_eN hvalid_stdN
              exact (List.cons.inj hcons).2
            exact ih M hMlt hMpos huniqM x hxtail hxzero
          · have hMzero : M = 0 := Nat.eq_zero_of_not_pos hMpos
            rw [hMzero, Nat.digits_zero] at hxtail
            simp at hxtail
/--
A \emph{base $10$ over-expansion} of a positive integer $N$ is an expression of the form
\[
N = d_k 10^k + d_{k-1} 10^{k-1} + \cdots + d_0 10^0
\]
with $d_k \neq 0$ and $d_i \in \{0,1,2,\dots,10\}$ for all $i$. For instance, the integer $N = 10$ has two base $10$ over-expansions: $10 = 10 \cdot 10^0$ and the usual base $10$ expansion $10 = 1 \cdot 10^1 + 0 \cdot 10^0$. Which positive integers have a unique base $10$ over-expansion?
-/
theorem putnam_2014_b1
(overexpansion : ℕ → List ℕ → Prop)
(hoverexpansion : overexpansion = fun N d ↦ N = ∑ i : Fin d.length, (d.get i) * 10 ^ i.1 ∧ d.getLastI ≠ 0 ∧ ∀ a ∈ d, a ∈ Finset.range 11)
(S : Set ℕ)
(hS : ∀ N : ℕ, N ∈ S ↔ N > 0 ∧ ∃! d : List ℕ, overexpansion N d)
: (S = putnam_2014_b1_solution) :=
by
  classical
  have hover_valid : ∀ N d, overexpansion N d ↔ putnam2014B1Valid N d := by
    intro N d
    rw [hoverexpansion]
    constructor
    · rintro ⟨hval, hlast, hdigits⟩
      exact ⟨by
        rw [← putnam2014B1_sum_eq_ofDigits 10 d]
        exact hval, hlast, hdigits⟩
    · rintro ⟨hval, hlast, hdigits⟩
      exact ⟨by
        rw [putnam2014B1_sum_eq_ofDigits 10 d]
        exact hval, hlast, hdigits⟩
  ext N
  rw [hS]
  change (N > 0 ∧ (∃! d : List ℕ, overexpansion N d)) ↔
    (N > 0 ∧ ¬∃ a, a ∈ Nat.digits 10 N ∧ a = 0)
  constructor
  · rintro ⟨hNpos, huniq_over⟩
    have huniq_valid : ∃! d : List ℕ, putnam2014B1Valid N d :=
      (existsUnique_congr (hover_valid N)).mp huniq_over
    refine ⟨hNpos, ?_⟩
    rintro ⟨a, ha, hzero⟩
    exact putnam2014B1_no_zero_digits_of_unique_valid N hNpos huniq_valid a ha hzero
  · rintro ⟨hNpos, hnozero⟩
    have hno : ∀ a ∈ Nat.digits 10 N, a ≠ 0 := by
      intro a ha hzero
      exact hnozero ⟨a, ha, hzero⟩
    have huniq_valid : ∃! d : List ℕ, putnam2014B1Valid N d :=
      putnam2014B1_existsUnique_valid_of_no_zero hNpos hno
    exact ⟨hNpos, (existsUnique_congr (hover_valid N)).mpr huniq_valid⟩
