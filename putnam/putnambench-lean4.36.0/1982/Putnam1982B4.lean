import Mathlib

open Set Function Filter Topology Polynomial Real

abbrev putnam_1982_b4_solution : Prop × Prop := (True, True)
-- (True, True)

private lemma putnam_1982_b4_natAbs_prod {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∏ x ∈ s, f x).natAbs = ∏ x ∈ s, (f x).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, Int.natAbs_mul]

private lemma putnam_1982_b4_unit_factor_lt {i : ℤ}
    (h0 : i ≠ 0) (h1 : i ≠ 1) (hm1 : i ≠ -1) :
    ((i + 1) * (i - 1)).natAbs < (i * i).natAbs := by
  have hcases : i ≤ -2 ∨ 2 ≤ i := by omega
  have hnonneg_left : 0 ≤ (i + 1) * (i - 1) := by
    rcases hcases with hle | hge <;> nlinarith
  have hnonneg_right : 0 ≤ i * i := by nlinarith
  have hlt_int : (i + 1) * (i - 1) < i * i := by nlinarith
  have hcast : (((i + 1) * (i - 1)).natAbs : ℤ) < ((i * i).natAbs : ℤ) := by
    rw [Int.natAbs_of_nonneg hnonneg_left, Int.natAbs_of_nonneg hnonneg_right]
    exact hlt_int
  exact_mod_cast hcast

private lemma putnam_1982_b4_pos_sub_natAbs_lt {i m : ℤ}
    (hm : 0 < m) (hmi : m < i) : (i - m).natAbs < i.natAbs := by
  have hnonneg_left : 0 ≤ i - m := by omega
  have hnonneg_right : 0 ≤ i := by omega
  have hlt_int : i - m < i := by omega
  have hcast : ((i - m).natAbs : ℤ) < (i.natAbs : ℤ) := by
    rw [Int.natAbs_of_nonneg hnonneg_left, Int.natAbs_of_nonneg hnonneg_right]
    exact hlt_int
  exact_mod_cast hcast

private lemma putnam_1982_b4_prod_Ico_reflect (m : ℕ) :
    (∏ i ∈ Finset.Ico (1 : ℤ) (m : ℤ), (i - (m : ℤ)).natAbs) =
      ∏ i ∈ Finset.Ico (1 : ℤ) (m : ℤ), i.natAbs := by
  classical
  refine Finset.prod_bij (fun i _ => (m : ℤ) - i) ?_ ?_ ?_ ?_
  · intro i hi
    change (m : ℤ) - i ∈ Finset.Ico (1 : ℤ) (m : ℤ)
    rw [Finset.mem_Ico] at hi ⊢
    constructor <;> omega
  · intro a ha b hb h
    change (m : ℤ) - a = (m : ℤ) - b at h
    omega
  · intro b hb
    refine ⟨(m : ℤ) - b, ?_, ?_⟩
    · change (m : ℤ) - b ∈ Finset.Ico (1 : ℤ) (m : ℤ)
      rw [Finset.mem_Ico] at hb ⊢
      constructor <;> omega
    · change (m : ℤ) - ((m : ℤ) - b) = b
      omega
  · intro a ha
    change (a - (m : ℤ)).natAbs = ((m : ℤ) - a).natAbs
    have hneg : a - (m : ℤ) = -((m : ℤ) - a) := by omega
    rw [hneg, Int.natAbs_neg]

private lemma putnam_1982_b4_contains_unit
    (P : Finset ℤ → Prop)
    (P_def : ∀ n, P n ↔ n.Nonempty ∧ ∀ k, ∏ i ∈ n, i ∣ ∏ i ∈ n, (i + k))
    (n : Finset ℤ) (hn : P n) :
    1 ∈ n ∨ -1 ∈ n := by
  classical
  by_contra hnot
  have hnot1 : (1 : ℤ) ∉ n := by
    intro h
    exact hnot (Or.inl h)
  have hnotm1 : (-1 : ℤ) ∉ n := by
    intro h
    exact hnot (Or.inr h)
  rcases (P_def n).mp hn with ⟨hnonempty, hdiv⟩
  let A : ℤ := ∏ i ∈ n, i
  let Bp : ℤ := ∏ i ∈ n, (i + 1)
  let Bm : ℤ := ∏ i ∈ n, (i - 1)
  have hzero_not : (0 : ℤ) ∉ n := by
    intro h0mem
    have hA0 : A = 0 := by
      dsimp [A]
      exact Finset.prod_eq_zero h0mem rfl
    have hdiv1 : A ∣ Bp := by
      simpa [A, Bp] using hdiv 1
    have hBp0 : Bp = 0 := by
      rw [hA0] at hdiv1
      exact zero_dvd_iff.mp hdiv1
    have hprod0 : (∏ i ∈ n, (i + 1)) = (0 : ℤ) := by simpa [Bp] using hBp0
    rw [Finset.prod_eq_zero_iff] at hprod0
    rcases hprod0 with ⟨j, hjn, hjzero⟩
    have hj : j = -1 := by omega
    exact hnotm1 (by simpa [hj] using hjn)
  have hBp_ne : Bp ≠ 0 := by
    dsimp [Bp]
    exact Finset.prod_ne_zero_iff.mpr (fun i hmem hzero => by
      have hieq : i = -1 := by omega
      exact hnotm1 (by simpa [hieq] using hmem))
  have hBm_ne : Bm ≠ 0 := by
    dsimp [Bm]
    exact Finset.prod_ne_zero_iff.mpr (fun i hmem hzero => by
      have hieq : i = 1 := by omega
      exact hnot1 (by simpa [hieq] using hmem))
  have hdivp : A ∣ Bp := by simpa [A, Bp] using hdiv 1
  have hdivm : A ∣ Bm := by simpa [A, Bm, sub_eq_add_neg] using hdiv (-1)
  have hdvd_int : A * A ∣ Bp * Bm := mul_dvd_mul hdivp hdivm
  have hdvd_nat : (A * A).natAbs ∣ (Bp * Bm).natAbs :=
    (Int.natAbs_dvd_natAbs).mpr hdvd_int
  have hBpos : 0 < (Bp * Bm).natAbs := by
    rw [Int.natAbs_pos]
    exact mul_ne_zero hBp_ne hBm_ne
  have hle : (A * A).natAbs ≤ (Bp * Bm).natAbs := Nat.le_of_dvd hBpos hdvd_nat
  have hBabs : (Bp * Bm).natAbs = ∏ i ∈ n, ((i + 1) * (i - 1)).natAbs := by
    rw [Int.natAbs_mul]
    rw [putnam_1982_b4_natAbs_prod n (fun i => i + 1)]
    rw [putnam_1982_b4_natAbs_prod n (fun i => i - 1)]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i hi
    rw [Int.natAbs_mul]
  have hAabs : (A * A).natAbs = ∏ i ∈ n, (i * i).natAbs := by
    rw [Int.natAbs_mul]
    rw [putnam_1982_b4_natAbs_prod n (fun i => i)]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i hi
    rw [Int.natAbs_mul]
  have hprod_lt :
      (∏ i ∈ n, ((i + 1) * (i - 1)).natAbs) < ∏ i ∈ n, (i * i).natAbs := by
    refine Finset.prod_lt_prod_of_nonempty₀ ?_ ?_ hnonempty
    · intro i hmem
      rw [Int.natAbs_pos]
      refine mul_ne_zero ?_ ?_
      · intro hzero
        have hieq : i = -1 := by omega
        exact hnotm1 (by simpa [hieq] using hmem)
      · intro hzero
        have hieq : i = 1 := by omega
        exact hnot1 (by simpa [hieq] using hmem)
    · intro i hmem
      exact putnam_1982_b4_unit_factor_lt
        (by intro h; exact hzero_not (by simpa [h] using hmem))
        (by intro h; exact hnot1 (by simpa [h] using hmem))
        (by intro h; exact hnotm1 (by simpa [h] using hmem))
  have hle' : (∏ i ∈ n, (i * i).natAbs) ≤ ∏ i ∈ n, ((i + 1) * (i - 1)).natAbs := by
    simpa [hAabs, hBabs] using hle
  exact (not_lt_of_ge hle') hprod_lt

private lemma putnam_1982_b4_positive_mem_initial
    (P : Finset ℤ → Prop)
    (P_def : ∀ n, P n ↔ n.Nonempty ∧ ∀ k, ∏ i ∈ n, i ∣ ∏ i ∈ n, (i + k))
    (n : Finset ℤ) (hn : P n) (hpos : ∀ i ∈ n, 0 < i) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n.card → (m : ℤ) ∈ n := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm1 hmcard
      by_contra hmn
      rcases (P_def n).mp hn with ⟨hnonempty, hdiv⟩
      let A : ℤ := ∏ i ∈ n, i
      let B : ℤ := ∏ i ∈ n, (i - (m : ℤ))
      have hmzpos : (0 : ℤ) < (m : ℤ) := by omega
      have hB_ne : B ≠ 0 := by
        dsimp [B]
        exact Finset.prod_ne_zero_iff.mpr (fun i hmem hzero => by
          have hieq : i = (m : ℤ) := by omega
          exact hmn (by rwa [← hieq]))
      have hdivB : A ∣ B := by
        simpa [A, B, sub_eq_add_neg] using hdiv (-(m : ℤ))
      have hdvd_nat : A.natAbs ∣ B.natAbs := (Int.natAbs_dvd_natAbs).mpr hdivB
      have hBpos : 0 < B.natAbs := by
        rw [Int.natAbs_pos]
        exact hB_ne
      have hle : A.natAbs ≤ B.natAbs := Nat.le_of_dvd hBpos hdvd_nat
      have hbelow_set : n.filter (fun i => i < (m : ℤ)) = Finset.Ico (1 : ℤ) (m : ℤ) := by
        ext i
        rw [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · intro h
          have hipos := hpos i h.1
          exact ⟨(by omega : (1 : ℤ) ≤ i), h.2⟩
        · intro h
          rcases h with ⟨hi1, him⟩
          have hinonneg : 0 ≤ i := by omega
          let r : ℕ := i.toNat
          have hr_eq : (r : ℤ) = i := Int.toNat_of_nonneg hinonneg
          have hr1 : 1 ≤ r := by
            have : (1 : ℤ) ≤ (r : ℤ) := by simpa [hr_eq] using hi1
            exact_mod_cast this
          have hrlt : r < m := by
            have : (r : ℤ) < (m : ℤ) := by simpa [hr_eq] using him
            exact_mod_cast this
          have hrcard : r ≤ n.card := by omega
          have hrmem : (r : ℤ) ∈ n := ih r hrlt hr1 hrcard
          exact ⟨by simpa [hr_eq] using hrmem, him⟩
      have hbelow_prod :
          (∏ i ∈ n.filter (fun i => i < (m : ℤ)), (i - (m : ℤ)).natAbs) =
            ∏ i ∈ n.filter (fun i => i < (m : ℤ)), i.natAbs := by
        rw [hbelow_set]
        exact putnam_1982_b4_prod_Ico_reflect m
      have hupper_nonempty : (n.filter (fun i => ¬ i < (m : ℤ))).Nonempty := by
        by_contra hnone
        have hempty : n.filter (fun i => ¬ i < (m : ℤ)) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hnone
        have hn_subset_below : n ⊆ n.filter (fun i => i < (m : ℤ)) := by
          intro i hi
          by_cases hlt : i < (m : ℤ)
          · exact Finset.mem_filter.mpr ⟨hi, hlt⟩
          · have hifilter : i ∈ n.filter (fun i => ¬ i < (m : ℤ)) :=
              Finset.mem_filter.mpr ⟨hi, hlt⟩
            rw [hempty] at hifilter
            simp at hifilter
        have hcard_le : n.card ≤ (n.filter (fun i => i < (m : ℤ))).card :=
          Finset.card_le_card hn_subset_below
        have hbelow_card : (n.filter (fun i => i < (m : ℤ))).card = m - 1 := by
          rw [hbelow_set, Int.card_Ico]
          omega
        omega
      have hupper_lt :
          (∏ i ∈ n.filter (fun i => ¬ i < (m : ℤ)), (i - (m : ℤ)).natAbs) <
            ∏ i ∈ n.filter (fun i => ¬ i < (m : ℤ)), i.natAbs := by
        refine Finset.prod_lt_prod_of_nonempty₀ ?_ ?_ hupper_nonempty
        · intro i hi
          rw [Int.natAbs_pos]
          rcases Finset.mem_filter.mp hi with ⟨hmem, hnotlt⟩
          have hine : i ≠ (m : ℤ) := by
            intro hieq
            exact hmn (by simpa [hieq] using hmem)
          omega
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hmem, hnotlt⟩
          have hine : i ≠ (m : ℤ) := by
            intro hieq
            exact hmn (by simpa [hieq] using hmem)
          have hmi : (m : ℤ) < i := by omega
          exact putnam_1982_b4_pos_sub_natAbs_lt hmzpos hmi
      have hbelow_pos : 0 < ∏ i ∈ n.filter (fun i => i < (m : ℤ)), i.natAbs := by
        refine Finset.prod_pos ?_
        intro i hi
        rw [Int.natAbs_pos]
        exact ne_of_gt (hpos i (Finset.mem_filter.mp hi).1)
      have hsplitB := Finset.prod_filter_mul_prod_filter_not n (fun i => i < (m : ℤ))
        (fun i => (i - (m : ℤ)).natAbs)
      have hsplitA := Finset.prod_filter_mul_prod_filter_not n (fun i => i < (m : ℤ))
        (fun i => i.natAbs)
      have hfull_lt :
          (∏ i ∈ n, (i - (m : ℤ)).natAbs) < ∏ i ∈ n, i.natAbs := by
        rw [← hsplitB, ← hsplitA, hbelow_prod]
        exact Nat.mul_lt_mul_of_pos_left hupper_lt hbelow_pos
      have hBabs : B.natAbs = ∏ i ∈ n, (i - (m : ℤ)).natAbs := by
        dsimp [B]
        exact putnam_1982_b4_natAbs_prod n (fun i => i - (m : ℤ))
      have hAabs : A.natAbs = ∏ i ∈ n, i.natAbs := by
        dsimp [A]
        exact putnam_1982_b4_natAbs_prod n (fun i => i)
      have hlt : B.natAbs < A.natAbs := by
        simpa [hBabs, hAabs] using hfull_lt
      exact (not_lt_of_ge hle) hlt

private lemma putnam_1982_b4_positive_eq
    (P : Finset ℤ → Prop)
    (P_def : ∀ n, P n ↔ n.Nonempty ∧ ∀ k, ∏ i ∈ n, i ∣ ∏ i ∈ n, (i + k))
    (n : Finset ℤ) (hn : P n) (hpos : ∀ i ∈ n, 0 < i) :
    n = Finset.Icc (1 : ℤ) n.card := by
  classical
  have hmem := putnam_1982_b4_positive_mem_initial P P_def n hn hpos
  have hIcc_subset : Finset.Icc (1 : ℤ) n.card ⊆ n := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rcases hi with ⟨hi1, hicard⟩
    have hinonneg : 0 ≤ i := by omega
    let r : ℕ := i.toNat
    have hr_eq : (r : ℤ) = i := Int.toNat_of_nonneg hinonneg
    have hr1 : 1 ≤ r := by
      have : (1 : ℤ) ≤ (r : ℤ) := by simpa [hr_eq] using hi1
      exact_mod_cast this
    have hrcard : r ≤ n.card := by
      have : (r : ℤ) ≤ (n.card : ℤ) := by simpa [hr_eq] using hicard
      exact_mod_cast this
    have hrmem : (r : ℤ) ∈ n := hmem r hr1 hrcard
    simpa [hr_eq] using hrmem
  have hIcc_card : (Finset.Icc (1 : ℤ) n.card).card = n.card := by
    rw [Int.card_Icc]
    omega
  have heq : Finset.Icc (1 : ℤ) n.card = n :=
    Finset.eq_of_subset_of_card_le hIcc_subset (by omega)
  exact heq.symm
/--
Let $n_1, n_2, \dots, n_s$ be distinct integers such that, for every integer $k$, $n_1n_2\cdots n_s$ divides $(n_1 + k)(n_2 + k) \cdots (n_s + k)$. Prove or provide a counterexample to the following claims:
\begin{enumerate}
\item
For some $i$, $|n_i| = 1$.
\item
If all $n_i$ are positive, then $\{n_1, n_2, \dots, n_s\} = \{1, 2, \dots, s\}$.
\end{enumerate}
-/
theorem putnam_1982_b4
    (P : Finset ℤ → Prop)
    (P_def : ∀ n, P n ↔ n.Nonempty ∧ ∀ k, ∏ i ∈ n, i ∣ ∏ i ∈ n, (i + k)) :
    ((∀ n, P n → 1 ∈ n ∨ -1 ∈ n) ↔ putnam_1982_b4_solution.1) ∧
    ((∀ n, P n → (∀ i ∈ n, 0 < i) → n = Finset.Icc (1 : ℤ) n.card) ↔ putnam_1982_b4_solution.2) :=
by
  constructor
  · constructor
    · intro _
      trivial
    · intro _ n hn
      exact putnam_1982_b4_contains_unit P P_def n hn
  · constructor
    · intro _
      trivial
    · intro _ n hn hpos
      exact putnam_1982_b4_positive_eq P P_def n hn hpos
