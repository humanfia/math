import Mathlib

open scoped BigOperators

private def partialSum {n : ℕ} (a : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ (Finset.univ.filter fun i : Fin n => (i : ℕ) < k), a i

@[simp] private lemma partialSum_zero {n : ℕ} (a : Fin n → ℤ) :
    partialSum a 0 = 0 := by
  simp [partialSum]

private lemma partialSum_full {n : ℕ} (a : Fin n → ℤ) :
    partialSum a n = ∑ i, a i := by
  simp [partialSum]

private lemma partialSum_sub_partialSum {n : ℕ} (a : Fin n → ℤ) {r s : ℕ} (hrs : r ≤ s) :
    partialSum a s - partialSum a r =
      ∑ i ∈ (Finset.univ.filter fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < s), a i := by
  unfold partialSum
  let sr : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (i : ℕ) < r
  let ss : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (i : ℕ) < s
  have hsub : sr ⊆ ss := by
    intro i hi
    simp only [sr, ss, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hi hrs
  rw [← Finset.sum_sdiff_eq_sub hsub]
  congr 1
  ext i
  simp only [sr, ss, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private lemma partialSum_mono_of_nonneg {n : ℕ} (a : Fin n → ℤ)
    (hnonneg : ∀ i, 0 ≤ a i) {r s : ℕ} (hrs : r ≤ s) :
    partialSum a r ≤ partialSum a s := by
  have hdiff := partialSum_sub_partialSum a hrs
  have hsum_nonneg :
      0 ≤ ∑ i ∈ (Finset.univ.filter fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < s), a i := by
    exact Finset.sum_nonneg (fun i _ => hnonneg i)
  linarith

private lemma partialSum_pos_of_pos {n : ℕ} (a : Fin n → ℤ)
    (hpos : ∀ i, 0 < a i) {k : ℕ} (hkpos : 0 < k) (hkn : k ≤ n) :
    0 < partialSum a k := by
  unfold partialSum
  refine Finset.sum_pos (fun i _ => hpos i) ?_
  refine ⟨⟨0, ?_⟩, ?_⟩
  · omega
  · simp [hkpos]

private lemma partialSum_strictMono_on {n : ℕ} (a : Fin n → ℤ)
    (hpos : ∀ i, 0 < a i) {r s : ℕ} (hrs : r < s) (hsn : s ≤ n) :
    partialSum a r < partialSum a s := by
  have hdiff := partialSum_sub_partialSum a (Nat.le_of_lt hrs)
  have hpossum :
      0 < ∑ i ∈ (Finset.univ.filter fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < s), a i := by
    refine Finset.sum_pos (fun i _ => hpos i) ?_
    refine ⟨⟨r, ?_⟩, ?_⟩
    · omega
    · simp [hrs]
  linarith

private lemma partialSum_succ {n : ℕ} (a : Fin n → ℤ) {k : ℕ} (hk : k < n) :
    partialSum a (k + 1) = partialSum a k + a ⟨k, hk⟩ := by
  have hdiff := partialSum_sub_partialSum a (Nat.le_succ k)
  have hsingle :
      (Finset.univ.filter fun i : Fin n => k ≤ (i : ℕ) ∧ (i : ℕ) < k + 1) = {⟨k, hk⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      apply Fin.ext
      change (i : ℕ) = k
      omega
    · intro hi
      rw [hi]
      simp
  rw [hsingle] at hdiff
  simp at hdiff
  linarith

private theorem exists_common_sum_of_total_le {m n : ℕ} (hm : 1 < m)
    (x : Fin m → ℤ) (y : Fin n → ℤ)
    (hxpos : ∀ i, 0 < x i) (hypos : ∀ j, 0 < y j)
    (hybound : ∀ j, y j ≤ (m : ℤ))
    (hxy : partialSum x m ≤ partialSum y n) :
    ∃ (is : Finset (Fin m)) (js : Finset (Fin n)),
      is ≠ ∅ ∧ (∑ i : is, x i) = (∑ j : js, y j) := by
  let X : Fin m → ℤ := fun i => partialSum x (i.val + 1)
  let Y : ℕ → ℤ := fun k => partialSum y k
  have hxprefix_le_total : ∀ i : Fin m, X i ≤ partialSum x m := by
    intro i
    exact partialSum_mono_of_nonneg x (fun t => (hxpos t).le) (by omega)
  have hreach : ∀ i : Fin m, ∃ k : ℕ, k ≤ n ∧ X i ≤ Y k := by
    intro i
    exact ⟨n, le_rfl, le_trans (hxprefix_le_total i) hxy⟩
  let hit : Fin m → ℕ := fun i => Nat.find (hreach i)
  have hit_spec : ∀ i : Fin m, hit i ≤ n ∧ X i ≤ Y (hit i) := by
    intro i
    exact Nat.find_spec (hreach i)
  by_cases hexact : ∃ i : Fin m, X i = Y (hit i)
  · rcases hexact with ⟨i, hi_eq⟩
    let is : Finset (Fin m) := Finset.univ.filter fun t : Fin m => (t : ℕ) < i.val + 1
    let js : Finset (Fin n) := Finset.univ.filter fun t : Fin n => (t : ℕ) < hit i
    refine ⟨is, js, ?_, ?_⟩
    · have hi_mem : i ∈ is := by
        simp [is]
      exact Finset.ne_empty_of_mem hi_mem
    · rw [Finset.sum_coe_sort is x, Finset.sum_coe_sort js y]
      simpa [is, js, X, Y, partialSum] using hi_eq
  · have hne_hit : ∀ i : Fin m, X i ≠ Y (hit i) := by
      intro i h
      exact hexact ⟨i, h⟩
    have hxprefix_pos : ∀ i : Fin m, 0 < X i := by
      intro i
      exact partialSum_pos_of_pos x hxpos (by omega) (by omega)
    have hit_pos : ∀ i : Fin m, 0 < hit i := by
      intro i
      by_contra hnot
      have h0 : hit i = 0 := Nat.eq_zero_of_not_pos hnot
      have hle := (hit_spec i).2
      have hxp := hxprefix_pos i
      simp [Y, h0] at hle
      linarith
    have prev_lt : ∀ i : Fin m, Y (hit i - 1) < X i := by
      intro i
      have hhit_pos := hit_pos i
      have hlt_find : hit i - 1 < hit i := by omega
      have hfind := Nat.find_min (hreach i) hlt_find
      have hhit_le := (hit_spec i).1
      have hle_n : hit i - 1 ≤ n := by omega
      have hnot_le : ¬ X i ≤ Y (hit i - 1) := by
        intro hle
        exact hfind ⟨hle_n, hle⟩
      exact lt_of_not_ge hnot_le
    let gap : Fin m → ℤ := fun i => Y (hit i) - X i
    have gap_pos : ∀ i : Fin m, 0 < gap i := by
      intro i
      dsimp [gap]
      have hle := (hit_spec i).2
      have hne := hne_hit i
      exact sub_pos.mpr (lt_of_le_of_ne hle hne)
    have gap_lt_m : ∀ i : Fin m, gap i < (m : ℤ) := by
      intro i
      dsimp [gap]
      let k : ℕ := hit i - 1
      have hhit_pos := hit_pos i
      have hhit_le := (hit_spec i).1
      have hk : k < n := by omega
      have hsucc := partialSum_succ y (k := k) hk
      have hsucc_hit : Y (hit i) = Y k + y ⟨k, hk⟩ := by
        dsimp [Y, k] at hsucc ⊢
        have hplus : hit i - 1 + 1 = hit i := by omega
        simpa [hplus] using hsucc
      have hyb := hybound ⟨k, hk⟩
      have hp := prev_lt i
      linarith
    let delta : Fin m → Fin (m - 1) := fun i =>
      ⟨(gap i).toNat - 1, by
        have hdpos := gap_pos i
        have hdlt := gap_lt_m i
        have hdnonneg : 0 ≤ gap i := le_of_lt hdpos
        have hdtlt : (gap i).toNat < m := (Int.toNat_lt hdnonneg).2 hdlt
        have hcast : ((gap i).toNat : ℤ) = gap i := Int.toNat_of_nonneg hdnonneg
        have hdtpos : 0 < (gap i).toNat := by omega
        omega⟩
    have hcard : Fintype.card (Fin (m - 1)) < Fintype.card (Fin m) := by
      simp
      omega
    obtain ⟨p, q, hpq, hdelt⟩ := Fintype.exists_ne_map_eq_of_card_lt delta hcard
    have gap_eq_of_delta : ∀ {p q : Fin m}, delta p = delta q → gap p = gap q := by
      intro p q hd
      have hval := congrArg Fin.val hd
      dsimp [delta] at hval
      have hppos := gap_pos p
      have hqpos := gap_pos q
      have hpcast : ((gap p).toNat : ℤ) = gap p := Int.toNat_of_nonneg (le_of_lt hppos)
      have hqcast : ((gap q).toNat : ℤ) = gap q := Int.toNat_of_nonneg (le_of_lt hqpos)
      have hptpos : 0 < (gap p).toNat := by omega
      have hqtpos : 0 < (gap q).toNat := by omega
      have htn : (gap p).toNat = (gap q).toNat := by omega
      have hcast_eq := congrArg (fun z : ℕ => (z : ℤ)) htn
      linarith
    have hgap_eq : gap p = gap q := gap_eq_of_delta hdelt
    have finish : ∀ p q : Fin m, (p : ℕ) < (q : ℕ) → gap p = gap q →
        ∃ (is : Finset (Fin m)) (js : Finset (Fin n)),
          is ≠ ∅ ∧ (∑ i : is, x i) = (∑ j : js, y j) := by
      intro p q hpq_lt hgap
      let r : ℕ := p.val + 1
      let s : ℕ := q.val + 1
      have hrs : r < s := by omega
      have hsm : s ≤ m := by omega
      have hXlt : X p < X q := partialSum_strictMono_on x hxpos hrs hsm
      have hYlt : Y (hit p) < Y (hit q) := by
        dsimp [gap] at hgap
        linarith
      have hhit_lt : hit p < hit q := by
        by_contra hnot
        have hle : hit q ≤ hit p := le_of_not_gt hnot
        have hYle : Y (hit q) ≤ Y (hit p) :=
          partialSum_mono_of_nonneg y (fun t => (hypos t).le) hle
        linarith
      let is : Finset (Fin m) := Finset.univ.filter fun i : Fin m => r ≤ (i : ℕ) ∧ (i : ℕ) < s
      let js : Finset (Fin n) := Finset.univ.filter fun j : Fin n => hit p ≤ (j : ℕ) ∧ (j : ℕ) < hit q
      refine ⟨is, js, ?_, ?_⟩
      · have hrm : r < m := by omega
        have hmem : (⟨r, hrm⟩ : Fin m) ∈ is := by
          simpa only [is, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk] using
            (And.intro (le_rfl : r ≤ r) hrs)
        exact Finset.ne_empty_of_mem hmem
      · have hx_interval := partialSum_sub_partialSum x (r := r) (s := s) (Nat.le_of_lt hrs)
        have hy_interval := partialSum_sub_partialSum y (r := hit p) (s := hit q) (Nat.le_of_lt hhit_lt)
        have hxsum : (∑ i ∈ is, x i) = X q - X p := by
          simpa [is, X, r, s] using hx_interval.symm
        have hysum : (∑ j ∈ js, y j) = Y (hit q) - Y (hit p) := by
          simpa [js, Y] using hy_interval.symm
        have hdiff : X q - X p = Y (hit q) - Y (hit p) := by
          dsimp [gap] at hgap
          linarith
        rw [Finset.sum_coe_sort is x, Finset.sum_coe_sort js y]
        linarith
    have hpq_val_ne : (p : ℕ) ≠ (q : ℕ) := by
      intro h
      exact hpq (Fin.ext h)
    rcases lt_or_gt_of_ne hpq_val_ne with hpqlt | hqplt
    · exact finish p q hpqlt hgap_eq
    · exact finish q p hqplt hgap_eq.symm

/--
Let $x_1,x_2,\dots,x_{19}$ be positive integers each of which is less than or equal to $93$. Let $y_1,y_2,\dots,y_{93}$ be positive integers each of which is less than or equal to $19$. Prove that there exists a (nonempty) sum of some $x_i$'s equal to a sum of some $y_j$'s.
-/
theorem putnam_1993_a4
  (x : Fin 19 → ℤ)
  (y : Fin 93 → ℤ)
  (hx : ∀ i, 0 < x i ∧ x i ≤ 93)
  (hy : ∀ j, 0 < y j ∧ y j ≤ 19) :
  ∃ (is : Finset (Fin 19)) (js : Finset (Fin 93)),
    is ≠ ∅ ∧ (∑ i : is, x i) = (∑ j : js, y j) :=
by
  have hxpos : ∀ i, 0 < x i := fun i => (hx i).1
  have hypos : ∀ j, 0 < y j := fun j => (hy j).1
  have hxbound : ∀ i, x i ≤ (93 : ℤ) := fun i => (hx i).2
  have hybound : ∀ j, y j ≤ (19 : ℤ) := fun j => (hy j).2
  by_cases hle : (∑ i, x i) ≤ ∑ j, y j
  · exact exists_common_sum_of_total_le (m := 19) (n := 93) (by norm_num)
      x y hxpos hypos hybound (by simpa [partialSum_full] using hle)
  · obtain ⟨ys, xs, hys_ne, hyx⟩ :=
      exists_common_sum_of_total_le (m := 93) (n := 19) (by norm_num)
        y x hypos hxpos hxbound
        (by
          have hlt : (∑ j, y j) < ∑ i, x i := lt_of_not_ge hle
          simpa [partialSum_full] using le_of_lt hlt)
    have hys_pos : 0 < ∑ j : ys, y j := by
      rw [Finset.sum_coe_sort ys y]
      exact Finset.sum_pos (fun j _ => hypos j) (Finset.nonempty_iff_ne_empty.2 hys_ne)
    have hxs_ne : xs ≠ ∅ := by
      intro hxs_empty
      have hxs_zero : (∑ i : xs, x i) = 0 := by
        rw [Finset.sum_coe_sort xs x, hxs_empty]
        simp
      linarith
    exact ⟨xs, ys, hxs_ne, hyx.symm⟩
