import Mathlib

open Filter Topology Set

abbrev putnam_2010_b3_solution : Set ℕ := Ici 1005

private abbrev Putnam2010B3Config := Fin 2010 → ℕ

private def putnam2010B3Amount (i : Fin 2010) : ℕ := i.1 + 1

private def putnam2010B3Box0 : Fin 2010 := ⟨0, by norm_num⟩

private def putnam2010B3Step
    (C D : Putnam2010B3Config) : Prop :=
  ∃ i j : Fin 2010,
    i ≠ j ∧
    C i ≥ putnam2010B3Amount i ∧
    D i = C i - putnam2010B3Amount i ∧
    D j = C j + putnam2010B3Amount i ∧
    ∀ k : Fin 2010, k ≠ i → k ≠ j → D k = C k

private def putnam2010B3Reach
    (trans : (ℕ → Fin 2010 → ℕ) → ℕ → Prop)
    (C D : Putnam2010B3Config) : Prop :=
  ∃ᵉ (P : ℕ → Fin 2010 → ℕ) (T : ℕ),
    P 0 = C ∧ trans P T ∧ P T = D

private def putnam2010B3Transfer
    (C : Putnam2010B3Config) (i j : Fin 2010) (q : ℕ) :
    Putnam2010B3Config :=
  fun k => if k = i then C i - q else if k = j then C j + q else C k

private def putnam2010B3Total (C : Putnam2010B3Config) : ℕ := ∑ i, C i

private def putnam2010B3Outside (C : Putnam2010B3Config) : ℕ :=
  ∑ i ∈ (Finset.univ.filter (fun i : Fin 2010 => i ≠ putnam2010B3Box0)), C i

private def putnam2010B3ZeroConfig (N : ℕ) : Putnam2010B3Config :=
  fun i => if i = putnam2010B3Box0 then N else 0

private def putnam2010B3Stable (C : Putnam2010B3Config) : Prop :=
  ∀ i : Fin 2010, i ≠ putnam2010B3Box0 → C i < putnam2010B3Amount i

private def putnam2010B3Fill (n r : ℕ) : Putnam2010B3Config :=
  fun i =>
    if i = putnam2010B3Box0 then (2010 - r) * n
    else if i.1 ≤ r then n else 0

private def putnam2010B3BadNat (n x : ℕ) : ℕ :=
  if x < n then x else if 2010 - n ≤ x then x + 2 * n - 2009 else n

private def putnam2010B3BadConfig (n : ℕ) : Putnam2010B3Config :=
  fun i => putnam2010B3BadNat n i.1

private lemma putnam2010B3_reach_refl
    (trans : (ℕ → Fin 2010 → ℕ) → ℕ → Prop)
    (htrans : ∀ P T, trans P T ↔ ∀ t : ℕ, t < T → ∃ i j,
            i ≠ j ∧
            P t i ≥ i.1 + 1 ∧ P (t + 1) i = P t i - (i.1 + 1) ∧
            P (t + 1) j = P t j + (i.1 + 1) ∧
            ∀ k : Fin 2010, k ≠ i → k ≠ j → P (t + 1) k = P t k)
    (C : Putnam2010B3Config) : putnam2010B3Reach trans C C := by
  refine ⟨fun _ => C, 0, rfl, ?_, rfl⟩
  rw [htrans]
  intro t ht
  omega

private lemma putnam2010B3_reach_prepend
    (trans : (ℕ → Fin 2010 → ℕ) → ℕ → Prop)
    (htrans : ∀ P T, trans P T ↔ ∀ t : ℕ, t < T → ∃ i j,
            i ≠ j ∧
            P t i ≥ i.1 + 1 ∧ P (t + 1) i = P t i - (i.1 + 1) ∧
            P (t + 1) j = P t j + (i.1 + 1) ∧
            ∀ k : Fin 2010, k ≠ i → k ≠ j → P (t + 1) k = P t k)
    {C D E : Putnam2010B3Config}
    (hstep : putnam2010B3Step C D)
    (hreach : putnam2010B3Reach trans D E) :
    putnam2010B3Reach trans C E := by
  rcases hreach with ⟨P, T, hP0, htr, hPT⟩
  let Q : ℕ → Fin 2010 → ℕ := fun t => if t = 0 then C else P (t - 1)
  refine ⟨Q, T + 1, ?_, ?_, ?_⟩
  · simp [Q]
  · rw [htrans]
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      rcases hstep with ⟨i, j, hij, hCi, hDi, hDj, hDrest⟩
      refine ⟨i, j, hij, ?_, ?_, ?_, ?_⟩
      · simpa [Q, putnam2010B3Amount] using hCi
      · simp [Q, hP0, hDi, putnam2010B3Amount]
      · simp [Q, hP0, hDj, putnam2010B3Amount]
      · intro k hki hkj
        simp [Q, hP0, hDrest k hki hkj]
    · have hsT : t - 1 < T := by omega
      have hlocal := (htrans P T).mp htr (t - 1) hsT
      rcases hlocal with ⟨i, j, hij, hPi, hnexti, hnextj, hrest⟩
      refine ⟨i, j, hij, ?_, ?_, ?_, ?_⟩
      · simpa [Q, ht0] using hPi
      · have hsucc : (t + 1) - 1 = (t - 1) + 1 := by omega
        simpa [Q, ht0, Nat.succ_ne_zero, hsucc] using hnexti
      · have hsucc : (t + 1) - 1 = (t - 1) + 1 := by omega
        simpa [Q, ht0, Nat.succ_ne_zero, hsucc] using hnextj
      · intro k hki hkj
        have hsucc : (t + 1) - 1 = (t - 1) + 1 := by omega
        simpa [Q, ht0, Nat.succ_ne_zero, hsucc] using hrest k hki hkj
  · have hne : T + 1 ≠ 0 := by omega
    have hsub : T + 1 - 1 = T := by omega
    simpa [Q, hne, hsub] using hPT

private lemma putnam2010B3_reach_of_rtc
    (trans : (ℕ → Fin 2010 → ℕ) → ℕ → Prop)
    (htrans : ∀ P T, trans P T ↔ ∀ t : ℕ, t < T → ∃ i j,
            i ≠ j ∧
            P t i ≥ i.1 + 1 ∧ P (t + 1) i = P t i - (i.1 + 1) ∧
            P (t + 1) j = P t j + (i.1 + 1) ∧
            ∀ k : Fin 2010, k ≠ i → k ≠ j → P (t + 1) k = P t k)
    {C D : Putnam2010B3Config}
    (h : Relation.ReflTransGen putnam2010B3Step C D) :
    putnam2010B3Reach trans C D := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact putnam2010B3_reach_refl trans htrans D
  | head hstep _ ih => exact putnam2010B3_reach_prepend trans htrans hstep ih

private lemma putnam2010B3_transfer_self
    (C : Putnam2010B3Config) (i j : Fin 2010) :
    putnam2010B3Transfer C i j 0 = C := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [putnam2010B3Transfer]
  · by_cases hkj : k = j
    · subst k
      simp [putnam2010B3Transfer, hki]
    · simp [putnam2010B3Transfer, hki, hkj]

private lemma putnam2010B3_step_transfer
    (C : Putnam2010B3Config) {i j : Fin 2010} (hij : i ≠ j)
    (hCi : putnam2010B3Amount i ≤ C i) :
    putnam2010B3Step C
      (putnam2010B3Transfer C i j (putnam2010B3Amount i)) := by
  refine ⟨i, j, hij, hCi, ?_, ?_, ?_⟩
  · simp [putnam2010B3Transfer]
  · simp [putnam2010B3Transfer, hij.symm]
  · intro k hki hkj
    simp [putnam2010B3Transfer, hki, hkj]

private lemma putnam2010B3_step_between_transfers
    (C : Putnam2010B3Config) {i j : Fin 2010} (hij : i ≠ j)
    {q a : ℕ} (ha : a = putnam2010B3Amount i)
    (hbound : (q + 1) * a ≤ C i) :
    putnam2010B3Step
      (putnam2010B3Transfer C i j (q * a))
      (putnam2010B3Transfer C i j ((q + 1) * a)) := by
  subst a
  refine ⟨i, j, hij, ?_, ?_, ?_, ?_⟩
  · simp [putnam2010B3Transfer]
    have hmul : (q + 1) * putnam2010B3Amount i =
        q * putnam2010B3Amount i + putnam2010B3Amount i := by ring
    rw [hmul] at hbound
    omega
  · simp [putnam2010B3Transfer]
    have hmul : (q + 1) * putnam2010B3Amount i =
        q * putnam2010B3Amount i + putnam2010B3Amount i := by ring
    rw [hmul]
    rw [hmul] at hbound
    omega
  · simp [putnam2010B3Transfer, hij.symm]
    have hmul : (q + 1) * putnam2010B3Amount i =
        q * putnam2010B3Amount i + putnam2010B3Amount i := by ring
    rw [hmul]
    omega
  · intro k hki hkj
    simp [putnam2010B3Transfer, hki, hkj]

private lemma putnam2010B3_rtc_transfer_mul
    (C : Putnam2010B3Config) {i j : Fin 2010} (hij : i ≠ j)
    (q : ℕ) (hbound : q * putnam2010B3Amount i ≤ C i) :
    Relation.ReflTransGen putnam2010B3Step C
      (putnam2010B3Transfer C i j (q * putnam2010B3Amount i)) := by
  induction q with
  | zero =>
      simpa [putnam2010B3_transfer_self]
        using (Relation.ReflTransGen.refl :
          Relation.ReflTransGen putnam2010B3Step C C)
  | succ q ih =>
      have hq : q * putnam2010B3Amount i ≤ C i := by
        have hle : q * putnam2010B3Amount i ≤ (q + 1) * putnam2010B3Amount i := by
          nlinarith [Nat.zero_le (putnam2010B3Amount i)]
        exact le_trans hle hbound
      exact Relation.ReflTransGen.tail (ih hq)
        (putnam2010B3_step_between_transfers C hij rfl hbound)

private lemma putnam2010B3_total_transfer
    (C : Putnam2010B3Config) {i j : Fin 2010} (hij : i ≠ j)
    {q : ℕ} (hq : q ≤ C i) :
    putnam2010B3Total (putnam2010B3Transfer C i j q) =
      putnam2010B3Total C := by
  classical
  unfold putnam2010B3Total
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem
    (s := (Finset.univ : Finset (Fin 2010))) (i := i)
    (f := fun k => putnam2010B3Transfer C i j q k) (by simp)]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem
    (s := (Finset.univ : Finset (Fin 2010))) (i := i)
    (f := fun k => C k) (by simp)]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem
    (s := ((Finset.univ : Finset (Fin 2010)) \ {i})) (i := j)
    (f := fun k => putnam2010B3Transfer C i j q k) (by simp [hij.symm])]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem
    (s := ((Finset.univ : Finset (Fin 2010)) \ {i})) (i := j)
    (f := fun k => C k) (by simp [hij.symm])]
  rw [show putnam2010B3Transfer C i j q i = C i - q by
    simp [putnam2010B3Transfer]]
  rw [show putnam2010B3Transfer C i j q j = C j + q by
    simp [putnam2010B3Transfer, hij.symm]]
  have htail :
      (∑ x ∈ (((Finset.univ : Finset (Fin 2010)) \ {i}) \ {j}),
          putnam2010B3Transfer C i j q x) =
        ∑ x ∈ (((Finset.univ : Finset (Fin 2010)) \ {i}) \ {j}), C x := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj : k ≠ j := by
      simpa using (Finset.mem_sdiff.mp hk).2
    have hki : k ≠ i := by
      have hk2 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).2
      simpa using hk2
    simp [putnam2010B3Transfer, hki, hkj]
  rw [htail]
  omega

private lemma putnam2010B3_index_sum :
    (∑ i : Fin 2010, i.1) = 2010 * 1004 + 1005 := by
  have h := Fin.sum_univ_eq_sum_range (fun x : ℕ => x) 2010
  change (∑ i : Fin 2010, i.1) = 2010 * 1004 + 1005
  rw [h, Finset.sum_range_id]

private lemma putnam2010B3_outside_transfer_to_box0
    (C : Putnam2010B3Config) {i : Fin 2010} (hi : i ≠ putnam2010B3Box0)
    {q : ℕ} (hq : q ≤ C i) :
    putnam2010B3Outside (putnam2010B3Transfer C i putnam2010B3Box0 q) =
      putnam2010B3Outside C - q := by
  classical
  unfold putnam2010B3Outside
  let s : Finset (Fin 2010) :=
    Finset.univ.filter (fun k : Fin 2010 => k ≠ putnam2010B3Box0)
  have his : i ∈ s := by simp [s, hi]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (s := s) (i := i)
    (f := fun k => putnam2010B3Transfer C i putnam2010B3Box0 q k) his]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (s := s) (i := i)
    (f := fun k => C k) his]
  rw [show putnam2010B3Transfer C i putnam2010B3Box0 q i = C i - q by
    simp [putnam2010B3Transfer]]
  have htail :
      (∑ x ∈ s \ {i}, putnam2010B3Transfer C i putnam2010B3Box0 q x) =
        ∑ x ∈ s \ {i}, C x := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≠ i := by simpa using (Finset.mem_sdiff.mp hk).2
    have hk0 : k ≠ putnam2010B3Box0 := by
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
    simp [putnam2010B3Transfer, hki, hk0]
  rw [htail]
  omega

private lemma putnam2010B3_outside_transfer_from_box0
    (C : Putnam2010B3Config) {i : Fin 2010} (hi : i ≠ putnam2010B3Box0)
    (q : ℕ) :
    putnam2010B3Outside (putnam2010B3Transfer C putnam2010B3Box0 i q) =
      putnam2010B3Outside C + q := by
  classical
  unfold putnam2010B3Outside
  let s : Finset (Fin 2010) :=
    Finset.univ.filter (fun k : Fin 2010 => k ≠ putnam2010B3Box0)
  have his : i ∈ s := by simp [s, hi]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (s := s) (i := i)
    (f := fun k => putnam2010B3Transfer C putnam2010B3Box0 i q k) his]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (s := s) (i := i)
    (f := fun k => C k) his]
  rw [show putnam2010B3Transfer C putnam2010B3Box0 i q i = C i + q by
    simp [putnam2010B3Transfer, hi]]
  have htail :
      (∑ x ∈ s \ {i}, putnam2010B3Transfer C putnam2010B3Box0 i q x) =
        ∑ x ∈ s \ {i}, C x := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≠ i := by simpa using (Finset.mem_sdiff.mp hk).2
    have hk0 : k ≠ putnam2010B3Box0 := by
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
    simp [putnam2010B3Transfer, hk0, hki]
  rw [htail]
  omega

private lemma putnam2010B3_le_outside
    (C : Putnam2010B3Config) {i : Fin 2010} (hi : i ≠ putnam2010B3Box0) :
    C i ≤ putnam2010B3Outside C := by
  classical
  unfold putnam2010B3Outside
  let s : Finset (Fin 2010) :=
    Finset.univ.filter (fun k : Fin 2010 => k ≠ putnam2010B3Box0)
  have his : i ∈ s := by simp [s, hi]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (s := s) (i := i)
    (f := fun k => C k) his]
  exact Nat.le_add_right _ _

private lemma putnam2010B3_reservoir_bound
    (n : ℕ) (C : Putnam2010B3Config) (hn : 1005 ≤ n)
    (htotal : putnam2010B3Total C = 2010 * n)
    (hstable : putnam2010B3Stable C)
    {i : Fin 2010} (hi : i ≠ putnam2010B3Box0) :
    putnam2010B3Amount i - C i ≤ C putnam2010B3Box0 := by
  classical
  let s : Finset (Fin 2010) :=
    ((Finset.univ : Finset (Fin 2010)) \ {putnam2010B3Box0}) \ {i}
  have hboxmem : putnam2010B3Box0 ∈ (Finset.univ : Finset (Fin 2010)) := by
    simp
  have himem : i ∈ ((Finset.univ : Finset (Fin 2010)) \ {putnam2010B3Box0}) := by
    simp [hi]
  have htotal_decomp :
      putnam2010B3Total C =
        C putnam2010B3Box0 + (C i + ∑ k ∈ s, C k) := by
    unfold putnam2010B3Total
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem
      (s := (Finset.univ : Finset (Fin 2010))) (i := putnam2010B3Box0)
      (f := fun k => C k) hboxmem]
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem
      (s := ((Finset.univ : Finset (Fin 2010)) \ {putnam2010B3Box0})) (i := i)
      (f := fun k => C k) himem]
  have hindex_decomp :
      (∑ k : Fin 2010, k.1) =
        putnam2010B3Box0.1 + (i.1 + ∑ k ∈ s, k.1) := by
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem
      (s := (Finset.univ : Finset (Fin 2010))) (i := putnam2010B3Box0)
      (f := fun k : Fin 2010 => k.1) hboxmem]
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem
      (s := ((Finset.univ : Finset (Fin 2010)) \ {putnam2010B3Box0})) (i := i)
      (f := fun k : Fin 2010 => k.1) himem]
  have hsum_le : (∑ k ∈ s, C k) ≤ ∑ k ∈ s, k.1 := by
    apply Finset.sum_le_sum
    intro k hk
    have hk0 : k ≠ putnam2010B3Box0 := by
      have hk1 := (Finset.mem_sdiff.mp hk).1
      simpa using (Finset.mem_sdiff.mp hk1).2
    have hlt := hstable k hk0
    simp [putnam2010B3Amount] at hlt
    omega
  have hS : (∑ k ∈ s, k.1) + i.1 = 2010 * 1004 + 1005 := by
    have hidx := putnam2010B3_index_sum
    rw [hindex_decomp] at hidx
    simp [putnam2010B3Box0] at hidx
    omega
  have hlarge : 2010 * 1004 + 1005 + 1 ≤ 2010 * n := by
    nlinarith
  rw [htotal] at htotal_decomp
  simp [putnam2010B3Amount]
  omega

private lemma putnam2010B3_clear_stable_positive
    (n : ℕ) (C : Putnam2010B3Config) (hn : 1005 ≤ n)
    (htotal : putnam2010B3Total C = 2010 * n)
    (hstable : putnam2010B3Stable C)
    {i : Fin 2010} (hi : i ≠ putnam2010B3Box0) (hpos : 0 < C i) :
    ∃ D : Putnam2010B3Config,
      Relation.ReflTransGen putnam2010B3Step C D ∧
      putnam2010B3Total D = 2010 * n ∧
      putnam2010B3Stable D ∧
      putnam2010B3Outside D < putnam2010B3Outside C := by
  let q := putnam2010B3Amount i - C i
  let C₁ := putnam2010B3Transfer C putnam2010B3Box0 i q
  let D := putnam2010B3Transfer C₁ i putnam2010B3Box0 (putnam2010B3Amount i)
  have hq_le : q ≤ C putnam2010B3Box0 :=
    putnam2010B3_reservoir_bound n C hn htotal hstable hi
  have hbox0i : putnam2010B3Box0 ≠ i := hi.symm
  have hbox0_amount : putnam2010B3Amount putnam2010B3Box0 = 1 := by
    simp [putnam2010B3Amount, putnam2010B3Box0]
  have hreach₁ :
      Relation.ReflTransGen putnam2010B3Step C C₁ := by
    have hmul : q * putnam2010B3Amount putnam2010B3Box0 ≤ C putnam2010B3Box0 := by
      simpa [hbox0_amount] using hq_le
    simpa [C₁, hbox0_amount] using
      putnam2010B3_rtc_transfer_mul C hbox0i q hmul
  have hC₁i : C₁ i = putnam2010B3Amount i := by
    have hlt := hstable i hi
    simp [C₁, q, putnam2010B3Transfer, hi, putnam2010B3Amount] at hlt ⊢
    omega
  have hstep₂ : putnam2010B3Step C₁ D := by
    have hle : putnam2010B3Amount i ≤ C₁ i := by
      rw [hC₁i]
    simpa [D] using putnam2010B3_step_transfer C₁ hi hle
  refine ⟨D, Relation.ReflTransGen.trans hreach₁
      (Relation.ReflTransGen.single hstep₂), ?_, ?_, ?_⟩
  · have htotal₁ : putnam2010B3Total C₁ = putnam2010B3Total C := by
      simpa [C₁, hbox0_amount] using
        putnam2010B3_total_transfer C hbox0i hq_le
    have htotal₂ : putnam2010B3Total D = putnam2010B3Total C₁ := by
      simpa [D] using
        putnam2010B3_total_transfer C₁ hi (by rw [hC₁i])
    rw [htotal₂, htotal₁, htotal]
  · intro k hk0
    by_cases hki : k = i
    · subst k
      have hlt := hstable i hi
      simp [D, C₁, q, putnam2010B3Transfer, hi, putnam2010B3Amount] at hlt ⊢
      omega
    · have hlt := hstable k hk0
      simp [D, C₁, putnam2010B3Transfer, hki, hk0] at hlt ⊢
      exact hlt
  · have hout₁ :
        putnam2010B3Outside C₁ = putnam2010B3Outside C + q := by
      simpa [C₁] using putnam2010B3_outside_transfer_from_box0 C hi q
    have hout₂ :
        putnam2010B3Outside D = putnam2010B3Outside C₁ - putnam2010B3Amount i := by
      simpa [D] using
        putnam2010B3_outside_transfer_to_box0 C₁ hi (by rw [hC₁i])
    have hci_le_out : C i ≤ putnam2010B3Outside C :=
      putnam2010B3_le_outside C hi
    have hlt := hstable i hi
    rw [hout₂, hout₁]
    simp [q, putnam2010B3Amount] at hlt ⊢
    omega

private lemma putnam2010B3_total_eq_box0_add_outside
    (C : Putnam2010B3Config) :
    putnam2010B3Total C =
      C putnam2010B3Box0 + putnam2010B3Outside C := by
  classical
  unfold putnam2010B3Total putnam2010B3Outside
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem
    (s := (Finset.univ : Finset (Fin 2010))) (i := putnam2010B3Box0)
    (f := fun k => C k) (by simp)]
  have hset : ((Finset.univ : Finset (Fin 2010)) \ {putnam2010B3Box0}) =
      Finset.univ.filter (fun i : Fin 2010 => i ≠ putnam2010B3Box0) := by
    ext k
    simp
  rw [hset]

private lemma putnam2010B3_eq_zeroConfig_of_outside_zero
    (C : Putnam2010B3Config) (N : ℕ)
    (htotal : putnam2010B3Total C = N)
    (hout : putnam2010B3Outside C = 0) :
    C = putnam2010B3ZeroConfig N := by
  classical
  have hdecomp := putnam2010B3_total_eq_box0_add_outside C
  funext k
  by_cases hk : k = putnam2010B3Box0
  · subst k
    simp [putnam2010B3ZeroConfig]
    omega
  · have hk_mem :
        k ∈ Finset.univ.filter (fun i : Fin 2010 => i ≠ putnam2010B3Box0) := by
      simp [hk]
    have hzero : C k = 0 := by
      exact (Finset.sum_eq_zero_iff.mp hout) k hk_mem
    simp [putnam2010B3ZeroConfig, hk, hzero]

private lemma putnam2010B3_stable_reach_zeroConfig
    (n : ℕ) (C : Putnam2010B3Config) (hn : 1005 ≤ n)
    (htotal : putnam2010B3Total C = 2010 * n)
    (hstable : putnam2010B3Stable C) :
    Relation.ReflTransGen putnam2010B3Step C
      (putnam2010B3ZeroConfig (2010 * n)) := by
  classical
  have hmain :
      ∀ m : ℕ, ∀ C : Putnam2010B3Config,
        putnam2010B3Outside C = m →
        putnam2010B3Total C = 2010 * n →
        putnam2010B3Stable C →
        Relation.ReflTransGen putnam2010B3Step C
          (putnam2010B3ZeroConfig (2010 * n)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro C hm htotalC hstableC
        by_cases hout : putnam2010B3Outside C = 0
        · have hC := putnam2010B3_eq_zeroConfig_of_outside_zero C (2010 * n) htotalC hout
          simpa [hC] using
            (Relation.ReflTransGen.refl :
              Relation.ReflTransGen putnam2010B3Step
                (putnam2010B3ZeroConfig (2010 * n))
                (putnam2010B3ZeroConfig (2010 * n)))
        · have hsum_ne :
              (∑ i ∈ (Finset.univ.filter
                  (fun i : Fin 2010 => i ≠ putnam2010B3Box0)), C i) ≠ 0 := by
            simpa [putnam2010B3Outside] using hout
          rcases Finset.exists_ne_zero_of_sum_ne_zero hsum_ne with ⟨i, hi_mem, hi_ne_zero⟩
          have hi : i ≠ putnam2010B3Box0 := (Finset.mem_filter.mp hi_mem).2
          have hpos : 0 < C i := Nat.pos_of_ne_zero hi_ne_zero
          rcases putnam2010B3_clear_stable_positive n C hn htotalC hstableC hi hpos with
            ⟨D, hCD, hDtotal, hDstable, hDoutside⟩
          have hDm : putnam2010B3Outside D < m := by
            rw [← hm]
            exact hDoutside
          exact Relation.ReflTransGen.trans hCD
            (ih (putnam2010B3Outside D) hDm D rfl hDtotal hDstable)
  exact hmain (putnam2010B3Outside C) C rfl htotal hstable

private lemma putnam2010B3_reach_zeroConfig_of_large
    (n : ℕ) (C : Putnam2010B3Config) (hn : 1005 ≤ n)
    (htotal : putnam2010B3Total C = 2010 * n) :
    Relation.ReflTransGen putnam2010B3Step C
      (putnam2010B3ZeroConfig (2010 * n)) := by
  classical
  have hmain :
      ∀ m : ℕ, ∀ C : Putnam2010B3Config,
        putnam2010B3Outside C = m →
        putnam2010B3Total C = 2010 * n →
        Relation.ReflTransGen putnam2010B3Step C
          (putnam2010B3ZeroConfig (2010 * n)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro C hm htotalC
        by_cases hstable : putnam2010B3Stable C
        · exact putnam2010B3_stable_reach_zeroConfig n C hn htotalC hstable
        · simp [putnam2010B3Stable] at hstable
          rcases hstable with ⟨i, hi, hige⟩
          let D := putnam2010B3Transfer C i putnam2010B3Box0 (putnam2010B3Amount i)
          have hstep : putnam2010B3Step C D := by
            simpa [D] using putnam2010B3_step_transfer C hi hige
          have hDtotal : putnam2010B3Total D = 2010 * n := by
            have ht := putnam2010B3_total_transfer C hi hige
            rw [← htotalC]
            simpa [D] using ht
          have hout :
              putnam2010B3Outside D =
                putnam2010B3Outside C - putnam2010B3Amount i := by
            simpa [D] using putnam2010B3_outside_transfer_to_box0 C hi hige
          have hamount_le_out : putnam2010B3Amount i ≤ putnam2010B3Outside C := by
            exact le_trans hige (putnam2010B3_le_outside C hi)
          have hDlt : putnam2010B3Outside D < m := by
            rw [hout, ← hm]
            have hpos : 0 < putnam2010B3Amount i := by
              simp [putnam2010B3Amount]
            omega
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep)
            (ih (putnam2010B3Outside D) hDlt D rfl hDtotal)
  exact hmain (putnam2010B3Outside C) C rfl htotal

private lemma putnam2010B3_fill_zero (n : ℕ) :
    putnam2010B3Fill n 0 = putnam2010B3ZeroConfig (2010 * n) := by
  funext i
  by_cases hi : i = putnam2010B3Box0
  · subst i
    simp [putnam2010B3Fill, putnam2010B3ZeroConfig]
  · simp [putnam2010B3Fill, putnam2010B3ZeroConfig, hi]
    have hval : i.1 ≠ 0 := by
      intro hv
      apply hi
      ext
      exact hv
    omega

private lemma putnam2010B3_fill_last (n : ℕ) :
    putnam2010B3Fill n 2009 = fun _ => n := by
  funext i
  by_cases hi : i = putnam2010B3Box0
  · subst i
    simp [putnam2010B3Fill]
  · simp [putnam2010B3Fill, hi]
    omega

private lemma putnam2010B3_fill_step_transfer (n r : ℕ) (hr : r < 2009) :
    putnam2010B3Transfer (putnam2010B3Fill n r) putnam2010B3Box0
        (⟨r + 1, by omega⟩ : Fin 2010) n =
      putnam2010B3Fill n (r + 1) := by
  funext k
  by_cases hk0 : k = putnam2010B3Box0
  · subst k
    simp [putnam2010B3Transfer, putnam2010B3Fill, putnam2010B3Box0]
    have h2010 : 2010 - r = (2009 - r) + 1 := by omega
    rw [h2010, add_mul, one_mul]
    omega
  · by_cases hkt : k = (⟨r + 1, by omega⟩ : Fin 2010)
    · subst k
      simp [putnam2010B3Transfer, putnam2010B3Fill, hk0]
    · simp [putnam2010B3Transfer, putnam2010B3Fill, hk0, hkt]
      by_cases hle : k.1 ≤ r
      · have hle2 : k.1 ≤ r + 1 := by omega
        simp [hle, hle2]
      · have hneval : k.1 ≠ r + 1 := by
          intro hv
          apply hkt
          ext
          exact hv
        have hgt : ¬ k.1 ≤ r + 1 := by omega
        simp [hle, hgt]

private lemma putnam2010B3_fill_step_reach (n r : ℕ) (hr : r < 2009) :
    Relation.ReflTransGen putnam2010B3Step (putnam2010B3Fill n r)
      (putnam2010B3Fill n (r + 1)) := by
  let target : Fin 2010 := ⟨r + 1, by omega⟩
  have hne : putnam2010B3Box0 ≠ target := by
    intro h
    have hv := congrArg Fin.val h
    simp [putnam2010B3Box0, target] at hv
  have hbox0_amount : putnam2010B3Amount putnam2010B3Box0 = 1 := by
    simp [putnam2010B3Amount, putnam2010B3Box0]
  have hbound :
      n * putnam2010B3Amount putnam2010B3Box0 ≤
        putnam2010B3Fill n r putnam2010B3Box0 := by
    rw [hbox0_amount]
    simp [putnam2010B3Fill, putnam2010B3Box0]
    have h2010 : 1 ≤ 2010 - r := by omega
    simpa [one_mul] using Nat.mul_le_mul_right n h2010
  have hreach :=
    putnam2010B3_rtc_transfer_mul (putnam2010B3Fill n r) hne n hbound
  simpa [target, hbox0_amount, putnam2010B3_fill_step_transfer n r hr] using hreach

private lemma putnam2010B3_zeroConfig_reach_uniform (n : ℕ) :
    Relation.ReflTransGen putnam2010B3Step
      (putnam2010B3ZeroConfig (2010 * n)) (fun _ => n) := by
  have hfill :
      ∀ r : ℕ, r ≤ 2009 →
        Relation.ReflTransGen putnam2010B3Step (putnam2010B3Fill n 0)
          (putnam2010B3Fill n r) := by
    intro r hr
    induction r with
    | zero =>
        exact Relation.ReflTransGen.refl
    | succ r ih =>
        have hr' : r ≤ 2009 := by omega
        have hprev := ih hr'
        have hstep : Relation.ReflTransGen putnam2010B3Step
            (putnam2010B3Fill n r) (putnam2010B3Fill n (r + 1)) :=
          putnam2010B3_fill_step_reach n r (by omega)
        exact Relation.ReflTransGen.trans hprev hstep
  have h := hfill 2009 (by omega)
  simpa [putnam2010B3_fill_zero n, putnam2010B3_fill_last n] using h

private lemma putnam2010B3_badNat_sum (n : ℕ) (hnpos : 0 < n) (hn : n ≤ 1004) :
    (∑ x ∈ Finset.range 2010, putnam2010B3BadNat n x) = 2010 * n := by
  have h2n : 2 * n ≤ 2010 := by nlinarith
  have h2010split : 2010 = n + (2010 - n) := by omega
  rw [h2010split, Finset.sum_range_add]
  have hrest : 2010 - n = (2010 - 2 * n) + n := by omega
  rw [hrest, Finset.sum_range_add]
  have hlow :
      (∑ x ∈ Finset.range n, putnam2010B3BadNat n x) =
        ∑ x ∈ Finset.range n, x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxlt : x < n := by simpa using hx
    simp [putnam2010B3BadNat, hxlt]
  have hmid :
      (∑ x ∈ Finset.range (2010 - 2 * n), putnam2010B3BadNat n (n + x)) =
        ∑ x ∈ Finset.range (2010 - 2 * n), n := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxlt : x < 2010 - 2 * n := by simpa using hx
    have hnotlow : ¬ n + x < n := by omega
    have hnothigh : ¬ 2010 - n ≤ n + x := by omega
    simp [putnam2010B3BadNat, hnotlow, hnothigh]
  have hhigh :
      (∑ x ∈ Finset.range n,
          putnam2010B3BadNat n (n + ((2010 - 2 * n) + x))) =
        ∑ x ∈ Finset.range n, (n + 1 + x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxlt : x < n := by simpa using hx
    have hnotlow : ¬ n + (2010 - 2 * n + x) < n := by omega
    have hhighcond : 2010 - n ≤ n + (2010 - 2 * n + x) := by omega
    have hval : n + (2010 - 2 * n + x) + 2 * n - 2009 = n + 1 + x := by
      omega
    simp [putnam2010B3BadNat, hnotlow, hhighcond, hval]
  rw [hlow, hmid, hhigh]
  rw [Finset.sum_range_id]
  have hmidcalc :
      (∑ x ∈ Finset.range (2010 - 2 * n), n) = (2010 - 2 * n) * n := by
    simp
  rw [hmidcalc]
  have hhighcalc :
      (∑ x ∈ Finset.range n, (n + 1 + x)) =
        n * (n + 1) + n * (n - 1) / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_range_id]
    ring
  rw [hhighcalc]
  let T := n * (n - 1) / 2
  have hTT : T + T = n * (n - 1) := by
    have htri : 2 * T = n * (n - 1) := by
      have hdvd : 2 ∣ n * (n - 1) :=
        even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
      simpa [T] using Nat.mul_div_cancel' hdvd
    simpa [two_mul] using htri
  have hleft :
      T + ((2010 - 2 * n) * n + (n * (n + 1) + T)) =
        (2010 - 2 * n) * n + (n * (n + 1) + n * (n - 1)) := by
    rw [← hTT]
    omega
  rw [show n * (n - 1) / 2 = T by rfl]
  rw [hleft]
  have hsum : n + (2010 - 2 * n + n) = 2010 := by omega
  rw [hsum]
  have hnsub : n - 1 + 1 = n := by omega
  nlinarith [Nat.left_distrib n (n + 1) (n - 1),
    Nat.right_distrib (2010 - 2 * n) 2 n]

private lemma putnam2010B3_bad_total (n : ℕ) (hnpos : 0 < n) (hn : n ≤ 1004) :
    putnam2010B3Total (putnam2010B3BadConfig n) = 2010 * n := by
  unfold putnam2010B3Total putnam2010B3BadConfig
  calc
    (∑ i : Fin 2010, putnam2010B3BadNat n i.1) =
        ∑ x ∈ Finset.range 2010, putnam2010B3BadNat n x := by
      simpa using
        (Fin.sum_univ_eq_sum_range (fun x : ℕ => putnam2010B3BadNat n x) 2010)
    _ = 2010 * n := putnam2010B3_badNat_sum n hnpos hn

private lemma putnam2010B3_bad_below_amount
    (n : ℕ) (hnpos : 0 < n) (hn : n ≤ 1004) (i : Fin 2010) :
    putnam2010B3BadConfig n i < putnam2010B3Amount i := by
  unfold putnam2010B3BadConfig putnam2010B3BadNat putnam2010B3Amount
  by_cases hlow : i.1 < n
  · simp [hlow]
  · by_cases hhigh : 2010 - n ≤ i.1
    · simp [hlow, hhigh]
      have h2 : 2 * n ≤ 2008 := by nlinarith
      omega
    · simp [hlow, hhigh]
      omega

private lemma putnam2010B3_bad_box0 (n : ℕ) (hnpos : 0 < n) :
    putnam2010B3BadConfig n putnam2010B3Box0 = 0 := by
  simp [putnam2010B3BadConfig, putnam2010B3BadNat, putnam2010B3Box0, hnpos]
-- Ici 1005
/--
There are $2010$ boxes labeled $B_1, B_2, \dots, B_{2010}$, and $2010n$ balls have been distributed among them, for some positive integer $n$. You may redistribute the balls by a sequence of moves, each of which consists of choosing an $i$ and moving \emph{exactly} $i$ balls from box $B_i$ into any one other box. For which values of $n$ is it possible to reach the distribution with exactly $n$ balls in each box, regardless of the initial distribution of balls?
-/
theorem putnam_2010_b3
      (n : ℕ) (hn : n > 0)
      (trans : (ℕ → Fin 2010 → ℕ) → ℕ → Prop)
      (htrans : ∀ P T, trans P T ↔ ∀ t : ℕ, t < T → ∃ i j,
            i ≠ j ∧
            P t i ≥ i.1 + 1 ∧ P (t + 1) i = P t i - (i.1 + 1) ∧ P (t + 1) j = P t j + (i.1 + 1) ∧
            ∀ k : Fin 2010, k ≠ i → k ≠ j → P (t + 1) k = P t k) :
      (∀ B, ∑ i, B i = 2010 * n → ∃ᵉ (P) (T), P 0 = B ∧ trans P T ∧ ∀ i, P T i = n)
      ↔ n ∈ putnam_2010_b3_solution :=
by
  constructor
  · intro hreachable
    change 1005 ≤ n
    by_contra hnlarge
    have hnle : n ≤ 1004 := by omega
    let B := putnam2010B3BadConfig n
    have hsum : ∑ i, B i = 2010 * n := by
      simpa [B, putnam2010B3Total] using putnam2010B3_bad_total n hn hnle
    rcases hreachable B hsum with ⟨P, T, hP0, htr, hfinal⟩
    by_cases hT : T = 0
    · have hB0 : B putnam2010B3Box0 = n := by
        have hf := hfinal putnam2010B3Box0
        simpa [hT, hP0] using hf
      have hzero : n = 0 := by
        have hb : B putnam2010B3Box0 = 0 := by
          simpa [B] using putnam2010B3_bad_box0 n hn
        omega
      omega
    · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
      have hmove := (htrans P T).mp htr 0 hTpos
      rcases hmove with ⟨i, _j, _hij, hge, _hi_next, _hj_next, _hrest⟩
      have hbelow := putnam2010B3_bad_below_amount n hn hnle i
      have hbelowB : B i < i.1 + 1 := by
        simpa [B, putnam2010B3Amount] using hbelow
      have hPi : P 0 i = B i := congrFun hP0 i
      rw [hPi] at hge
      omega
  · intro hnlarge
    change 1005 ≤ n at hnlarge
    intro B hsum
    have htotal : putnam2010B3Total B = 2010 * n := by
      simpa [putnam2010B3Total] using hsum
    have htoZero := putnam2010B3_reach_zeroConfig_of_large n B hnlarge htotal
    have htoUniform := putnam2010B3_zeroConfig_reach_uniform n
    have hrtc : Relation.ReflTransGen putnam2010B3Step B (fun _ => n) :=
      Relation.ReflTransGen.trans htoZero htoUniform
    rcases putnam2010B3_reach_of_rtc trans htrans hrtc with
      ⟨P, T, hP0, htr, hPT⟩
    refine ⟨P, T, hP0, htr, ?_⟩
    intro i
    simp [hPT]
