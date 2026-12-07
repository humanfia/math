import Mathlib

open Function Nat

section
open Classical

abbrev putnam_1996_b5_solution : ℕ → ℕ :=
  fun n : ℕ => 2 ^ ((n + 2) / 2) + 2 ^ ((n + 1) / 2) - 2

private def centralAlt : (n : ℕ) → (Fin n → ℤˣ) → Prop
  | 0, _ => True
  | 1, _ => True
  | n + 2, S => S 1 = -S 0 ∧ centralAlt n (fun i => S i.succ.succ)

private def positiveAlt : (n : ℕ) → (Fin n → ℤˣ) → Prop
  | 0, _ => True
  | n + 1, S => S 0 = 1 ∧ centralAlt n (fun i => S i.succ)

private def negativeAlt : (n : ℕ) → (Fin n → ℤˣ) → Prop
  | 0, _ => True
  | n + 1, S => S 0 = -1 ∧ centralAlt n (fun i => S i.succ)

private def putnamStep {n : ℕ} (S : Fin n → ℤˣ) (i : ℕ) : ℤ :=
  if h : i < n then (S ⟨i, h⟩ : ℤ) else 0

private def putnamPrefix {n : ℕ} (S : Fin n → ℤˣ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, putnamStep S i

private def prefixBand (lo hi : ℤ) {n : ℕ} (S : Fin n → ℤˣ) : Prop :=
  ∀ k, k ≤ n → lo ≤ putnamPrefix S k ∧ putnamPrefix S k ≤ hi

private def intervalGood {n : ℕ} (S : Fin n → ℤˣ) : Prop :=
  ∀ a b : Fin n, a ≤ b → |(∑ i ∈ Finset.Icc a b, (S i : ℤ))| ≤ 2

private lemma intUnit_bounds (u : ℤˣ) : -1 ≤ (u : ℤ) ∧ (u : ℤ) ≤ 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma intUnit_eq_one_of_nonneg {u : ℤˣ} (h : 0 ≤ (u : ℤ)) : u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · norm_num at h

private lemma intUnit_eq_neg_one_of_nonpos {u : ℤˣ} (h : (u : ℤ) ≤ 0) : u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · norm_num at h
  · rfl

private lemma intUnit_pair_cancel_of_central {u v : ℤˣ}
    (hlo : -1 ≤ (u : ℤ) + (v : ℤ)) (hhi : (u : ℤ) + (v : ℤ) ≤ 1) :
    v = -u := by
  rcases Int.units_eq_one_or u with hu | hu <;> rcases Int.units_eq_one_or v with hv | hv
  · subst u; subst v; norm_num at hhi
  · subst u; subst v; rfl
  · subst u; subst v; rfl
  · subst u; subst v; norm_num at hlo

private lemma putnamPrefix_zero {n : ℕ} (S : Fin n → ℤˣ) : putnamPrefix S 0 = 0 := by
  simp [putnamPrefix]

private lemma putnamPrefix_succ {n : ℕ} (S : Fin n → ℤˣ) {k : ℕ} (hk : k < n) :
    putnamPrefix S (k + 1) = putnamPrefix S k + (S ⟨k, hk⟩ : ℤ) := by
  simp [putnamPrefix, putnamStep, hk, Finset.sum_range_succ, add_comm]

private lemma putnamPrefix_two {n : ℕ} (S : Fin (n + 2) → ℤˣ) :
    putnamPrefix S 2 = (S 0 : ℤ) + (S 1 : ℤ) := by
  rw [putnamPrefix_succ S (k := 1) (by omega : 1 < n + 2)]
  rw [putnamPrefix_succ S (k := 0) (by omega : 0 < n + 2)]
  simp [putnamPrefix_zero]

private lemma putnamPrefix_two_cancel {n : ℕ} (S : Fin (n + 2) → ℤˣ)
    (hcancel : S 1 = -S 0) :
    putnamPrefix S 2 = 0 := by
  rw [putnamPrefix_two S]
  simp [hcancel]

private lemma putnamPrefix_tail_two {n : ℕ} (S : Fin (n + 2) → ℤˣ)
    (hcancel : S 1 = -S 0) :
    ∀ {k : ℕ}, k ≤ n →
      putnamPrefix S (k + 2) = putnamPrefix (fun i : Fin n => S i.succ.succ) k
  | 0, _ => by simp [putnamPrefix_two_cancel S hcancel, putnamPrefix_zero]
  | k + 1, hk => by
      have hklt : k < n := by omega
      have hkle : k ≤ n := by omega
      rw [show k + 1 + 2 = (k + 2) + 1 by omega]
      rw [putnamPrefix_succ S (k := k + 2) (by omega : k + 2 < n + 2)]
      rw [putnamPrefix_succ (fun i : Fin n => S i.succ.succ) (k := k) hklt]
      rw [putnamPrefix_tail_two S hcancel hkle]
      simp

private lemma putnamPrefix_tail_one {n : ℕ} (S : Fin (n + 1) → ℤˣ) :
    ∀ {k : ℕ}, k ≤ n →
      putnamPrefix S (k + 1) = (S 0 : ℤ) + putnamPrefix (fun i : Fin n => S i.succ) k
  | 0, _ => by
      rw [putnamPrefix_succ S (k := 0) (by omega : 0 < n + 1)]
      simp [putnamPrefix_zero]
  | k + 1, hk => by
      have hklt : k < n := by omega
      have hkle : k ≤ n := by omega
      rw [show k + 1 + 1 = (k + 1) + 1 by omega]
      rw [putnamPrefix_succ S (k := k + 1) (by omega : k + 1 < n + 1)]
      rw [putnamPrefix_succ (fun i : Fin n => S i.succ) (k := k) hklt]
      rw [putnamPrefix_tail_one S hkle]
      have hidx : (⟨k + 1, by omega⟩ : Fin (n + 1)) = (⟨k, hklt⟩ : Fin n).succ := by
        ext
        simp
      rw [hidx]
      abel

private def centralAltEquiv (n : ℕ) :
    {S : Fin (n + 2) → ℤˣ // centralAlt (n + 2) S} ≃
      ℤˣ × {T : Fin n → ℤˣ // centralAlt n T} where
  toFun S := ⟨S.1 0, ⟨fun i => S.1 i.succ.succ, S.2.2⟩⟩
  invFun p := ⟨fun j => Fin.cases p.1 (fun j' => Fin.cases (-p.1) (fun i => p.2.1 i) j') j, by
    constructor
    · rfl
    · exact p.2.2⟩
  left_inv S := by
    ext j
    refine Fin.cases ?h0 ?hs j
    · rfl
    · intro j'
      refine Fin.cases ?h1 ?hrest j'
      · exact congr_arg (fun u : ℤˣ => (u : ℤ)) S.2.1.symm
      · intro i
        rfl
  right_inv p := by
    cases p with
    | mk x T =>
      ext i <;> rfl

private lemma centralAlt_card (n : ℕ) :
    Fintype.card {S : Fin n → ℤˣ // centralAlt n S} = 2 ^ ((n + 1) / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (p := centralAlt 0) fun _ => trivial)]; simp
  | one => rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (p := centralAlt 1) fun _ => trivial)]; simp
  | more n ih =>
      rw [Fintype.card_congr (centralAltEquiv n)]
      simp [ih]
      have h : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      rw [h, pow_succ]
      ring

private def positiveAltEquiv (n : ℕ) :
    {S : Fin (n + 1) → ℤˣ // positiveAlt (n + 1) S} ≃
      {T : Fin n → ℤˣ // centralAlt n T} where
  toFun S := ⟨fun i => S.1 i.succ, S.2.2⟩
  invFun T := ⟨Fin.cons 1 T.1, by
    constructor
    · rfl
    · exact T.2⟩
  left_inv S := by
    ext j
    refine Fin.cases ?h0 ?hs j
    · simpa using congr_arg (fun u : ℤˣ => (u : ℤ)) S.2.1.symm
    · intro i
      rfl
  right_inv T := by
    ext i
    rfl

private def negativeAltEquiv (n : ℕ) :
    {S : Fin (n + 1) → ℤˣ // negativeAlt (n + 1) S} ≃
      {T : Fin n → ℤˣ // centralAlt n T} where
  toFun S := ⟨fun i => S.1 i.succ, S.2.2⟩
  invFun T := ⟨Fin.cons (-1) T.1, by
    constructor
    · rfl
    · exact T.2⟩
  left_inv S := by
    ext j
    refine Fin.cases ?h0 ?hs j
    · simpa using congr_arg (fun u : ℤˣ => (u : ℤ)) S.2.1.symm
    · intro i
      rfl
  right_inv T := by
    ext i
    rfl

private lemma positiveAlt_card (n : ℕ) :
    Fintype.card {S : Fin n → ℤˣ // positiveAlt n S} = 2 ^ (n / 2) := by
  cases n with
  | zero => rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (p := positiveAlt 0) fun _ => trivial)]; simp
  | succ n =>
      rw [Fintype.card_congr (positiveAltEquiv n), centralAlt_card]

private lemma negativeAlt_card (n : ℕ) :
    Fintype.card {S : Fin n → ℤˣ // negativeAlt n S} = 2 ^ (n / 2) := by
  cases n with
  | zero => rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (p := negativeAlt 0) fun _ => trivial)]; simp
  | succ n =>
      rw [Fintype.card_congr (negativeAltEquiv n), centralAlt_card]

private lemma centralAlt_prefixBand (n : ℕ) :
    ∀ S : Fin n → ℤˣ, centralAlt n S → prefixBand (-1) 1 S := by
  induction n using Nat.twoStepInduction with
  | zero =>
      intro S h k hk
      have hk0 : k = 0 := by omega
      subst k
      simp [putnamPrefix_zero]
  | one =>
      intro S h k hk
      interval_cases k
      · simp [putnamPrefix_zero]
      · rw [putnamPrefix_succ S (k := 0) (by omega : 0 < 1)]
        simp [putnamPrefix_zero, intUnit_bounds]
  | more n ih =>
      intro S h k hk
      rcases h with ⟨hcancel, htail⟩
      rcases k with _ | k
      · simp [putnamPrefix_zero]
      rcases k with _ | k
      · rw [putnamPrefix_succ S (k := 0) (by omega : 0 < n + 2)]
        simp [putnamPrefix_zero, intUnit_bounds]
      · have hk' : k ≤ n := by omega
        rw [putnamPrefix_tail_two S hcancel hk']
        exact ih (fun i : Fin n => S i.succ.succ) htail k hk'

private lemma positiveAlt_prefixBand (n : ℕ) :
    ∀ S : Fin n → ℤˣ, positiveAlt n S → prefixBand 0 2 S := by
  cases n with
  | zero =>
      intro S h k hk
      have hk0 : k = 0 := by omega
      subst k
      simp [putnamPrefix_zero]
  | succ n =>
      intro S h k hk
      rcases h with ⟨h0, htail⟩
      rcases k with _ | k
      · simp [putnamPrefix_zero]
      · have hk' : k ≤ n := by omega
        have ht := centralAlt_prefixBand n (fun i : Fin n => S i.succ) htail k hk'
        rw [putnamPrefix_tail_one S hk']
        have h0z : (S 0 : ℤ) = 1 := by simpa using congr_arg (fun u : ℤˣ => (u : ℤ)) h0
        omega

private lemma negativeAlt_prefixBand (n : ℕ) :
    ∀ S : Fin n → ℤˣ, negativeAlt n S → prefixBand (-2) 0 S := by
  cases n with
  | zero =>
      intro S h k hk
      have hk0 : k = 0 := by omega
      subst k
      simp [putnamPrefix_zero]
  | succ n =>
      intro S h k hk
      rcases h with ⟨h0, htail⟩
      rcases k with _ | k
      · simp [putnamPrefix_zero]
      · have hk' : k ≤ n := by omega
        have ht := centralAlt_prefixBand n (fun i : Fin n => S i.succ) htail k hk'
        rw [putnamPrefix_tail_one S hk']
        have h0z : (S 0 : ℤ) = -1 := by simpa using congr_arg (fun u : ℤˣ => (u : ℤ)) h0
        omega

private lemma prefixBand_centralAlt (n : ℕ) :
    ∀ S : Fin n → ℤˣ, prefixBand (-1) 1 S → centralAlt n S := by
  induction n using Nat.twoStepInduction with
  | zero => intro S h; trivial
  | one => intro S h; trivial
  | more n ih =>
      intro S hband
      have h2 := hband 2 (by omega : 2 ≤ n + 2)
      rw [putnamPrefix_two S] at h2
      have hcancel : S 1 = -S 0 := intUnit_pair_cancel_of_central h2.1 h2.2
      constructor
      · exact hcancel
      · apply ih
        intro k hk
        have hk2 : k + 2 ≤ n + 2 := by omega
        have hb := hband (k + 2) hk2
        rw [putnamPrefix_tail_two S hcancel hk] at hb
        exact hb

private lemma prefixBand_positiveAlt (n : ℕ) :
    ∀ S : Fin n → ℤˣ, prefixBand 0 2 S → positiveAlt n S := by
  cases n with
  | zero => intro S h; trivial
  | succ n =>
      intro S hband
      have h1 := hband 1 (by omega : 1 ≤ n + 1)
      rw [putnamPrefix_succ S (k := 0) (by omega : 0 < n + 1)] at h1
      simp [putnamPrefix_zero] at h1
      have h0 : S 0 = 1 := intUnit_eq_one_of_nonneg h1.1
      constructor
      · exact h0
      · apply prefixBand_centralAlt n
        intro k hk
        have hk1 : k + 1 ≤ n + 1 := by omega
        have hb := hband (k + 1) hk1
        rw [putnamPrefix_tail_one S hk] at hb
        have h0z : (S 0 : ℤ) = 1 := by simpa using congr_arg (fun u : ℤˣ => (u : ℤ)) h0
        omega

private lemma prefixBand_negativeAlt (n : ℕ) :
    ∀ S : Fin n → ℤˣ, prefixBand (-2) 0 S → negativeAlt n S := by
  cases n with
  | zero => intro S h; trivial
  | succ n =>
      intro S hband
      have h1 := hband 1 (by omega : 1 ≤ n + 1)
      rw [putnamPrefix_succ S (k := 0) (by omega : 0 < n + 1)] at h1
      simp [putnamPrefix_zero] at h1
      have h0 : S 0 = -1 := intUnit_eq_neg_one_of_nonpos h1.2
      constructor
      · exact h0
      · apply prefixBand_centralAlt n
        intro k hk
        have hk1 : k + 1 ≤ n + 1 := by omega
        have hb := hband (k + 1) hk1
        rw [putnamPrefix_tail_one S hk] at hb
        have h0z : (S 0 : ℤ) = -1 := by simpa using congr_arg (fun u : ℤˣ => (u : ℤ)) h0
        omega

private lemma putnamPrefix_interval {n : ℕ} (S : Fin n → ℤˣ)
    {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≤ b) :
    (∑ i ∈ Finset.Icc (⟨a, ha⟩ : Fin n) (⟨b, hb⟩ : Fin n), (S i : ℤ)) =
      putnamPrefix S (b + 1) - putnamPrefix S a := by
  have hmap :
      (∑ i ∈ Finset.Icc (⟨a, ha⟩ : Fin n) (⟨b, hb⟩ : Fin n), (S i : ℤ)) =
        ∑ k ∈ Finset.Icc a b, putnamStep S k := by
    calc
      (∑ i ∈ Finset.Icc (⟨a, ha⟩ : Fin n) (⟨b, hb⟩ : Fin n), (S i : ℤ))
          = ∑ k ∈ (Finset.Icc (⟨a, ha⟩ : Fin n) (⟨b, hb⟩ : Fin n)).map Fin.valEmbedding,
              putnamStep S k := by
              rw [Finset.sum_map]
              refine Finset.sum_congr rfl ?_
              intro i hi_mem
              simp [putnamStep]
          _ = ∑ k ∈ Finset.Icc a b, putnamStep S k := by
              rw [Fin.map_valEmbedding_Icc]
  rw [hmap]
  rw [← Finset.Ico_add_one_right_eq_Icc]
  exact Finset.sum_Ico_eq_sub (fun k => putnamStep S k) (Nat.le_succ_of_le hab)

private lemma prefixBand_intervalGood {n : ℕ} {S : Fin n → ℤˣ} {lo hi : ℤ}
    (hband : prefixBand lo hi S) (hlen : hi - lo ≤ 2) : intervalGood S := by
  intro a b hab
  rw [putnamPrefix_interval S a.2 b.2 (by exact_mod_cast hab)]
  have ha := hband a.val (by omega : a.val ≤ n)
  have hb := hband (b.val + 1) (by omega : b.val + 1 ≤ n)
  exact abs_le.mpr ⟨by omega, by omega⟩

private lemma intervalGood_prefix_abs {n : ℕ} {S : Fin n → ℤˣ}
    (hgood : intervalGood S) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    |putnamPrefix S j - putnamPrefix S i| ≤ 2 := by
  by_cases hij : i = j
  · subst j
    simp
  · by_cases hlt : i < j
    · have ha : i < n := by omega
      have hb : j - 1 < n := by omega
      have hab : i ≤ j - 1 := by omega
      have hfin : (⟨i, ha⟩ : Fin n) ≤ ⟨j - 1, hb⟩ := by exact_mod_cast hab
      have h := hgood ⟨i, ha⟩ ⟨j - 1, hb⟩ hfin
      rw [putnamPrefix_interval S ha hb hab] at h
      have hjrw : j - 1 + 1 = j := by omega
      simpa [hjrw] using h
    · have ha : j < n := by omega
      have hb : i - 1 < n := by omega
      have hab : j ≤ i - 1 := by omega
      have hfin : (⟨j, ha⟩ : Fin n) ≤ ⟨i - 1, hb⟩ := by exact_mod_cast hab
      have h := hgood ⟨j, ha⟩ ⟨i - 1, hb⟩ hfin
      rw [putnamPrefix_interval S ha hb hab] at h
      have hirw : i - 1 + 1 = i := by omega
      have h' : |putnamPrefix S i - putnamPrefix S j| ≤ 2 := by simpa [hirw] using h
      simpa [abs_sub_comm] using h'

private lemma intervalGood_prefixBand_or {n : ℕ} {S : Fin n → ℤˣ}
    (hgood : intervalGood S) :
    prefixBand 0 2 S ∨ prefixBand (-2) 0 S ∨ prefixBand (-1) 1 S := by
  classical
  by_cases hnonneg : ∀ k, k ≤ n → 0 ≤ putnamPrefix S k
  · left
    intro k hk
    have hdist := intervalGood_prefix_abs hgood (i := 0) (j := k) (by omega) hk
    rw [putnamPrefix_zero] at hdist
    have hb := abs_le.mp hdist
    exact ⟨hnonneg k hk, by omega⟩
  · right
    push_neg at hnonneg
    obtain ⟨kneg, hkneg, hneglt⟩ := hnonneg
    have hnegle : putnamPrefix S kneg ≤ -1 := by omega
    by_cases hnonpos : ∀ k, k ≤ n → putnamPrefix S k ≤ 0
    · left
      intro k hk
      have hdist := intervalGood_prefix_abs hgood (i := 0) (j := k) (by omega) hk
      rw [putnamPrefix_zero] at hdist
      have hb := abs_le.mp hdist
      exact ⟨by omega, hnonpos k hk⟩
    · right
      push_neg at hnonpos
      obtain ⟨kpos, hkpos, hposlt⟩ := hnonpos
      have hposge : 1 ≤ putnamPrefix S kpos := by omega
      intro k hk
      have hupperdist := intervalGood_prefix_abs hgood (i := kneg) (j := k) hkneg hk
      have hupper := (abs_le.mp hupperdist).2
      have hlowerdist := intervalGood_prefix_abs hgood (i := k) (j := kpos) hk hkpos
      have hlower := (abs_le.mp hlowerdist).2
      exact ⟨by omega, by omega⟩

private lemma intervalGood_alt_iff {n : ℕ} {S : Fin n → ℤˣ} :
    intervalGood S ↔ positiveAlt n S ∨ negativeAlt n S ∨ centralAlt n S := by
  constructor
  · intro hgood
    rcases intervalGood_prefixBand_or hgood with hpos | hneg | hcent
    · exact Or.inl (prefixBand_positiveAlt n S hpos)
    · exact Or.inr (Or.inl (prefixBand_negativeAlt n S hneg))
    · exact Or.inr (Or.inr (prefixBand_centralAlt n S hcent))
  · intro h
    rcases h with hpos | hneg | hcent
    · exact prefixBand_intervalGood (positiveAlt_prefixBand n S hpos) (by norm_num)
    · exact prefixBand_intervalGood (negativeAlt_prefixBand n S hneg) (by norm_num)
    · exact prefixBand_intervalGood (centralAlt_prefixBand n S hcent) (by norm_num)

private lemma positive_negative_card_succ (n : ℕ) :
    Fintype.card {S : Fin (n + 1) → ℤˣ // positiveAlt (n + 1) S ∧ negativeAlt (n + 1) S} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  constructor
  intro S
  rcases S.2 with ⟨hP, hN⟩
  have hP0 := hP.1
  have hN0 := hN.1
  have hPz : (S.1 0 : ℤ) = 1 := by simpa using congr_arg (fun u : ℤˣ => (u : ℤ)) hP0
  have hNz : (S.1 0 : ℤ) = -1 := by simpa using congr_arg (fun u : ℤˣ => (u : ℤ)) hN0
  omega

private def posCentralEquiv (n : ℕ) :
    {S : Fin (n + 1) → ℤˣ // positiveAlt (n + 1) S ∧ centralAlt (n + 1) S} ≃
      {T : Fin n → ℤˣ // negativeAlt n T ∧ centralAlt n T} where
  toFun S := by
    refine ⟨fun i => S.1 i.succ, ?_⟩
    rcases S.2 with ⟨hP, hC⟩
    constructor
    · cases n with
      | zero => trivial
      | succ m =>
          rcases hP with ⟨hS0, _hTailCentral⟩
          rcases hC with ⟨hcancel, htail2⟩
          constructor
          · change S.1 1 = -1
            rw [hcancel, hS0]
          · exact htail2
    · exact hP.2
  invFun T := by
    refine ⟨Fin.cons 1 T.1, ?_⟩
    constructor
    · constructor
      · rfl
      · exact T.2.2
    · cases n with
      | zero => trivial
      | succ m =>
          constructor
          · change T.1 0 = -1
            exact T.2.1.1
          · exact T.2.1.2
  left_inv S := by
    ext j
    refine Fin.cases ?h0 ?hs j
    · have h0 := S.2.1.1
      simpa using congr_arg (fun u : ℤˣ => (u : ℤ)) h0.symm
    · intro i
      rfl
  right_inv T := by
    ext i
    rfl

private def negCentralEquiv (n : ℕ) :
    {S : Fin (n + 1) → ℤˣ // negativeAlt (n + 1) S ∧ centralAlt (n + 1) S} ≃
      {T : Fin n → ℤˣ // positiveAlt n T ∧ centralAlt n T} where
  toFun S := by
    refine ⟨fun i => S.1 i.succ, ?_⟩
    rcases S.2 with ⟨hN, hC⟩
    constructor
    · cases n with
      | zero => trivial
      | succ m =>
          rcases hN with ⟨hS0, _hTailCentral⟩
          rcases hC with ⟨hcancel, htail2⟩
          constructor
          · change S.1 1 = 1
            rw [hcancel, hS0]
            norm_num
          · exact htail2
    · exact hN.2
  invFun T := by
    refine ⟨Fin.cons (-1) T.1, ?_⟩
    constructor
    · constructor
      · rfl
      · exact T.2.2
    · cases n with
      | zero => trivial
      | succ m =>
          constructor
          · change T.1 0 = 1
            exact T.2.1.1
          · exact T.2.1.2
  left_inv S := by
    ext j
    refine Fin.cases ?h0 ?hs j
    · have h0 := S.2.1.1
      simpa using congr_arg (fun u : ℤˣ => (u : ℤ)) h0.symm
    · intro i
      rfl
  right_inv T := by
    ext i
    rfl

private lemma pos_neg_central_card : ∀ n : ℕ,
    Fintype.card {S : Fin n → ℤˣ // positiveAlt n S ∧ centralAlt n S} = 1 ∧
    Fintype.card {S : Fin n → ℤˣ // negativeAlt n S ∧ centralAlt n S} = 1
  | 0 => by simp [positiveAlt, negativeAlt, centralAlt]
  | n + 1 => by
      constructor
      · rw [Fintype.card_congr (posCentralEquiv n)]
        exact (pos_neg_central_card n).2
      · rw [Fintype.card_congr (negCentralEquiv n)]
        exact (pos_neg_central_card n).1

private lemma card_or_three {α : Type} [Fintype α] [DecidableEq α]
    (p q r : α → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    {A B C : ℕ}
    (hp : Fintype.card {x : α // p x} = A)
    (hq : Fintype.card {x : α // q x} = B)
    (hr : Fintype.card {x : α // r x} = C)
    (hpq : Fintype.card {x : α // p x ∧ q x} = 0)
    (hpr : Fintype.card {x : α // p x ∧ r x} = 1)
    (hqr : Fintype.card {x : α // q x ∧ r x} = 1) :
    Fintype.card {x : α // p x ∨ q x ∨ r x} = A + B + C - 2 := by
  classical
  let P : Finset α := Finset.univ.filter p
  let Q : Finset α := Finset.univ.filter q
  let R : Finset α := Finset.univ.filter r
  have hmain : Fintype.card {x : α // p x ∨ q x ∨ r x} = (P ∪ Q ∪ R).card := by
    rw [Fintype.card_subtype]
    simp only [P, Q, R]
    rw [Finset.filter_or, Finset.filter_or, Finset.union_assoc]
  have hPcard : P.card = A := by
    rw [← hp]
    rw [Fintype.card_subtype]
  have hQcard : Q.card = B := by
    rw [← hq]
    rw [Fintype.card_subtype]
  have hRcard : R.card = C := by
    rw [← hr]
    rw [Fintype.card_subtype]
  have hPQcard : (P ∩ Q).card = 0 := by
    rw [← hpq]
    rw [Fintype.card_subtype]
    simp only [P, Q]
    rw [Finset.filter_and]
  have hPRcard : (P ∩ R).card = 1 := by
    rw [← hpr]
    rw [Fintype.card_subtype]
    simp only [P, R]
    rw [Finset.filter_and]
  have hQRcard : (Q ∩ R).card = 1 := by
    rw [← hqr]
    rw [Fintype.card_subtype]
    simp only [Q, R]
    rw [Finset.filter_and]
  have hPRQRcard : ((P ∩ R) ∩ (Q ∩ R)).card = 0 := by
    have hsub : (P ∩ R) ∩ (Q ∩ R) ⊆ P ∩ Q := by
      intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hx.1.1, hx.2.1⟩
    have hle := Finset.card_le_card hsub
    omega
  have hURcard : ((P ∪ Q) ∩ R).card = 2 := by
    have hUR_eq : (P ∪ Q) ∩ R = (P ∩ R) ∪ (Q ∩ R) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    rw [hUR_eq, Finset.card_union, hPRcard, hQRcard, hPRQRcard]
  rw [hmain]
  rw [Finset.card_union]
  rw [Finset.card_union]
  rw [hPcard, hQcard, hRcard, hPQcard, hURcard]
  omega

private lemma altUnion_card (n : ℕ) :
    Fintype.card {S : Fin n → ℤˣ // positiveAlt n S ∨ negativeAlt n S ∨ centralAlt n S} =
      2 ^ ((n + 2) / 2) + 2 ^ ((n + 1) / 2) - 2 := by
  classical
  cases n with
  | zero => simp [positiveAlt, negativeAlt, centralAlt]
  | succ m =>
      have hp :
          Fintype.card {S : Fin (m + 1) → ℤˣ // positiveAlt (m + 1) S} =
            2 ^ ((m + 1) / 2) := by
        rw [Fintype.card_eq_nat_card]
        have h := positiveAlt_card (m + 1)
        rw [Fintype.card_eq_nat_card] at h
        exact h
      have hn :
          Fintype.card {S : Fin (m + 1) → ℤˣ // negativeAlt (m + 1) S} =
            2 ^ ((m + 1) / 2) := by
        rw [Fintype.card_eq_nat_card]
        have h := negativeAlt_card (m + 1)
        rw [Fintype.card_eq_nat_card] at h
        exact h
      have hc :
          Fintype.card {S : Fin (m + 1) → ℤˣ // centralAlt (m + 1) S} =
            2 ^ ((m + 1 + 1) / 2) := by
        rw [Fintype.card_eq_nat_card]
        have h := centralAlt_card (m + 1)
        rw [Fintype.card_eq_nat_card] at h
        exact h
      have hpn :
          Fintype.card {S : Fin (m + 1) → ℤˣ //
              positiveAlt (m + 1) S ∧ negativeAlt (m + 1) S} = 0 := by
        rw [Fintype.card_eq_nat_card]
        have h := positive_negative_card_succ m
        rw [Fintype.card_eq_nat_card] at h
        exact h
      have hpc :
          Fintype.card {S : Fin (m + 1) → ℤˣ //
              positiveAlt (m + 1) S ∧ centralAlt (m + 1) S} = 1 := by
        rw [Fintype.card_eq_nat_card]
        have h := (pos_neg_central_card (m + 1)).1
        rw [Fintype.card_eq_nat_card] at h
        exact h
      have hnc :
          Fintype.card {S : Fin (m + 1) → ℤˣ //
              negativeAlt (m + 1) S ∧ centralAlt (m + 1) S} = 1 := by
        rw [Fintype.card_eq_nat_card]
        have h := (pos_neg_central_card (m + 1)).2
        rw [Fintype.card_eq_nat_card] at h
        exact h
      have hcard :
          Fintype.card {S : Fin (m + 1) → ℤˣ //
              positiveAlt (m + 1) S ∨ negativeAlt (m + 1) S ∨ centralAlt (m + 1) S} =
            2 ^ ((m + 1) / 2) + 2 ^ ((m + 1) / 2) + 2 ^ ((m + 1 + 1) / 2) - 2 :=
        card_or_three
          (positiveAlt (m + 1)) (negativeAlt (m + 1)) (centralAlt (m + 1))
          hp hn hc hpn hpc hnc
      have hdiv : (m + 1 + 2) / 2 = (m + 1) / 2 + 1 := by omega
      have harith :
          2 ^ ((m + 1) / 2) + 2 ^ ((m + 1) / 2) + 2 ^ ((m + 1 + 1) / 2) - 2 =
            2 ^ ((m + 1 + 2) / 2) + 2 ^ ((m + 1 + 1) / 2) - 2 := by
        rw [hdiv, pow_succ]
        ring_nf
      have hcardNat := hcard
      rw [Fintype.card_eq_nat_card] at hcardNat
      rw [Fintype.card_eq_nat_card]
      exact hcardNat.trans harith

end

/--
Given a finite string $S$ of symbols $X$ and $O$, we write $\Delta(S)$ for the number of $X$'s in $S$ minus the number of $O$'s. For example, $\Delta(XOOXOOX)=-1$. We call a string $S$ \emph{balanced} if every substring $T$ of (consecutive symbols of) $S$ has $-2 \leq \Delta(T) \leq 2$. Thus, $XOOXOOX$ is not balanced, since it contains the substring $OOXOO$. Find, with proof, the number of balanced strings of length $n$.
-/
theorem putnam_1996_b5
    (n : ℕ)
    (Δ : (Fin n → ℤˣ) → Fin n → Fin n → ℤ)
    (balanced : (Fin n → ℤˣ) → Prop)
    (hΔ : ∀ S, ∀ a b, a ≤ b → Δ S a b = ∑ i ∈ Finset.Icc a b, (S i : ℤ))
    (hbalanced : ∀ S, balanced S ↔ ∀ a b, a ≤ b → |Δ S a b| ≤ 2) :
    {S : Fin n → ℤˣ | balanced S}.ncard = putnam_1996_b5_solution n :=
  by
  classical
  have hbalanced_interval : ∀ S : Fin n → ℤˣ, balanced S ↔ intervalGood S := by
    intro S
    rw [hbalanced S]
    constructor
    · intro h a b hab
      simpa [hΔ S a b hab] using h a b hab
    · intro h a b hab
      simpa [hΔ S a b hab] using h a b hab
  calc
    {S : Fin n → ℤˣ | balanced S}.ncard
        = Fintype.card {S : Fin n → ℤˣ // balanced S} := by
            rw [Set.ncard_eq_toFinset_card']
            simp [Fintype.card_subtype]
    _ = Fintype.card {S : Fin n → ℤˣ // intervalGood S} :=
        Fintype.card_congr <|
          Equiv.subtypeEquiv (Equiv.refl (Fin n → ℤˣ)) (fun S => hbalanced_interval S)
    _ = Fintype.card {S : Fin n → ℤˣ //
          positiveAlt n S ∨ negativeAlt n S ∨ centralAlt n S} :=
        Fintype.card_congr <|
          Equiv.subtypeEquiv (Equiv.refl (Fin n → ℤˣ)) (fun S => intervalGood_alt_iff)
    _ = putnam_1996_b5_solution n := by
        rw [Fintype.card_eq_nat_card]
        have h := altUnion_card n
        rw [Fintype.card_eq_nat_card] at h
        simpa [putnam_1996_b5_solution] using h
