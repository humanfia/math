import Mathlib

open Topology Filter

private abbrev Putnam2019B1Pt := Fin 2 → ℤ

private def Putnam2019B1Pt.mk (x y : ℤ) : Putnam2019B1Pt :=
  fun i => if i = 0 then x else y

@[simp] private lemma Putnam2019B1Pt.mk_zero (x y : ℤ) :
    Putnam2019B1Pt.mk x y 0 = x := by
  simp [Putnam2019B1Pt.mk]

@[simp] private lemma Putnam2019B1Pt.mk_one (x y : ℤ) :
    Putnam2019B1Pt.mk x y 1 = y := by
  simp [Putnam2019B1Pt.mk]

private def Putnam2019B1Pt.qnorm (p : Putnam2019B1Pt) : ℤ :=
  p 0 ^ 2 + p 1 ^ 2

private def Putnam2019B1Pt.rot (p : Putnam2019B1Pt) : Putnam2019B1Pt :=
  Putnam2019B1Pt.mk (-(p 1)) (p 0)

private def Putnam2019B1Pt.transSquare (p : Putnam2019B1Pt) : Finset Putnam2019B1Pt :=
  {0, p, p + Putnam2019B1Pt.rot p, Putnam2019B1Pt.rot p}

@[simp] private lemma Putnam2019B1Pt.rot_zero (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.rot p 0 = -p 1 := by
  simp [Putnam2019B1Pt.rot]

@[simp] private lemma Putnam2019B1Pt.rot_one (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.rot p 1 = p 0 := by
  simp [Putnam2019B1Pt.rot]

private def Putnam2019B1Pt.base : ℕ → Putnam2019B1Pt
  | 0 => Putnam2019B1Pt.mk 1 0
  | 1 => Putnam2019B1Pt.mk 1 1
  | k + 2 => fun i => 2 * Putnam2019B1Pt.base k i

private def Putnam2019B1Pt.shell (k : ℕ) : Finset Putnam2019B1Pt :=
  {Putnam2019B1Pt.base k, Putnam2019B1Pt.rot (Putnam2019B1Pt.base k),
    -Putnam2019B1Pt.base k, -Putnam2019B1Pt.rot (Putnam2019B1Pt.base k)}

@[simp] private lemma Putnam2019B1Pt.qnorm_mk (x y : ℤ) :
    Putnam2019B1Pt.qnorm (Putnam2019B1Pt.mk x y) = x ^ 2 + y ^ 2 := by
  rfl

@[simp] private lemma Putnam2019B1Pt.qnorm_rot (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.qnorm (Putnam2019B1Pt.rot p) = Putnam2019B1Pt.qnorm p := by
  simp [Putnam2019B1Pt.qnorm, Putnam2019B1Pt.rot, pow_two, add_comm]

@[simp] private lemma Putnam2019B1Pt.qnorm_neg (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.qnorm (-p) = Putnam2019B1Pt.qnorm p := by
  simp [Putnam2019B1Pt.qnorm, pow_two]

@[simp] private lemma Putnam2019B1Pt.qnorm_zero :
    Putnam2019B1Pt.qnorm 0 = 0 := by
  simp [Putnam2019B1Pt.qnorm]

@[simp] private lemma Putnam2019B1Pt.rot_add (p q : Putnam2019B1Pt) :
    Putnam2019B1Pt.rot (p + q) = Putnam2019B1Pt.rot p + Putnam2019B1Pt.rot q := by
  ext i
  fin_cases i <;> simp [Putnam2019B1Pt.rot, Putnam2019B1Pt.mk] <;> ring

@[simp] private lemma Putnam2019B1Pt.rot_neg (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.rot (-p) = -Putnam2019B1Pt.rot p := by
  ext i
  fin_cases i <;> simp [Putnam2019B1Pt.rot, Putnam2019B1Pt.mk]

@[simp] private lemma Putnam2019B1Pt.rot_rot (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.rot (Putnam2019B1Pt.rot p) = -p := by
  ext i
  fin_cases i <;> simp [Putnam2019B1Pt.rot, Putnam2019B1Pt.mk]

private lemma Putnam2019B1Pt.qnorm_add_rot (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.qnorm (p + Putnam2019B1Pt.rot p) =
      2 * Putnam2019B1Pt.qnorm p := by
  simp [Putnam2019B1Pt.qnorm]
  ring

private lemma Putnam2019B1Pt.qnorm_sub_rot (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.qnorm (p - Putnam2019B1Pt.rot p) =
      2 * Putnam2019B1Pt.qnorm p := by
  simp [Putnam2019B1Pt.qnorm]
  ring

private lemma Putnam2019B1Pt.qnorm_eq_zero_of_eq_rot
    {p : Putnam2019B1Pt} (h : p = Putnam2019B1Pt.rot p) :
    Putnam2019B1Pt.qnorm p = 0 := by
  have h0 : p 0 = -p 1 := by simpa using congrFun h 0
  have h1 : p 1 = p 0 := by simpa using congrFun h 1
  dsimp [Putnam2019B1Pt.qnorm]
  nlinarith

private lemma Putnam2019B1Pt.qnorm_eq_zero_of_eq_neg
    {p : Putnam2019B1Pt} (h : p = -p) :
    Putnam2019B1Pt.qnorm p = 0 := by
  have h0 : p 0 = -p 0 := by simpa using congrFun h 0
  have h1 : p 1 = -p 1 := by simpa using congrFun h 1
  dsimp [Putnam2019B1Pt.qnorm]
  nlinarith

private lemma Putnam2019B1Pt.qnorm_eq_zero_of_eq_neg_rot
    {p : Putnam2019B1Pt} (h : p = -Putnam2019B1Pt.rot p) :
    Putnam2019B1Pt.qnorm p = 0 := by
  have h0 : p 0 = p 1 := by simpa using congrFun h 0
  have h1 : p 1 = -p 0 := by simpa using congrFun h 1
  dsimp [Putnam2019B1Pt.qnorm]
  nlinarith

private lemma Putnam2019B1Pt.eq_zero_of_qnorm_eq_zero
    {p : Putnam2019B1Pt} (h : Putnam2019B1Pt.qnorm p = 0) :
    p = 0 := by
  have h0sq : p 0 ^ 2 = 0 := by
    dsimp [Putnam2019B1Pt.qnorm] at h
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have h1sq : p 1 ^ 2 = 0 := by
    dsimp [Putnam2019B1Pt.qnorm] at h
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  ext i
  fin_cases i
  · simpa using sq_eq_zero_iff.mp h0sq
  · simpa using sq_eq_zero_iff.mp h1sq

private lemma Putnam2019B1Pt.qnorm_eq_zero_iff (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.qnorm p = 0 ↔ p = 0 :=
  ⟨Putnam2019B1Pt.eq_zero_of_qnorm_eq_zero, by rintro rfl; simp⟩

private lemma Putnam2019B1Pt.rot_eq_zero_iff (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.rot p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hq : Putnam2019B1Pt.qnorm p = 0 := by
      simpa using congrArg Putnam2019B1Pt.qnorm h
    exact Putnam2019B1Pt.eq_zero_of_qnorm_eq_zero hq
  · rintro rfl
    ext i
    fin_cases i <;> simp [Putnam2019B1Pt.rot, Putnam2019B1Pt.mk]

private lemma Putnam2019B1Pt.eq_zero_of_add_rot_eq_self
    {p : Putnam2019B1Pt} (h : p = p + Putnam2019B1Pt.rot p) :
    p = 0 := by
  have h0 : p 1 = 0 := by simpa using congrFun h 0
  have h1 : p 0 = 0 := by simpa using congrFun h 1
  ext i
  fin_cases i <;> simp [h0, h1]

private lemma Putnam2019B1Pt.eq_zero_of_add_rot_eq_rot
    {p : Putnam2019B1Pt} (h : p + Putnam2019B1Pt.rot p = Putnam2019B1Pt.rot p) :
    p = 0 := by
  have h0 : p 0 = 0 := by simpa using congrFun h 0
  have h1 : p 1 = 0 := by simpa using congrFun h 1
  ext i
  fin_cases i <;> simp [h0, h1]

private lemma Putnam2019B1Pt.qnorm_base :
    ∀ k : ℕ, Putnam2019B1Pt.qnorm (Putnam2019B1Pt.base k) = (2 : ℤ) ^ k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => norm_num [Putnam2019B1Pt.base, Putnam2019B1Pt.qnorm]
  | one => norm_num [Putnam2019B1Pt.base, Putnam2019B1Pt.qnorm]
  | more k ih _ =>
      calc
        Putnam2019B1Pt.qnorm (Putnam2019B1Pt.base (k + 2))
            = 4 * Putnam2019B1Pt.qnorm (Putnam2019B1Pt.base k) := by
          simp [Putnam2019B1Pt.base, Putnam2019B1Pt.qnorm]
          ring
        _ = 4 * (2 : ℤ) ^ k := by rw [ih]
        _ = (2 : ℤ) ^ (k + 2) := by ring_nf

private lemma Putnam2019B1Pt.even_coords_of_four_dvd_qnorm
    {p : Putnam2019B1Pt} (h : (4 : ℤ) ∣ Putnam2019B1Pt.qnorm p) :
    Even (p 0) ∧ Even (p 1) := by
  dsimp [Putnam2019B1Pt.qnorm] at h
  have h2 : Even ((p 0) ^ 2 + (p 1) ^ 2) := by
    rcases h with ⟨z, hz⟩
    use 2 * z
    omega
  have hxy : Even (p 0) ↔ Even (p 1) := by
    rw [Int.even_add] at h2
    rw [Int.even_pow' (by norm_num : 2 ≠ 0), Int.even_pow' (by norm_num : 2 ≠ 0)] at h2
    exact ⟨fun hx => by simpa [hx] using h2, fun hy => by simpa [hy] using h2⟩
  by_contra hn
  push_neg at hn
  have hxodd : Odd (p 0) := Int.not_even_iff_odd.mp (fun hx => (Int.not_even_iff_odd.mpr (hn hx)) (hxy.mp hx))
  have hyodd : Odd (p 1) := Int.not_even_iff_odd.mp (fun hy => (Int.not_even_iff_odd.mpr (hn (hxy.mpr hy))) hy)
  rcases hxodd with ⟨a, ha⟩
  rcases hyodd with ⟨b, hb⟩
  rcases h with ⟨z, hz⟩
  rw [ha, hb] at hz
  ring_nf at hz
  omega

private lemma Putnam2019B1Pt.four_dvd_pow_two_add_two (k : ℕ) :
    (4 : ℤ) ∣ (2 : ℤ) ^ (k + 2) := by
  refine ⟨(2 : ℤ) ^ k, ?_⟩
  ring_nf

private lemma Putnam2019B1Pt.ext_mk (p : Putnam2019B1Pt) :
    p = Putnam2019B1Pt.mk (p 0) (p 1) := by
  ext i
  fin_cases i <;> simp

private lemma Putnam2019B1Pt.qnorm_pow_two_mem_shell :
    ∀ (k : ℕ) (p : Putnam2019B1Pt),
      Putnam2019B1Pt.qnorm p = (2 : ℤ) ^ k → p ∈ Putnam2019B1Pt.shell k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
      intro p h
      dsimp [Putnam2019B1Pt.qnorm] at h
      have hxle : p 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1)]
      have hyle : p 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 0)]
      have hxlo : -1 ≤ p 0 := by nlinarith [sq_nonneg (p 0 + 1)]
      have hxhi : p 0 ≤ 1 := by nlinarith [sq_nonneg (p 0 - 1)]
      have hylo : -1 ≤ p 1 := by nlinarith [sq_nonneg (p 1 + 1)]
      have hyhi : p 1 ≤ 1 := by nlinarith [sq_nonneg (p 1 - 1)]
      have hx : p 0 = -1 ∨ p 0 = 0 ∨ p 0 = 1 := by omega
      have hy : p 1 = -1 ∨ p 1 = 0 ∨ p 1 = 1 := by omega
      rw [Putnam2019B1Pt.ext_mk p]
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
        rw [hx, hy] at h ⊢ <;> norm_num at h <;>
        try norm_num [Putnam2019B1Pt.shell, Putnam2019B1Pt.base,
          Putnam2019B1Pt.rot, Putnam2019B1Pt.mk, funext_iff]
  | one =>
      intro p h
      dsimp [Putnam2019B1Pt.qnorm] at h
      have hxle : p 0 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (p 1)]
      have hyle : p 1 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (p 0)]
      have hxlo : -1 ≤ p 0 := by nlinarith [sq_nonneg (p 0 + 1)]
      have hxhi : p 0 ≤ 1 := by nlinarith [sq_nonneg (p 0 - 1)]
      have hylo : -1 ≤ p 1 := by nlinarith [sq_nonneg (p 1 + 1)]
      have hyhi : p 1 ≤ 1 := by nlinarith [sq_nonneg (p 1 - 1)]
      have hx : p 0 = -1 ∨ p 0 = 0 ∨ p 0 = 1 := by omega
      have hy : p 1 = -1 ∨ p 1 = 0 ∨ p 1 = 1 := by omega
      rw [Putnam2019B1Pt.ext_mk p]
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
        rw [hx, hy] at h ⊢ <;> norm_num at h <;>
        try norm_num [Putnam2019B1Pt.shell, Putnam2019B1Pt.base,
          Putnam2019B1Pt.rot, Putnam2019B1Pt.mk, funext_iff]
  | more k ih _ =>
      intro p h
      have h4 : (4 : ℤ) ∣ Putnam2019B1Pt.qnorm p := by
        rw [h]
        exact Putnam2019B1Pt.four_dvd_pow_two_add_two k
      obtain ⟨hx, hy⟩ := Putnam2019B1Pt.even_coords_of_four_dvd_qnorm h4
      rcases hx with ⟨x, hx⟩
      rcases hy with ⟨y, hy⟩
      let q : Putnam2019B1Pt := Putnam2019B1Pt.mk x y
      have hpq : p = fun i => 2 * q i := by
        ext i
        fin_cases i <;> simp [q, hx, hy, two_mul]
      have hq : Putnam2019B1Pt.qnorm q = (2 : ℤ) ^ k := by
        dsimp [Putnam2019B1Pt.qnorm, q, Putnam2019B1Pt.mk] at h ⊢
        rw [hx, hy] at h
        ring_nf at h ⊢
        omega
      have hqmem := ih q hq
      rw [hpq]
      have hqcases :
          q = Putnam2019B1Pt.base k ∨
            q = Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) ∨
            q = -Putnam2019B1Pt.base k ∨
            q = -Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) := by
        simpa [Putnam2019B1Pt.shell] using hqmem
      rcases hqcases with hqcases | hqcases | hqcases | hqcases <;> rw [hqcases] <;>
        simp [Putnam2019B1Pt.shell, Putnam2019B1Pt.base, Putnam2019B1Pt.rot,
          Putnam2019B1Pt.mk, funext_iff, Pi.neg_apply, mul_neg]

private lemma Putnam2019B1Pt.mem_shell_qnorm
    {k : ℕ} {p : Putnam2019B1Pt} (hp : p ∈ Putnam2019B1Pt.shell k) :
    Putnam2019B1Pt.qnorm p = (2 : ℤ) ^ k := by
  have hpcases :
      p = Putnam2019B1Pt.base k ∨
        p = Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) ∨
        p = -Putnam2019B1Pt.base k ∨
        p = -Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) := by
    simpa [Putnam2019B1Pt.shell] using hp
  rcases hpcases with rfl | rfl | rfl | rfl <;> simp [Putnam2019B1Pt.qnorm_base]

private lemma Putnam2019B1Pt.qnorm_pow_two_iff_mem_shell
    (k : ℕ) (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.qnorm p = (2 : ℤ) ^ k ↔ p ∈ Putnam2019B1Pt.shell k :=
  ⟨Putnam2019B1Pt.qnorm_pow_two_mem_shell k p, Putnam2019B1Pt.mem_shell_qnorm⟩

private lemma Putnam2019B1Pt.base_qnorm_ne_zero (k : ℕ) :
    Putnam2019B1Pt.qnorm (Putnam2019B1Pt.base k) ≠ 0 := by
  rw [Putnam2019B1Pt.qnorm_base]
  exact ne_of_gt (by positivity : (0 : ℤ) < (2 : ℤ) ^ k)

private lemma Putnam2019B1Pt.shell_card (k : ℕ) :
    (Putnam2019B1Pt.shell k).card = 4 := by
  refine Finset.card_eq_four.mpr ?_
  refine ⟨Putnam2019B1Pt.base k, Putnam2019B1Pt.rot (Putnam2019B1Pt.base k),
    -Putnam2019B1Pt.base k, -Putnam2019B1Pt.rot (Putnam2019B1Pt.base k),
    ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro h
    exact Putnam2019B1Pt.base_qnorm_ne_zero k
      (Putnam2019B1Pt.qnorm_eq_zero_of_eq_rot h)
  · intro h
    exact Putnam2019B1Pt.base_qnorm_ne_zero k
      (Putnam2019B1Pt.qnorm_eq_zero_of_eq_neg h)
  · intro h
    exact Putnam2019B1Pt.base_qnorm_ne_zero k
      (Putnam2019B1Pt.qnorm_eq_zero_of_eq_neg_rot h)
  · intro h
    have h' : Putnam2019B1Pt.base k = -Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) := by
      rw [h]
      simp
    exact Putnam2019B1Pt.base_qnorm_ne_zero k
      (Putnam2019B1Pt.qnorm_eq_zero_of_eq_neg_rot h')
  · intro h
    have hz : Putnam2019B1Pt.qnorm (Putnam2019B1Pt.rot (Putnam2019B1Pt.base k)) = 0 :=
      Putnam2019B1Pt.qnorm_eq_zero_of_eq_neg h
    exact Putnam2019B1Pt.base_qnorm_ne_zero k (by simpa using hz)
  · intro h
    have hbr : Putnam2019B1Pt.base k = Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) :=
      neg_injective h
    exact Putnam2019B1Pt.base_qnorm_ne_zero k
      (Putnam2019B1Pt.qnorm_eq_zero_of_eq_rot hbr)

private lemma Putnam2019B1Pt.qnorm_pos_of_mem_shell
    {k : ℕ} {p : Putnam2019B1Pt} (hp : p ∈ Putnam2019B1Pt.shell k) :
    0 < Putnam2019B1Pt.qnorm p := by
  rw [Putnam2019B1Pt.mem_shell_qnorm hp]
  positivity

private lemma Putnam2019B1Pt.ne_zero_of_mem_shell
    {k : ℕ} {p : Putnam2019B1Pt} (hp : p ∈ Putnam2019B1Pt.shell k) :
    p ≠ 0 := by
  intro h
  have hq := Putnam2019B1Pt.qnorm_pos_of_mem_shell hp
  rw [h, Putnam2019B1Pt.qnorm_zero] at hq
  exact (lt_irrefl (0 : ℤ)) hq

private lemma Putnam2019B1Pt.transSquare_card
    {p : Putnam2019B1Pt} (hp : Putnam2019B1Pt.qnorm p ≠ 0) :
    (Putnam2019B1Pt.transSquare p).card = 4 := by
  refine Finset.card_eq_four.mpr ?_
  refine ⟨0, p, p + Putnam2019B1Pt.rot p, Putnam2019B1Pt.rot p,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro h
    exact hp (by rw [← h]; simp)
  · intro h
    have hq : Putnam2019B1Pt.qnorm (p + Putnam2019B1Pt.rot p) = 0 := by
      rw [← h]
      simp
    rw [Putnam2019B1Pt.qnorm_add_rot] at hq
    exact hp (by omega)
  · intro h
    exact hp (by
      have hq : Putnam2019B1Pt.qnorm (Putnam2019B1Pt.rot p) = 0 := by
        rw [← h]
        simp
      simpa using hq)
  · intro h
    exact hp (by
      have hp0 := Putnam2019B1Pt.eq_zero_of_add_rot_eq_self h
      rw [hp0]
      simp)
  · intro h
    exact hp (Putnam2019B1Pt.qnorm_eq_zero_of_eq_rot h)
  · intro h
    exact hp (by
      have hp0 := Putnam2019B1Pt.eq_zero_of_add_rot_eq_rot h
      simpa [hp0])

private lemma putnam2019B1_sorted_pair {a b : ℕ} (h : a < b) :
    List.SortedLT [a, b] := by
  rw [List.SortedLT]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact h

private lemma putnam2019B1_bitIndices_pow_add_pow_lt {a b : ℕ} (h : a < b) :
    Nat.bitIndices (2 ^ a + 2 ^ b) = [a, b] := by
  have hs : List.SortedLT [a, b] := putnam2019B1_sorted_pair h
  have hbits := Nat.bitIndices_twoPowsum hs
  simpa [List.map, List.sum_cons, add_assoc, add_comm, add_left_comm] using hbits

private lemma putnam2019B1_bitIndices_pow_add_pow_eq (a : ℕ) :
    Nat.bitIndices (2 ^ a + 2 ^ a) = [a + 1] := by
  have h : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by
    rw [pow_succ]
    omega
  rw [h]
  simp

private lemma putnam2019B1_pow_eq_pow_add_pow {a b c : ℕ}
    (h : 2 ^ a = 2 ^ b + 2 ^ c) :
    b = c ∧ a = b + 1 := by
  rcases lt_trichotomy b c with hbc | hbc | hbc
  · have hb := congrArg Nat.bitIndices h
    rw [Nat.bitIndices_two_pow, putnam2019B1_bitIndices_pow_add_pow_lt hbc] at hb
    simp at hb
  · subst c
    constructor
    · rfl
    · exact Nat.pow_right_injective (by norm_num : 2 ≤ 2)
        (by simpa [pow_succ, mul_comm, two_mul] using h)
  · have hb := congrArg Nat.bitIndices h
    have hbits : Nat.bitIndices (2 ^ b + 2 ^ c) = [c, b] := by
      rw [add_comm]
      exact putnam2019B1_bitIndices_pow_add_pow_lt hbc
    rw [Nat.bitIndices_two_pow, hbits] at hb
    simp at hb

private lemma putnam2019B1_pow_add_pow_eq_pow_add_pow {a c b d : ℕ}
    (h : 2 ^ a + 2 ^ c = 2 ^ b + 2 ^ d) :
    (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by
  rcases lt_trichotomy a c with hac | hac | hac
  · rcases lt_trichotomy b d with hbd | hbd | hbd
    · have hb := congrArg Nat.bitIndices h
      rw [putnam2019B1_bitIndices_pow_add_pow_lt hac,
        putnam2019B1_bitIndices_pow_add_pow_lt hbd] at hb
      simp at hb
      exact Or.inl ⟨hb.1, hb.2⟩
    · subst d
      have hb := congrArg Nat.bitIndices h
      rw [putnam2019B1_bitIndices_pow_add_pow_lt hac,
        putnam2019B1_bitIndices_pow_add_pow_eq b] at hb
      simp at hb
    · have hb := congrArg Nat.bitIndices h
      have hbits : Nat.bitIndices (2 ^ b + 2 ^ d) = [d, b] := by
        rw [add_comm]
        exact putnam2019B1_bitIndices_pow_add_pow_lt hbd
      rw [putnam2019B1_bitIndices_pow_add_pow_lt hac, hbits] at hb
      simp at hb
      exact Or.inr ⟨hb.1, hb.2⟩
  · subst c
    rcases lt_trichotomy b d with hbd | hbd | hbd
    · have hb := congrArg Nat.bitIndices h
      rw [putnam2019B1_bitIndices_pow_add_pow_eq a,
        putnam2019B1_bitIndices_pow_add_pow_lt hbd] at hb
      simp at hb
    · subst d
      have hinj := Nat.pow_right_injective (by norm_num : 2 ≤ 2)
        (by
          have h' : 2 ^ (a + 1) = 2 ^ (b + 1) := by
            simpa [pow_succ, mul_comm, two_mul] using h
          exact h')
      exact Or.inl ⟨by omega, by omega⟩
    · have hb := congrArg Nat.bitIndices h
      have hbits : Nat.bitIndices (2 ^ b + 2 ^ d) = [d, b] := by
        rw [add_comm]
        exact putnam2019B1_bitIndices_pow_add_pow_lt hbd
      rw [putnam2019B1_bitIndices_pow_add_pow_eq a, hbits] at hb
      simp at hb
  · rcases lt_trichotomy b d with hbd | hbd | hbd
    · have hb := congrArg Nat.bitIndices h
      have hacbits : Nat.bitIndices (2 ^ a + 2 ^ c) = [c, a] := by
        rw [add_comm]
        exact putnam2019B1_bitIndices_pow_add_pow_lt hac
      rw [hacbits, putnam2019B1_bitIndices_pow_add_pow_lt hbd] at hb
      simp at hb
      exact Or.inr ⟨hb.2, hb.1⟩
    · subst d
      have hb := congrArg Nat.bitIndices h
      have hacbits : Nat.bitIndices (2 ^ a + 2 ^ c) = [c, a] := by
        rw [add_comm]
        exact putnam2019B1_bitIndices_pow_add_pow_lt hac
      rw [hacbits, putnam2019B1_bitIndices_pow_add_pow_eq b] at hb
      simp at hb
    · have hb := congrArg Nat.bitIndices h
      have hacbits : Nat.bitIndices (2 ^ a + 2 ^ c) = [c, a] := by
        rw [add_comm]
        exact putnam2019B1_bitIndices_pow_add_pow_lt hac
      have hbdbits : Nat.bitIndices (2 ^ b + 2 ^ d) = [d, b] := by
        rw [add_comm]
        exact putnam2019B1_bitIndices_pow_add_pow_lt hbd
      rw [hacbits, hbdbits] at hb
      simp at hb
      exact Or.inl ⟨hb.2, hb.1⟩

private lemma putnam2019B1_square_midpoint
    (a0 a1 b0 b1 c0 c1 d0 d1 : ℝ)
    (hne : a0 ≠ c0 ∨ a1 ≠ c1)
    (h1 : (a0 - b0) ^ 2 + (a1 - b1) ^ 2 =
      (b0 - c0) ^ 2 + (b1 - c1) ^ 2)
    (h2 : (b0 - c0) ^ 2 + (b1 - c1) ^ 2 =
      (c0 - d0) ^ 2 + (c1 - d1) ^ 2)
    (h3 : (c0 - d0) ^ 2 + (c1 - d1) ^ 2 =
      (d0 - a0) ^ 2 + (d1 - a1) ^ 2)
    (hd : (a0 - c0) ^ 2 + (a1 - c1) ^ 2 =
      (b0 - d0) ^ 2 + (b1 - d1) ^ 2) :
    a0 + c0 - b0 - d0 = 0 ∧ a1 + c1 - b1 - d1 = 0 := by
  let U0 := a0 - c0
  let U1 := a1 - c1
  let V0 := b0 - d0
  let V1 := b1 - d1
  let W0 := a0 + c0 - b0 - d0
  let W1 := a1 + c1 - b1 - d1
  have hUW : U0 * W0 + U1 * W1 = 0 := by
    dsimp [U0, U1, W0, W1]
    nlinarith [h1, h3]
  have hUV : U0 * V0 + U1 * V1 = 0 := by
    dsimp [U0, U1, V0, V1]
    nlinarith [h1, h3]
  have hVW : V0 * W0 + V1 * W1 = 0 := by
    dsimp [U0, U1, V0, V1, W0, W1]
    nlinarith [h1, h2, h3]
  have hnorm : U0 ^ 2 + U1 ^ 2 = V0 ^ 2 + V1 ^ 2 := by
    dsimp [U0, U1, V0, V1]
    nlinarith [hd]
  have hdet_id :
      (U0 * V1 - U1 * V0) ^ 2 + (U0 * V0 + U1 * V1) ^ 2 =
        (U0 ^ 2 + U1 ^ 2) * (V0 ^ 2 + V1 ^ 2) := by
    ring
  have hdet : (U0 * V1 - U1 * V0) ^ 2 = (U0 ^ 2 + U1 ^ 2) ^ 2 := by
    calc
      (U0 * V1 - U1 * V0) ^ 2
          = (U0 * V1 - U1 * V0) ^ 2 + (U0 * V0 + U1 * V1) ^ 2 := by
        rw [hUV]
        ring
      _ = (U0 ^ 2 + U1 ^ 2) * (V0 ^ 2 + V1 ^ 2) := hdet_id
      _ = (U0 ^ 2 + U1 ^ 2) ^ 2 := by
        rw [← hnorm]
        ring
  have hUnorm_ne : U0 ^ 2 + U1 ^ 2 ≠ 0 := by
    intro hzero
    have hU0sq : U0 ^ 2 = 0 := by
      nlinarith only [hzero, sq_nonneg U0, sq_nonneg U1]
    have hU1sq : U1 ^ 2 = 0 := by
      nlinarith only [hzero, sq_nonneg U0, sq_nonneg U1]
    have hU0 : U0 = 0 := sq_eq_zero_iff.mp hU0sq
    have hU1 : U1 = 0 := sq_eq_zero_iff.mp hU1sq
    dsimp [U0, U1] at hU0 hU1
    rcases hne with hne | hne
    · exact hne (sub_eq_zero.mp hU0)
    · exact hne (sub_eq_zero.mp hU1)
  have hdetne : U0 * V1 - U1 * V0 ≠ 0 := by
    intro hzero
    have hs : (U0 ^ 2 + U1 ^ 2) ^ 2 = 0 := by
      simpa [hzero] using hdet.symm
    exact hUnorm_ne (sq_eq_zero_iff.mp hs)
  have tW0 : (U0 * V1 - U1 * V0) * W0 = 0 := by
    calc
      (U0 * V1 - U1 * V0) * W0
          = V1 * (U0 * W0 + U1 * W1) -
              U1 * (V0 * W0 + V1 * W1) := by
        ring
      _ = 0 := by
        rw [hUW, hVW]
        ring
  have tW1 : (U0 * V1 - U1 * V0) * W1 = 0 := by
    calc
      (U0 * V1 - U1 * V0) * W1
          = U0 * (V0 * W0 + V1 * W1) -
              V0 * (U0 * W0 + U1 * W1) := by
        ring
      _ = 0 := by
        rw [hUW, hVW]
        ring
  have hW0 : W0 = 0 := eq_zero_of_ne_zero_of_mul_left_eq_zero hdetne tW0
  have hW1 : W1 = 0 := eq_zero_of_ne_zero_of_mul_left_eq_zero hdetne tW1
  dsimp [W0, W1] at hW0 hW1
  exact ⟨hW0, hW1⟩

private lemma putnam2019B1_dist_sq_int_coords
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (p q : Putnam2019B1Pt) :
    dist (pZtoR p : EuclideanSpace ℝ (Fin 2)) (pZtoR q) ^ 2 =
      ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, hpZtoR, dist_eq_norm, Real.norm_eq_abs, sq_abs]

private lemma putnam2019B1_midpoint_of_square_data
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (p4 : Fin 4 → Putnam2019B1Pt)
    (hne : p4 0 ≠ p4 2)
    (hsides : ∃ s > 0, ∀ i : Fin 4,
      dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = s)
    (hdiag : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) =
      dist (pZtoR (p4 1)) (pZtoR (p4 3))) :
    ((p4 0 0 : ℝ) + p4 2 0 - p4 1 0 - p4 3 0 = 0) ∧
      ((p4 0 1 : ℝ) + p4 2 1 - p4 1 1 - p4 3 1 = 0) := by
  rcases hsides with ⟨s, _hspos, hs⟩
  have h01 : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 1)) = s := by
    simpa using hs 0
  have h12 : dist (pZtoR (p4 1) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) = s := by
    simpa using hs 1
  have h23 : dist (pZtoR (p4 2) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 3)) = s := by
    simpa using hs 2
  have h30 : dist (pZtoR (p4 3) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 0)) = s := by
    simpa using hs 3
  have h1sq :
      ((p4 0 0 : ℝ) - p4 1 0) ^ 2 + ((p4 0 1 : ℝ) - p4 1 1) ^ 2 =
        ((p4 1 0 : ℝ) - p4 2 0) ^ 2 + ((p4 1 1 : ℝ) - p4 2 1) ^ 2 := by
    have h : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 1)) ^ 2 =
        dist (pZtoR (p4 1) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) ^ 2 := by
      rw [h01, h12]
    simpa [putnam2019B1_dist_sq_int_coords pZtoR hpZtoR] using h
  have h2sq :
      ((p4 1 0 : ℝ) - p4 2 0) ^ 2 + ((p4 1 1 : ℝ) - p4 2 1) ^ 2 =
        ((p4 2 0 : ℝ) - p4 3 0) ^ 2 + ((p4 2 1 : ℝ) - p4 3 1) ^ 2 := by
    have h : dist (pZtoR (p4 1) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) ^ 2 =
        dist (pZtoR (p4 2) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 3)) ^ 2 := by
      rw [h12, h23]
    simpa [putnam2019B1_dist_sq_int_coords pZtoR hpZtoR] using h
  have h3sq :
      ((p4 2 0 : ℝ) - p4 3 0) ^ 2 + ((p4 2 1 : ℝ) - p4 3 1) ^ 2 =
        ((p4 3 0 : ℝ) - p4 0 0) ^ 2 + ((p4 3 1 : ℝ) - p4 0 1) ^ 2 := by
    have h : dist (pZtoR (p4 2) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 3)) ^ 2 =
        dist (pZtoR (p4 3) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 0)) ^ 2 := by
      rw [h23, h30]
    simpa [putnam2019B1_dist_sq_int_coords pZtoR hpZtoR] using h
  have hdsq :
      ((p4 0 0 : ℝ) - p4 2 0) ^ 2 + ((p4 0 1 : ℝ) - p4 2 1) ^ 2 =
        ((p4 1 0 : ℝ) - p4 3 0) ^ 2 + ((p4 1 1 : ℝ) - p4 3 1) ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hdiag
    simpa [putnam2019B1_dist_sq_int_coords pZtoR hpZtoR] using h
  have hne' : ((p4 0 0 : ℝ) ≠ p4 2 0) ∨ ((p4 0 1 : ℝ) ≠ p4 2 1) := by
    by_contra h
    push_neg at h
    apply hne
    ext i
    fin_cases i
    · exact Int.cast_injective h.1
    · exact Int.cast_injective h.2
  exact putnam2019B1_square_midpoint
    (p4 0 0) (p4 0 1) (p4 1 0) (p4 1 1)
    (p4 2 0) (p4 2 1) (p4 3 0) (p4 3 1)
    hne' h1sq h2sq h3sq hdsq

private lemma putnam2019B1_pZtoR_injective
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i) :
    Function.Injective pZtoR := by
  intro p q h
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) h
  have hi' : ((p i : ℤ) : ℝ) = q i := by
    simpa [hpZtoR p i, hpZtoR q i] using hi
  exact Int.cast_injective hi'

private lemma putnam2019B1_p4_injective
    {sPn : Finset Putnam2019B1Pt} {p4 : Fin 4 → Putnam2019B1Pt}
    (hcard : sPn.card = 4) (hrange : Set.range p4 = sPn) :
    Function.Injective p4 := by
  classical
  have himage : Finset.univ.image p4 = sPn := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨i, _hi, rfl⟩
      have : p4 i ∈ (sPn : Set Putnam2019B1Pt) := by
        rw [← hrange]
        exact ⟨i, rfl⟩
      simpa using this
    · intro hp
      have : p ∈ Set.range p4 := by
        rw [hrange]
        simpa using hp
      rcases this with ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i, by simp, rfl⟩
  have hcardImage : (Finset.univ.image p4).card = (Finset.univ : Finset (Fin 4)).card := by
    rw [himage, hcard]
    simp
  have hinjOn : Set.InjOn p4 (Finset.univ : Finset (Fin 4)) :=
    Finset.card_image_iff.mp hcardImage
  intro i j hij
  exact hinjOn (by simp) (by simp) hij

private lemma putnam2019B1_square_qnorm_sum
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (p4 : Fin 4 → Putnam2019B1Pt)
    (hne : p4 0 ≠ p4 2)
    (hsides : ∃ s > 0, ∀ i : Fin 4,
      dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = s)
    (hdiag : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) =
      dist (pZtoR (p4 1)) (pZtoR (p4 3))) :
    Putnam2019B1Pt.qnorm (p4 0) + Putnam2019B1Pt.qnorm (p4 2) =
      Putnam2019B1Pt.qnorm (p4 1) + Putnam2019B1Pt.qnorm (p4 3) := by
  have hm := putnam2019B1_midpoint_of_square_data pZtoR hpZtoR p4 hne hsides hdiag
  have hdsq :
      ((p4 0 0 : ℝ) - p4 2 0) ^ 2 + ((p4 0 1 : ℝ) - p4 2 1) ^ 2 =
        ((p4 1 0 : ℝ) - p4 3 0) ^ 2 + ((p4 1 1 : ℝ) - p4 3 1) ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hdiag
    simpa [putnam2019B1_dist_sq_int_coords pZtoR hpZtoR] using h
  have hplus0 : (p4 0 0 : ℝ) + p4 2 0 = p4 1 0 + p4 3 0 := by
    linarith [hm.1]
  have hplus1 : (p4 0 1 : ℝ) + p4 2 1 = p4 1 1 + p4 3 1 := by
    linarith [hm.2]
  have hplus :
      ((p4 0 0 : ℝ) + p4 2 0) ^ 2 + ((p4 0 1 : ℝ) + p4 2 1) ^ 2 =
        ((p4 1 0 : ℝ) + p4 3 0) ^ 2 + ((p4 1 1 : ℝ) + p4 3 1) ^ 2 := by
    rw [hplus0, hplus1]
  have hreal :
      ((p4 0 0 : ℝ) ^ 2 + (p4 0 1 : ℝ) ^ 2) +
          ((p4 2 0 : ℝ) ^ 2 + (p4 2 1 : ℝ) ^ 2) =
        ((p4 1 0 : ℝ) ^ 2 + (p4 1 1 : ℝ) ^ 2) +
          ((p4 3 0 : ℝ) ^ 2 + (p4 3 1 : ℝ) ^ 2) := by
    have htwice :
        2 * (((p4 0 0 : ℝ) ^ 2 + (p4 0 1 : ℝ) ^ 2) +
            ((p4 2 0 : ℝ) ^ 2 + (p4 2 1 : ℝ) ^ 2)) =
          2 * (((p4 1 0 : ℝ) ^ 2 + (p4 1 1 : ℝ) ^ 2) +
            ((p4 3 0 : ℝ) ^ 2 + (p4 3 1 : ℝ) ^ 2)) := by
      calc
        2 * (((p4 0 0 : ℝ) ^ 2 + (p4 0 1 : ℝ) ^ 2) +
            ((p4 2 0 : ℝ) ^ 2 + (p4 2 1 : ℝ) ^ 2))
            = (((p4 0 0 : ℝ) + p4 2 0) ^ 2 + ((p4 0 1 : ℝ) + p4 2 1) ^ 2) +
                (((p4 0 0 : ℝ) - p4 2 0) ^ 2 + ((p4 0 1 : ℝ) - p4 2 1) ^ 2) := by
          ring
        _ = (((p4 1 0 : ℝ) + p4 3 0) ^ 2 + ((p4 1 1 : ℝ) + p4 3 1) ^ 2) +
                (((p4 1 0 : ℝ) - p4 3 0) ^ 2 + ((p4 1 1 : ℝ) - p4 3 1) ^ 2) := by
          rw [hplus, hdsq]
        _ = 2 * (((p4 1 0 : ℝ) ^ 2 + (p4 1 1 : ℝ) ^ 2) +
            ((p4 3 0 : ℝ) ^ 2 + (p4 3 1 : ℝ) ^ 2)) := by
          ring
    nlinarith
  exact Int.cast_injective (α := ℝ) (by
    simpa [Putnam2019B1Pt.qnorm] using hreal)

private def Putnam2019B1Pt.shellPath (k : ℕ) : Fin 4 → Putnam2019B1Pt
  | 0 => Putnam2019B1Pt.base k
  | 1 => Putnam2019B1Pt.rot (Putnam2019B1Pt.base k)
  | 2 => -Putnam2019B1Pt.base k
  | 3 => -Putnam2019B1Pt.rot (Putnam2019B1Pt.base k)

private def Putnam2019B1Pt.transPath (p : Putnam2019B1Pt) : Fin 4 → Putnam2019B1Pt
  | 0 => 0
  | 1 => p
  | 2 => p + Putnam2019B1Pt.rot p
  | 3 => Putnam2019B1Pt.rot p

private def putnam2019B1_rev4 (p4 : Fin 4 → Putnam2019B1Pt) : Fin 4 → Putnam2019B1Pt
  | 0 => p4 0
  | 1 => p4 3
  | 2 => p4 2
  | 3 => p4 1

private def putnam2019B1_shift4 (r : Fin 4) (p4 : Fin 4 → Putnam2019B1Pt) :
    Fin 4 → Putnam2019B1Pt :=
  fun i => p4 (r + i)

private lemma putnam2019B1_dist_eq_of_sq_eq {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h' | h'
  · exact h'
  · linarith

private lemma putnam2019B1_dist_sq_qnorm_sub
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (p q : Putnam2019B1Pt) :
    dist (pZtoR p : EuclideanSpace ℝ (Fin 2)) (pZtoR q) ^ 2 =
      (Putnam2019B1Pt.qnorm (p - q) : ℝ) := by
  rw [putnam2019B1_dist_sq_int_coords pZtoR hpZtoR p q]
  simp [Putnam2019B1Pt.qnorm, sub_eq_add_neg]

private lemma putnam2019B1_dist_eq_of_qnorm_sub_eq
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    {p q r t : Putnam2019B1Pt}
    (h : Putnam2019B1Pt.qnorm (p - q) = Putnam2019B1Pt.qnorm (r - t)) :
    dist (pZtoR p : EuclideanSpace ℝ (Fin 2)) (pZtoR q) =
      dist (pZtoR r : EuclideanSpace ℝ (Fin 2)) (pZtoR t) := by
  apply putnam2019B1_dist_eq_of_sq_eq dist_nonneg dist_nonneg
  rw [putnam2019B1_dist_sq_qnorm_sub pZtoR hpZtoR p q,
    putnam2019B1_dist_sq_qnorm_sub pZtoR hpZtoR r t]
  exact_mod_cast h

private lemma putnam2019B1_square_midpoint_int
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (p4 : Fin 4 → Putnam2019B1Pt)
    (hne : p4 0 ≠ p4 2)
    (hsides : ∃ s > 0, ∀ i : Fin 4,
      dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = s)
    (hdiag : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) =
      dist (pZtoR (p4 1)) (pZtoR (p4 3))) :
    p4 0 + p4 2 = p4 1 + p4 3 := by
  have hm := putnam2019B1_midpoint_of_square_data pZtoR hpZtoR p4 hne hsides hdiag
  ext i
  fin_cases i
  · change p4 0 0 + p4 2 0 = p4 1 0 + p4 3 0
    have h0 : p4 0 0 + p4 2 0 - p4 1 0 - p4 3 0 = 0 := by
      exact_mod_cast hm.1
    omega
  · change p4 0 1 + p4 2 1 = p4 1 1 + p4 3 1
    have h1 : p4 0 1 + p4 2 1 - p4 1 1 - p4 3 1 = 0 := by
      exact_mod_cast hm.2
    omega

private lemma Putnam2019B1Pt.shellPath_range (k : ℕ) :
    Set.range (Putnam2019B1Pt.shellPath k) = Putnam2019B1Pt.shell k := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [Putnam2019B1Pt.shellPath, Putnam2019B1Pt.shell]
  · intro hp
    have hpcases :
        p = Putnam2019B1Pt.base k ∨
          p = Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) ∨
          p = -Putnam2019B1Pt.base k ∨
          p = -Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) := by
      simpa [Putnam2019B1Pt.shell] using hp
    rcases hpcases with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private lemma Putnam2019B1Pt.transPath_range (p : Putnam2019B1Pt) :
    Set.range (Putnam2019B1Pt.transPath p) = Putnam2019B1Pt.transSquare p := by
  ext q
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [Putnam2019B1Pt.transPath, Putnam2019B1Pt.transSquare]
  · intro hq
    have hqcases :
        q = 0 ∨ q = p ∨ q = p + Putnam2019B1Pt.rot p ∨
          q = Putnam2019B1Pt.rot p := by
      simpa [Putnam2019B1Pt.transSquare] using hq
    rcases hqcases with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private lemma Putnam2019B1Pt.qnorm_sub_self_rot (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.qnorm (p - Putnam2019B1Pt.rot p) =
      2 * Putnam2019B1Pt.qnorm p := by
  simpa [sub_eq_add_neg] using Putnam2019B1Pt.qnorm_sub_rot p

private lemma Putnam2019B1Pt.qnorm_add_self_rot (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.qnorm (p + Putnam2019B1Pt.rot p) =
      2 * Putnam2019B1Pt.qnorm p :=
  Putnam2019B1Pt.qnorm_add_rot p

private lemma Putnam2019B1Pt.qnorm_two_smul (p : Putnam2019B1Pt) :
    Putnam2019B1Pt.qnorm (2 • p) = 4 * Putnam2019B1Pt.qnorm p := by
  simp [Putnam2019B1Pt.qnorm]
  ring

private lemma putnam2019B1_shell_square
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (sPnsquare : Finset Putnam2019B1Pt → Prop)
    (sPnsquare_def : ∀ sPn : Finset Putnam2019B1Pt, sPnsquare sPn ↔
      (sPn.card = 4 ∧ ∃ p4 : Fin 4 → Putnam2019B1Pt, Set.range p4 = sPn ∧
        (∃ s > 0, ∀ i : Fin 4,
          dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = s) ∧
        (dist (pZtoR (p4 0)) (pZtoR (p4 2)) =
          dist (pZtoR (p4 1)) (pZtoR (p4 3)))))
    (k : ℕ) :
    sPnsquare (Putnam2019B1Pt.shell k) := by
  rw [sPnsquare_def]
  refine ⟨Putnam2019B1Pt.shell_card k, Putnam2019B1Pt.shellPath k,
    Putnam2019B1Pt.shellPath_range k, ?_, ?_⟩
  · let b := Putnam2019B1Pt.base k
    refine ⟨dist (pZtoR b : EuclideanSpace ℝ (Fin 2)) (pZtoR (Putnam2019B1Pt.rot b)),
      ?_, ?_⟩
    · apply dist_pos.mpr
      intro h
      have hinj := putnam2019B1_pZtoR_injective pZtoR hpZtoR h
      exact Putnam2019B1Pt.base_qnorm_ne_zero k
        (Putnam2019B1Pt.qnorm_eq_zero_of_eq_rot hinj)
    · intro i
      fin_cases i
      · rfl
      · change dist (pZtoR (Putnam2019B1Pt.rot b) : EuclideanSpace ℝ (Fin 2))
            (pZtoR (-b)) =
          dist (pZtoR b : EuclideanSpace ℝ (Fin 2)) (pZtoR (Putnam2019B1Pt.rot b))
        apply putnam2019B1_dist_eq_of_qnorm_sub_eq pZtoR hpZtoR
        simp [sub_eq_add_neg, Putnam2019B1Pt.qnorm, b]
        ring
      · change dist (pZtoR (-b) : EuclideanSpace ℝ (Fin 2))
            (pZtoR (-Putnam2019B1Pt.rot b)) =
          dist (pZtoR b : EuclideanSpace ℝ (Fin 2)) (pZtoR (Putnam2019B1Pt.rot b))
        apply putnam2019B1_dist_eq_of_qnorm_sub_eq pZtoR hpZtoR
        simp [sub_eq_add_neg, Putnam2019B1Pt.qnorm, b]
        ring
      · change dist (pZtoR (-Putnam2019B1Pt.rot b) : EuclideanSpace ℝ (Fin 2))
            (pZtoR b) =
          dist (pZtoR b : EuclideanSpace ℝ (Fin 2)) (pZtoR (Putnam2019B1Pt.rot b))
        apply putnam2019B1_dist_eq_of_qnorm_sub_eq pZtoR hpZtoR
        simp [sub_eq_add_neg, Putnam2019B1Pt.qnorm, b]
        ring
  · let b := Putnam2019B1Pt.base k
    change dist (pZtoR b : EuclideanSpace ℝ (Fin 2)) (pZtoR (-b)) =
      dist (pZtoR (Putnam2019B1Pt.rot b)) (pZtoR (-Putnam2019B1Pt.rot b))
    apply putnam2019B1_dist_eq_of_qnorm_sub_eq pZtoR hpZtoR
    simp [sub_eq_add_neg, Putnam2019B1Pt.qnorm, b]
    ring

private lemma putnam2019B1_trans_square
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (sPnsquare : Finset Putnam2019B1Pt → Prop)
    (sPnsquare_def : ∀ sPn : Finset Putnam2019B1Pt, sPnsquare sPn ↔
      (sPn.card = 4 ∧ ∃ p4 : Fin 4 → Putnam2019B1Pt, Set.range p4 = sPn ∧
        (∃ s > 0, ∀ i : Fin 4,
          dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = s) ∧
        (dist (pZtoR (p4 0)) (pZtoR (p4 2)) =
          dist (pZtoR (p4 1)) (pZtoR (p4 3)))))
    {p : Putnam2019B1Pt} (hp : Putnam2019B1Pt.qnorm p ≠ 0) :
    sPnsquare (Putnam2019B1Pt.transSquare p) := by
  rw [sPnsquare_def]
  refine ⟨Putnam2019B1Pt.transSquare_card hp, Putnam2019B1Pt.transPath p,
    Putnam2019B1Pt.transPath_range p, ?_, ?_⟩
  · refine ⟨dist (pZtoR 0 : EuclideanSpace ℝ (Fin 2)) (pZtoR p), ?_, ?_⟩
    · apply dist_pos.mpr
      intro h
      have hinj := putnam2019B1_pZtoR_injective pZtoR hpZtoR h
      exact hp (by rw [← hinj]; simp)
    · intro i
      fin_cases i
      · rfl
      · change dist (pZtoR p : EuclideanSpace ℝ (Fin 2))
            (pZtoR (p + Putnam2019B1Pt.rot p)) =
          dist (pZtoR 0 : EuclideanSpace ℝ (Fin 2)) (pZtoR p)
        apply putnam2019B1_dist_eq_of_qnorm_sub_eq pZtoR hpZtoR
        simp [sub_eq_add_neg, Putnam2019B1Pt.qnorm]
        ring
      · change dist (pZtoR (p + Putnam2019B1Pt.rot p) : EuclideanSpace ℝ (Fin 2))
            (pZtoR (Putnam2019B1Pt.rot p)) =
          dist (pZtoR 0 : EuclideanSpace ℝ (Fin 2)) (pZtoR p)
        apply putnam2019B1_dist_eq_of_qnorm_sub_eq pZtoR hpZtoR
        simp [sub_eq_add_neg, Putnam2019B1Pt.qnorm]
      · change dist (pZtoR (Putnam2019B1Pt.rot p) : EuclideanSpace ℝ (Fin 2))
            (pZtoR 0) =
          dist (pZtoR 0 : EuclideanSpace ℝ (Fin 2)) (pZtoR p)
        apply putnam2019B1_dist_eq_of_qnorm_sub_eq pZtoR hpZtoR
        simp [sub_eq_add_neg, Putnam2019B1Pt.qnorm]
        ring
  · change dist (pZtoR 0 : EuclideanSpace ℝ (Fin 2))
        (pZtoR (p + Putnam2019B1Pt.rot p)) =
      dist (pZtoR p) (pZtoR (Putnam2019B1Pt.rot p))
    apply putnam2019B1_dist_eq_of_qnorm_sub_eq pZtoR hpZtoR
    simp [sub_eq_add_neg, Putnam2019B1Pt.qnorm]
    ring

private lemma putnam2019B1_int_two_pow_inj {a b : ℕ}
    (h : (2 : ℤ) ^ a = (2 : ℤ) ^ b) :
    a = b := by
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by exact_mod_cast h)

private lemma Putnam2019B1Pt.shell_injective :
    Function.Injective Putnam2019B1Pt.shell := by
  intro a b h
  have hbmem : Putnam2019B1Pt.base a ∈ Putnam2019B1Pt.shell b := by
    rw [← h]
    simp [Putnam2019B1Pt.shell]
  apply putnam2019B1_int_two_pow_inj
  rw [← Putnam2019B1Pt.qnorm_base a, Putnam2019B1Pt.mem_shell_qnorm hbmem]

private lemma Putnam2019B1Pt.transSquare_mem_qnorm
    {p q : Putnam2019B1Pt} (hq : q ∈ Putnam2019B1Pt.transSquare p) :
    Putnam2019B1Pt.qnorm q = 0 ∨
      Putnam2019B1Pt.qnorm q = Putnam2019B1Pt.qnorm p ∨
      Putnam2019B1Pt.qnorm q = 2 * Putnam2019B1Pt.qnorm p := by
  have hcases :
      q = 0 ∨ q = p ∨ q = p + Putnam2019B1Pt.rot p ∨
        q = Putnam2019B1Pt.rot p := by
    simpa [Putnam2019B1Pt.transSquare] using hq
  rcases hcases with rfl | rfl | rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (by rw [Putnam2019B1Pt.qnorm_add_rot]))
  · exact Or.inr (Or.inl (by simp))

private lemma Putnam2019B1Pt.transSquare_inj_on_shell
    {k : ℕ} {p q : Putnam2019B1Pt}
    (hp : p ∈ Putnam2019B1Pt.shell k) (hq : q ∈ Putnam2019B1Pt.shell k)
    (h : Putnam2019B1Pt.transSquare p = Putnam2019B1Pt.transSquare q) :
    p = q := by
  have hpqnorm : Putnam2019B1Pt.qnorm p = Putnam2019B1Pt.qnorm q := by
    rw [Putnam2019B1Pt.mem_shell_qnorm hp, Putnam2019B1Pt.mem_shell_qnorm hq]
  have hpne : p ≠ 0 := Putnam2019B1Pt.ne_zero_of_mem_shell hp
  have hqne : q ≠ 0 := Putnam2019B1Pt.ne_zero_of_mem_shell hq
  have hpmem : p ∈ Putnam2019B1Pt.transSquare q := by
    rw [← h]
    simp [Putnam2019B1Pt.transSquare]
  have hpcases :
      p = q ∨ p = Putnam2019B1Pt.rot q := by
    have hcases :
        p = 0 ∨ p = q ∨ p = q + Putnam2019B1Pt.rot q ∨
          p = Putnam2019B1Pt.rot q := by
      simpa [Putnam2019B1Pt.transSquare] using hpmem
    rcases hcases with h0 | hpq | hfar | hrot
    · exact (hpne h0).elim
    · exact Or.inl hpq
    · have hq0 : Putnam2019B1Pt.qnorm q = 0 := by
        have hq2 : Putnam2019B1Pt.qnorm p = 2 * Putnam2019B1Pt.qnorm q := by
          rw [hfar, Putnam2019B1Pt.qnorm_add_rot]
        nlinarith
      exact (hqne (Putnam2019B1Pt.eq_zero_of_qnorm_eq_zero hq0)).elim
    · exact Or.inr hrot
  rcases hpcases with hpq | hprot
  · exact hpq
  · exfalso
    have hnegmem : -q ∈ Putnam2019B1Pt.transSquare q := by
      rw [← h]
      have : -q = Putnam2019B1Pt.rot p := by
        rw [hprot]
        simp
      rw [this]
      simp [Putnam2019B1Pt.transSquare]
    have hnegcases :
        -q = 0 ∨ -q = q ∨ -q = q + Putnam2019B1Pt.rot q ∨
          -q = Putnam2019B1Pt.rot q := by
      simpa [Putnam2019B1Pt.transSquare] using hnegmem
    rcases hnegcases with h0 | hneg | hfar | hrot
    · exact hqne (by simpa using congrArg Neg.neg h0)
    · exact hqne (Putnam2019B1Pt.eq_zero_of_qnorm_eq_zero
        (Putnam2019B1Pt.qnorm_eq_zero_of_eq_neg (by simpa [eq_comm] using hneg)))
    · have hq0 : Putnam2019B1Pt.qnorm q = 0 := by
        have hq2 : Putnam2019B1Pt.qnorm (-q) =
            2 * Putnam2019B1Pt.qnorm q := by
          rw [hfar, Putnam2019B1Pt.qnorm_add_rot]
        have hq2' : Putnam2019B1Pt.qnorm q = 2 * Putnam2019B1Pt.qnorm q := by
          simpa using hq2
        nlinarith
      exact hqne (Putnam2019B1Pt.eq_zero_of_qnorm_eq_zero hq0)
    · have hq0 : Putnam2019B1Pt.qnorm q = 0 :=
        Putnam2019B1Pt.qnorm_eq_zero_of_eq_neg_rot
          (by
            apply congrArg Neg.neg at hrot
            simpa using hrot)
      exact hqne (Putnam2019B1Pt.eq_zero_of_qnorm_eq_zero hq0)

private lemma Putnam2019B1Pt.transSquare_shell_index_eq
    {k l : ℕ} {p q : Putnam2019B1Pt}
    (hp : p ∈ Putnam2019B1Pt.shell k) (hq : q ∈ Putnam2019B1Pt.shell l)
    (h : Putnam2019B1Pt.transSquare p = Putnam2019B1Pt.transSquare q) :
    k = l := by
  have hpqpos : 0 < Putnam2019B1Pt.qnorm p :=
    Putnam2019B1Pt.qnorm_pos_of_mem_shell hp
  have hqqpos : 0 < Putnam2019B1Pt.qnorm q :=
    Putnam2019B1Pt.qnorm_pos_of_mem_shell hq
  have hfarq_mem : q + Putnam2019B1Pt.rot q ∈ Putnam2019B1Pt.transSquare p := by
    rw [h]
    simp [Putnam2019B1Pt.transSquare]
  have hfarq_cases := Putnam2019B1Pt.transSquare_mem_qnorm hfarq_mem
  have hfarq :
      Putnam2019B1Pt.qnorm q = Putnam2019B1Pt.qnorm p ∨
        2 * Putnam2019B1Pt.qnorm q = Putnam2019B1Pt.qnorm p := by
    rw [Putnam2019B1Pt.qnorm_add_rot] at hfarq_cases
    rcases hfarq_cases with h0 | hsame | hfar
    · nlinarith
    · exact Or.inr hsame
    · exact Or.inl (by nlinarith)
  have hfarp_mem : p + Putnam2019B1Pt.rot p ∈ Putnam2019B1Pt.transSquare q := by
    rw [← h]
    simp [Putnam2019B1Pt.transSquare]
  have hfarp_cases := Putnam2019B1Pt.transSquare_mem_qnorm hfarp_mem
  have hfarp :
      Putnam2019B1Pt.qnorm p = Putnam2019B1Pt.qnorm q ∨
        2 * Putnam2019B1Pt.qnorm p = Putnam2019B1Pt.qnorm q := by
    rw [Putnam2019B1Pt.qnorm_add_rot] at hfarp_cases
    rcases hfarp_cases with h0 | hsame | hfar
    · nlinarith
    · exact Or.inr hsame
    · exact Or.inl (by nlinarith)
  have hpq : Putnam2019B1Pt.qnorm p = Putnam2019B1Pt.qnorm q := by
    rcases hfarq with hqeq | hqdbl
    · exact hqeq.symm
    · rcases hfarp with hpeq | hpdbl
      · exact hpeq
      · nlinarith
  apply putnam2019B1_int_two_pow_inj
  simpa [Putnam2019B1Pt.mem_shell_qnorm hp, Putnam2019B1Pt.mem_shell_qnorm hq] using hpq

private def putnam2019B1_shellSquares (n : ℕ) : Finset (Finset Putnam2019B1Pt) :=
  (Finset.range (n + 1)).image Putnam2019B1Pt.shell

private def putnam2019B1_transSquares (n : ℕ) : Finset (Finset Putnam2019B1Pt) :=
  (Finset.range n).biUnion fun k =>
    (Putnam2019B1Pt.shell k).image Putnam2019B1Pt.transSquare

private def putnam2019B1_allSquares (n : ℕ) : Finset (Finset Putnam2019B1Pt) :=
  putnam2019B1_shellSquares n ∪ putnam2019B1_transSquares n

private lemma putnam2019B1_mem_shellSquares {n : ℕ} {s : Finset Putnam2019B1Pt} :
    s ∈ putnam2019B1_shellSquares n ↔ ∃ k ≤ n, s = Putnam2019B1Pt.shell k := by
  constructor
  · intro hs
    rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
    exact ⟨k, Nat.lt_succ.mp (Finset.mem_range.mp hk), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ.mpr hk), rfl⟩

private lemma putnam2019B1_mem_transSquares {n : ℕ} {s : Finset Putnam2019B1Pt} :
    s ∈ putnam2019B1_transSquares n ↔
      ∃ k < n, ∃ p ∈ Putnam2019B1Pt.shell k,
        s = Putnam2019B1Pt.transSquare p := by
  constructor
  · intro hs
    rcases Finset.mem_biUnion.mp hs with ⟨k, hk, hsimg⟩
    rcases Finset.mem_image.mp hsimg with ⟨p, hp, rfl⟩
    exact ⟨k, Finset.mem_range.mp hk, p, hp, rfl⟩
  · rintro ⟨k, hk, p, hp, rfl⟩
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_range.mpr hk, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩

private lemma putnam2019B1_shellSquares_card (n : ℕ) :
    (putnam2019B1_shellSquares n).card = n + 1 := by
  rw [putnam2019B1_shellSquares]
  rw [Finset.card_image_iff.mpr]
  · simp
  · intro a ha b hb hab
    exact Putnam2019B1Pt.shell_injective hab

private lemma putnam2019B1_transSquares_card (n : ℕ) :
    (putnam2019B1_transSquares n).card = 4 * n := by
  rw [putnam2019B1_transSquares]
  have hpair :
      ((Finset.range n : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun k => (Putnam2019B1Pt.shell k).image Putnam2019B1Pt.transSquare) := by
    rw [Finset.pairwiseDisjoint_iff]
    intro k hk l hl hnonempty
    rcases hnonempty with ⟨s, hsinter⟩
    have hs := Finset.mem_inter.mp hsinter
    rcases Finset.mem_image.mp hs.1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hs.2 with ⟨q, hq, hqeq⟩
    exact Putnam2019B1Pt.transSquare_shell_index_eq hp hq hqeq.symm
  rw [Finset.card_biUnion hpair]
  calc
    (∑ x ∈ Finset.range n,
        ((Putnam2019B1Pt.shell x).image Putnam2019B1Pt.transSquare).card)
        = ∑ x ∈ Finset.range n, 4 := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.card_image_iff.mpr]
          · exact Putnam2019B1Pt.shell_card k
          · intro p hp q hq hpq
            exact Putnam2019B1Pt.transSquare_inj_on_shell hp hq hpq
    _ = 4 * n := by
      simp [Finset.sum_const, mul_comm]

private lemma putnam2019B1_shell_transSquares_disjoint (n : ℕ) :
    Disjoint (putnam2019B1_shellSquares n) (putnam2019B1_transSquares n) := by
  rw [Finset.disjoint_left]
  intro s hshell htrans
  rcases putnam2019B1_mem_shellSquares.mp hshell with ⟨k, _hk, rfl⟩
  rcases putnam2019B1_mem_transSquares.mp htrans with ⟨l, _hl, p, hp, hsq⟩
  have hzero : (0 : Putnam2019B1Pt) ∈ Putnam2019B1Pt.shell k := by
    rw [hsq]
    simp [Putnam2019B1Pt.transSquare]
  exact Putnam2019B1Pt.ne_zero_of_mem_shell hzero rfl

private lemma putnam2019B1_allSquares_card (n : ℕ) :
    (putnam2019B1_allSquares n).card = 5 * n + 1 := by
  rw [putnam2019B1_allSquares]
  rw [Finset.card_union_of_disjoint (putnam2019B1_shell_transSquares_disjoint n)]
  rw [putnam2019B1_shellSquares_card, putnam2019B1_transSquares_card]
  omega

private lemma putnam2019B1_mem_Pn_of_shell
    {n : ℕ} {Pn : Set Putnam2019B1Pt}
    (hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨
      (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
    {k : ℕ} (hk : k ≤ n) {p : Putnam2019B1Pt}
    (hp : p ∈ Putnam2019B1Pt.shell k) :
    p ∈ Pn := by
  rw [hPn]
  exact Or.inr ⟨k, hk, Putnam2019B1Pt.mem_shell_qnorm hp⟩

private lemma putnam2019B1_shell_subset_Pn
    {n : ℕ} {Pn : Set Putnam2019B1Pt}
    (hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨
      (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
    {k : ℕ} (hk : k ≤ n) :
    (Putnam2019B1Pt.shell k : Set Putnam2019B1Pt) ⊆ Pn := by
  intro p hp
  exact putnam2019B1_mem_Pn_of_shell hPn hk hp

private lemma putnam2019B1_zero_mem_Pn
    {n : ℕ} {Pn : Set Putnam2019B1Pt}
    (hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨
      (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)}) :
    (0 : Putnam2019B1Pt) ∈ Pn := by
  rw [hPn]
  exact Or.inl ⟨rfl, rfl⟩

private lemma putnam2019B1_rot_mem_shell_of_mem_shell
    {k : ℕ} {p : Putnam2019B1Pt} (hp : p ∈ Putnam2019B1Pt.shell k) :
    Putnam2019B1Pt.rot p ∈ Putnam2019B1Pt.shell k := by
  rw [← Putnam2019B1Pt.qnorm_pow_two_iff_mem_shell]
  rw [Putnam2019B1Pt.qnorm_rot, Putnam2019B1Pt.mem_shell_qnorm hp]

private lemma putnam2019B1_add_rot_mem_next_shell
    {k : ℕ} {p : Putnam2019B1Pt} (hp : p ∈ Putnam2019B1Pt.shell k) :
    p + Putnam2019B1Pt.rot p ∈ Putnam2019B1Pt.shell (k + 1) := by
  rw [← Putnam2019B1Pt.qnorm_pow_two_iff_mem_shell]
  calc
    Putnam2019B1Pt.qnorm (p + Putnam2019B1Pt.rot p)
        = 2 * Putnam2019B1Pt.qnorm p := Putnam2019B1Pt.qnorm_add_rot p
    _ = 2 * (2 : ℤ) ^ k := by rw [Putnam2019B1Pt.mem_shell_qnorm hp]
    _ = (2 : ℤ) ^ (k + 1) := by ring

private lemma putnam2019B1_transSquare_subset_Pn
    {n : ℕ} {Pn : Set Putnam2019B1Pt}
    (hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨
      (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
    {k : ℕ} (hk : k < n) {p : Putnam2019B1Pt}
    (hp : p ∈ Putnam2019B1Pt.shell k) :
    (Putnam2019B1Pt.transSquare p : Set Putnam2019B1Pt) ⊆ Pn := by
  intro q hq
  have hcases :
      q = 0 ∨ q = p ∨ q = p + Putnam2019B1Pt.rot p ∨
        q = Putnam2019B1Pt.rot p := by
    simpa [Putnam2019B1Pt.transSquare] using hq
  rcases hcases with rfl | rfl | rfl | rfl
  · exact putnam2019B1_zero_mem_Pn hPn
  · exact putnam2019B1_mem_Pn_of_shell hPn (le_of_lt hk) hp
  · exact putnam2019B1_mem_Pn_of_shell hPn (Nat.succ_le_of_lt hk)
      (putnam2019B1_add_rot_mem_next_shell hp)
  · exact putnam2019B1_mem_Pn_of_shell hPn (le_of_lt hk)
      (putnam2019B1_rot_mem_shell_of_mem_shell hp)

private lemma putnam2019B1_allSquares_subset_target
    {n : ℕ} {Pn : Set Putnam2019B1Pt}
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (sPnsquare : Finset Putnam2019B1Pt → Prop)
    (hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨
      (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (sPnsquare_def : ∀ sPn : Finset Putnam2019B1Pt, sPnsquare sPn ↔
      (sPn.card = 4 ∧ ∃ p4 : Fin 4 → Putnam2019B1Pt, Set.range p4 = sPn ∧
        (∃ s > 0, ∀ i : Fin 4,
          dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = s) ∧
        (dist (pZtoR (p4 0)) (pZtoR (p4 2)) =
          dist (pZtoR (p4 1)) (pZtoR (p4 3)))))
    {s : Finset Putnam2019B1Pt} (hs : s ∈ putnam2019B1_allSquares n) :
    (s : Set Putnam2019B1Pt) ⊆ Pn ∧ sPnsquare s := by
  rw [putnam2019B1_allSquares] at hs
  rcases Finset.mem_union.mp hs with hshell | htrans
  · rcases putnam2019B1_mem_shellSquares.mp hshell with ⟨k, hk, rfl⟩
    exact ⟨putnam2019B1_shell_subset_Pn hPn hk,
      putnam2019B1_shell_square pZtoR hpZtoR sPnsquare sPnsquare_def k⟩
  · rcases putnam2019B1_mem_transSquares.mp htrans with ⟨k, hk, p, hp, rfl⟩
    exact ⟨putnam2019B1_transSquare_subset_Pn hPn hk hp,
      putnam2019B1_trans_square pZtoR hpZtoR sPnsquare sPnsquare_def
        (by
          exact ne_of_gt (Putnam2019B1Pt.qnorm_pos_of_mem_shell hp))⟩

private lemma putnam2019B1_shell_of_mem_Pn_ne_zero
    {n : ℕ} {Pn : Set Putnam2019B1Pt}
    (hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨
      (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
    {p : Putnam2019B1Pt} (hpPn : p ∈ Pn) (hp0 : p ≠ 0) :
    ∃ k ≤ n, p ∈ Putnam2019B1Pt.shell k := by
  rw [hPn] at hpPn
  rcases hpPn with hzero | hpow
  · apply False.elim
    apply hp0
    ext i
    fin_cases i
    · exact hzero.1
    · exact hzero.2
  · rcases hpow with ⟨k, hk, hq⟩
    exact ⟨k, hk, (Putnam2019B1Pt.qnorm_pow_two_iff_mem_shell k p).mp hq⟩

private lemma Putnam2019B1Pt.same_shell_cases
    {k : ℕ} {p q : Putnam2019B1Pt}
    (hp : p ∈ Putnam2019B1Pt.shell k) (hq : q ∈ Putnam2019B1Pt.shell k) :
    q = p ∨ q = -p ∨ q = Putnam2019B1Pt.rot p ∨
      q = -Putnam2019B1Pt.rot p := by
  have hpcases :
      p = Putnam2019B1Pt.base k ∨
        p = Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) ∨
        p = -Putnam2019B1Pt.base k ∨
        p = -Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) := by
    simpa [Putnam2019B1Pt.shell] using hp
  have hqcases :
      q = Putnam2019B1Pt.base k ∨
        q = Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) ∨
        q = -Putnam2019B1Pt.base k ∨
        q = -Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) := by
    simpa [Putnam2019B1Pt.shell] using hq
  rcases hpcases with rfl | rfl | rfl | rfl <;>
    rcases hqcases with rfl | rfl | rfl | rfl <;>
    simp [Putnam2019B1Pt.rot_rot]

private lemma Putnam2019B1Pt.shell_eq_orbit
    {k : ℕ} {p : Putnam2019B1Pt} (hp : p ∈ Putnam2019B1Pt.shell k) :
    Putnam2019B1Pt.shell k =
      {p, Putnam2019B1Pt.rot p, -p, -Putnam2019B1Pt.rot p} := by
  have hpcases :
      p = Putnam2019B1Pt.base k ∨
        p = Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) ∨
        p = -Putnam2019B1Pt.base k ∨
        p = -Putnam2019B1Pt.rot (Putnam2019B1Pt.base k) := by
    simpa [Putnam2019B1Pt.shell] using hp
  ext q
  rcases hpcases with rfl | rfl | rfl | rfl <;>
    simp [Putnam2019B1Pt.shell, Putnam2019B1Pt.rot_rot, or_assoc, or_left_comm, or_comm]

private lemma putnam2019B1_range_eq_shell_of_order
    {k : ℕ} {p : Putnam2019B1Pt} (hp : p ∈ Putnam2019B1Pt.shell k)
    {p4 : Fin 4 → Putnam2019B1Pt}
    (h0 : p4 0 = p) (h1 : p4 1 = Putnam2019B1Pt.rot p)
    (h2 : p4 2 = -p) (h3 : p4 3 = -Putnam2019B1Pt.rot p) :
    Set.range p4 = Putnam2019B1Pt.shell k := by
  rw [Putnam2019B1Pt.shell_eq_orbit hp]
  ext q
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [h0, h1, h2, h3]
  · intro hq
    have hcases :
        q = p ∨ q = Putnam2019B1Pt.rot p ∨ q = -p ∨
          q = -Putnam2019B1Pt.rot p := by
      simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩

private lemma Putnam2019B1Pt.same_shell_add_mem_next
    {k : ℕ} {p q : Putnam2019B1Pt}
    (hp : p ∈ Putnam2019B1Pt.shell k) (hq : q ∈ Putnam2019B1Pt.shell k)
    (hadd : p + q ∈ Putnam2019B1Pt.shell (k + 1)) :
    q = Putnam2019B1Pt.rot p ∨ q = -Putnam2019B1Pt.rot p := by
  rcases Putnam2019B1Pt.same_shell_cases hp hq with hpq | hneg | hrot | hnegrot
  · exfalso
    have hsum : p + q = 2 • p := by
      rw [hpq]
      ext i
      simp [two_mul]
    have hqnorm := Putnam2019B1Pt.mem_shell_qnorm hadd
    have hpqnorm := Putnam2019B1Pt.mem_shell_qnorm hp
    rw [hsum, Putnam2019B1Pt.qnorm_two_smul, hpqnorm] at hqnorm
    have hsucc : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    rw [hsucc] at hqnorm
    have hpos : 0 < (2 : ℤ) ^ k := by positivity
    nlinarith
  · exfalso
    have hzero : p + q = 0 := by
      rw [hneg]
      ext i
      simp
    have hne := Putnam2019B1Pt.ne_zero_of_mem_shell hadd
    exact hne hzero
  · exact Or.inl hrot
  · exact Or.inr hnegrot

private lemma putnam2019B1_zero_at_zero_mem_transSquares
    {n : ℕ} {Pn : Set Putnam2019B1Pt}
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨
      (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    {s : Finset Putnam2019B1Pt} {p4 : Fin 4 → Putnam2019B1Pt}
    (hsubset : (s : Set Putnam2019B1Pt) ⊆ Pn)
    (hcard : s.card = 4) (hrange : Set.range p4 = s)
    (hsides : ∃ a > 0, ∀ i : Fin 4,
      dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = a)
    (hdiag : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) =
      dist (pZtoR (p4 1)) (pZtoR (p4 3)))
    (hp0 : p4 0 = 0) :
    s ∈ putnam2019B1_transSquares n := by
  have hinj := putnam2019B1_p4_injective hcard hrange
  have hne02 : p4 0 ≠ p4 2 := by
    intro h
    have hfin : (0 : Fin 4) = 2 := hinj h
    exact (by decide : (0 : Fin 4) ≠ 2) hfin
  have hvertexPn : ∀ i : Fin 4, p4 i ∈ Pn := by
    intro i
    apply hsubset
    have hi : p4 i ∈ Set.range p4 := ⟨i, rfl⟩
    rw [hrange] at hi
    simpa using hi
  have hne1 : p4 1 ≠ 0 := by
    intro h
    have hfin : (1 : Fin 4) = 0 := hinj (by rw [h, hp0])
    norm_num at hfin
  have hne2 : p4 2 ≠ 0 := by
    intro h
    have hfin : (2 : Fin 4) = 0 := hinj (by rw [h, hp0])
    exact (by decide : (2 : Fin 4) ≠ 0) hfin
  have hne3 : p4 3 ≠ 0 := by
    intro h
    have hfin : (3 : Fin 4) = 0 := hinj (by rw [h, hp0])
    exact (by decide : (3 : Fin 4) ≠ 0) hfin
  rcases putnam2019B1_shell_of_mem_Pn_ne_zero hPn (hvertexPn 1) hne1 with
    ⟨k1, hk1n, hk1mem⟩
  rcases putnam2019B1_shell_of_mem_Pn_ne_zero hPn (hvertexPn 2) hne2 with
    ⟨k2, hk2n, hk2mem⟩
  rcases putnam2019B1_shell_of_mem_Pn_ne_zero hPn (hvertexPn 3) hne3 with
    ⟨k3, hk3n, hk3mem⟩
  have hqsum := putnam2019B1_square_qnorm_sum pZtoR hpZtoR p4 hne02 hsides hdiag
  have hpowInt : (2 : ℤ) ^ k2 = (2 : ℤ) ^ k1 + (2 : ℤ) ^ k3 := by
    simpa [hp0, Putnam2019B1Pt.qnorm_zero, Putnam2019B1Pt.mem_shell_qnorm hk1mem,
      Putnam2019B1Pt.mem_shell_qnorm hk2mem, Putnam2019B1Pt.mem_shell_qnorm hk3mem]
      using hqsum
  have hpowNat : 2 ^ k2 = 2 ^ k1 + 2 ^ k3 := by
    exact_mod_cast hpowInt
  obtain ⟨hk13, hk21⟩ := putnam2019B1_pow_eq_pow_add_pow hpowNat
  subst k3
  have hk2eq : k2 = k1 + 1 := hk21
  have hk1lt : k1 < n := by omega
  have hmid := putnam2019B1_square_midpoint_int pZtoR hpZtoR p4 hne02 hsides hdiag
  have hp2sum : p4 2 = p4 1 + p4 3 := by
    ext i
    have hi := congrFun hmid i
    simpa [hp0, Pi.add_apply] using hi
  have hadd : p4 1 + p4 3 ∈ Putnam2019B1Pt.shell (k1 + 1) := by
    rw [← hp2sum]
    simpa [hk2eq] using hk2mem
  rcases Putnam2019B1Pt.same_shell_add_mem_next hk1mem hk3mem hadd with hrot | hnegrot
  · apply putnam2019B1_mem_transSquares.mpr
    refine ⟨k1, hk1lt, p4 1, hk1mem, ?_⟩
    ext q
    constructor
    · intro hq
      have hqr : q ∈ Set.range p4 := by
        rw [hrange]
        simpa using hq
      rcases hqr with ⟨i, rfl⟩
      fin_cases i <;> simp [Putnam2019B1Pt.transSquare, hp0, hp2sum, hrot]
    · intro hq
      have hcases :
          q = 0 ∨ q = p4 1 ∨ q = p4 1 + Putnam2019B1Pt.rot (p4 1) ∨
            q = Putnam2019B1Pt.rot (p4 1) := by
        simpa [Putnam2019B1Pt.transSquare] using hq
      have hqr : q ∈ Set.range p4 := by
        rcases hcases with rfl | rfl | rfl | rfl
        · exact ⟨0, hp0⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, by rw [hp2sum, hrot]⟩
        · exact ⟨3, hrot⟩
      rw [hrange] at hqr
      simpa using hqr
  · apply putnam2019B1_mem_transSquares.mpr
    refine ⟨k1, hk1lt, p4 3, hk3mem, ?_⟩
    have hrot3 : Putnam2019B1Pt.rot (p4 3) = p4 1 := by
      rw [hnegrot]
      simp
    ext q
    constructor
    · intro hq
      have hqr : q ∈ Set.range p4 := by
        rw [hrange]
        simpa using hq
      rcases hqr with ⟨i, rfl⟩
      fin_cases i <;> simp [Putnam2019B1Pt.transSquare, hp0, hp2sum, hrot3, add_comm]
    · intro hq
      have hcases :
          q = 0 ∨ q = p4 3 ∨ q = p4 3 + Putnam2019B1Pt.rot (p4 3) ∨
            q = Putnam2019B1Pt.rot (p4 3) := by
        simpa [Putnam2019B1Pt.transSquare] using hq
      have hqr : q ∈ Set.range p4 := by
        rcases hcases with rfl | rfl | rfl | rfl
        · exact ⟨0, hp0⟩
        · exact ⟨3, rfl⟩
        · exact ⟨2, by rw [hp2sum, hrot3, add_comm]⟩
        · exact ⟨1, hrot3.symm⟩
      rw [hrange] at hqr
      simpa using hqr

private def Putnam2019B1Pt.dot (p q : Putnam2019B1Pt) : ℤ :=
  p 0 * q 0 + p 1 * q 1

private lemma Putnam2019B1Pt.dot_comm (p q : Putnam2019B1Pt) :
    Putnam2019B1Pt.dot p q = Putnam2019B1Pt.dot q p := by
  simp [Putnam2019B1Pt.dot]
  ring

private lemma Putnam2019B1Pt.qnorm_add_eq (p q : Putnam2019B1Pt) :
    Putnam2019B1Pt.qnorm (p + q) =
      Putnam2019B1Pt.qnorm p + Putnam2019B1Pt.qnorm q +
        2 * Putnam2019B1Pt.dot p q := by
  simp [Putnam2019B1Pt.qnorm, Putnam2019B1Pt.dot]
  ring

private lemma Putnam2019B1Pt.qnorm_sub_eq (p q : Putnam2019B1Pt) :
    Putnam2019B1Pt.qnorm (p - q) =
      Putnam2019B1Pt.qnorm p + Putnam2019B1Pt.qnorm q -
        2 * Putnam2019B1Pt.dot p q := by
  simp [Putnam2019B1Pt.qnorm, Putnam2019B1Pt.dot, sub_eq_add_neg]
  ring

private lemma Putnam2019B1Pt.det_dot_identity (p q : Putnam2019B1Pt) :
    Putnam2019B1Pt.dot p q ^ 2 + (p 0 * q 1 - p 1 * q 0) ^ 2 =
      Putnam2019B1Pt.qnorm p * Putnam2019B1Pt.qnorm q := by
  simp [Putnam2019B1Pt.dot, Putnam2019B1Pt.qnorm]
  ring

private lemma Putnam2019B1Pt.dot_rot_eq_det (p q : Putnam2019B1Pt) :
    Putnam2019B1Pt.dot (Putnam2019B1Pt.rot p) q =
      -(p 1 * q 0) + p 0 * q 1 := by
  simp [Putnam2019B1Pt.dot]

private lemma Putnam2019B1Pt.eq_or_eq_neg_of_qnorm_eq_of_rot_dot_eq_zero
    {w v : Putnam2019B1Pt}
    (hw : Putnam2019B1Pt.qnorm w ≠ 0)
    (hv : Putnam2019B1Pt.qnorm v = Putnam2019B1Pt.qnorm w)
    (hdot : Putnam2019B1Pt.dot (Putnam2019B1Pt.rot w) v = 0) :
    v = w ∨ v = -w := by
  have hdet : w 0 * v 1 - w 1 * v 0 = 0 := by
    have h := hdot
    rw [Putnam2019B1Pt.dot_rot_eq_det] at h
    linarith
  have hid := Putnam2019B1Pt.det_dot_identity w v
  rw [hdet, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, hv] at hid
  have hid' : Putnam2019B1Pt.dot w v ^ 2 = Putnam2019B1Pt.qnorm w ^ 2 := by
    simpa [pow_two] using hid
  have hdotwv : Putnam2019B1Pt.dot w v = Putnam2019B1Pt.qnorm w ∨
      Putnam2019B1Pt.dot w v = -Putnam2019B1Pt.qnorm w := by
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hid'
  rcases hdotwv with hpos | hneg
  · left
    have hq : Putnam2019B1Pt.qnorm (v - w) = 0 := by
      rw [Putnam2019B1Pt.qnorm_sub_eq, hv, Putnam2019B1Pt.dot_comm, hpos]
      ring
    exact sub_eq_zero.mp (Putnam2019B1Pt.eq_zero_of_qnorm_eq_zero hq)
  · right
    have hq : Putnam2019B1Pt.qnorm (v + w) = 0 := by
      rw [Putnam2019B1Pt.qnorm_add_eq, hv, Putnam2019B1Pt.dot_comm, hneg]
      ring
    exact eq_neg_of_add_eq_zero_left (Putnam2019B1Pt.eq_zero_of_qnorm_eq_zero hq)

private lemma putnam2019B1_two_pow_ne_five_mul_two_pow {a c : ℕ} :
    (2 : ℤ) ^ c ≠ 5 * (2 : ℤ) ^ a := by
  intro h
  have hNat5 : 2 ^ c = 5 * 2 ^ a := by
    exact_mod_cast h
  have hNat : 2 ^ c = 2 ^ a + 2 ^ (a + 2) := by
    calc
      2 ^ c = 5 * 2 ^ a := hNat5
      _ = 2 ^ a + 2 ^ (a + 2) := by ring
  obtain ⟨ha, _hc⟩ := putnam2019B1_pow_eq_pow_add_pow hNat
  omega

private lemma putnam2019B1_square_side_qnorm_eq
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (p4 : Fin 4 → Putnam2019B1Pt)
    (hsides : ∃ a > 0, ∀ i : Fin 4,
      dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = a) :
    Putnam2019B1Pt.qnorm (p4 1 - p4 0) =
      Putnam2019B1Pt.qnorm (p4 2 - p4 1) := by
  rcases hsides with ⟨a, _ha, hs⟩
  have h01 : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 1)) = a := by
    simpa using hs 0
  have h12 : dist (pZtoR (p4 1) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) = a := by
    simpa using hs 1
  have hdist : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 1)) =
      dist (pZtoR (p4 1) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) := by
    rw [h01, h12]
  have hsq := congrArg (fun x : ℝ => x ^ 2) hdist
  have hq : Putnam2019B1Pt.qnorm (p4 0 - p4 1) =
      Putnam2019B1Pt.qnorm (p4 1 - p4 2) := by
    apply Int.cast_injective (α := ℝ)
    simpa [putnam2019B1_dist_sq_qnorm_sub pZtoR hpZtoR, dist_comm] using hsq
  dsimp [Putnam2019B1Pt.qnorm] at hq ⊢
  ring_nf at hq ⊢
  exact hq

private lemma putnam2019B1_square_adjacent_dot_zero
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (p4 : Fin 4 → Putnam2019B1Pt)
    (hne : p4 0 ≠ p4 2)
    (hsides : ∃ a > 0, ∀ i : Fin 4,
      dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = a)
    (hdiag : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) =
      dist (pZtoR (p4 1)) (pZtoR (p4 3))) :
    Putnam2019B1Pt.dot (p4 1 - p4 0) (p4 2 - p4 1) = 0 := by
  have hmid := putnam2019B1_square_midpoint_int pZtoR hpZtoR p4 hne hsides hdiag
  have hdiagQ : Putnam2019B1Pt.qnorm (p4 0 - p4 2) =
      Putnam2019B1Pt.qnorm (p4 1 - p4 3) := by
    apply Int.cast_injective (α := ℝ)
    have hsq := congrArg (fun x : ℝ => x ^ 2) hdiag
    simpa [putnam2019B1_dist_sq_qnorm_sub pZtoR hpZtoR] using hsq
  have hm0 : p4 3 0 = p4 0 0 + p4 2 0 - p4 1 0 := by
    have h := congrFun hmid 0
    change p4 0 0 + p4 2 0 = p4 1 0 + p4 3 0 at h
    omega
  have hm1 : p4 3 1 = p4 0 1 + p4 2 1 - p4 1 1 := by
    have h := congrFun hmid 1
    change p4 0 1 + p4 2 1 = p4 1 1 + p4 3 1 at h
    omega
  dsimp [Putnam2019B1Pt.qnorm] at hdiagQ
  rw [hm0, hm1] at hdiagQ
  dsimp [Putnam2019B1Pt.dot]
  ring_nf at hdiagQ ⊢
  nlinarith

private lemma putnam2019B1_nozero_case01_range_shell
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    {p4 : Fin 4 → Putnam2019B1Pt}
    (hinj : Function.Injective p4)
    (hsides : ∃ a > 0, ∀ i : Fin 4,
      dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = a)
    (hdiag : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) =
      dist (pZtoR (p4 1)) (pZtoR (p4 3)))
    {a c : ℕ}
    (h0 : p4 0 ∈ Putnam2019B1Pt.shell a)
    (h1 : p4 1 ∈ Putnam2019B1Pt.shell a)
    (h2 : p4 2 ∈ Putnam2019B1Pt.shell c)
    (_h3 : p4 3 ∈ Putnam2019B1Pt.shell c) :
    Set.range p4 = Putnam2019B1Pt.shell a := by
  have hne02 : p4 0 ≠ p4 2 := by
    intro h
    have hfin : (0 : Fin 4) = 2 := hinj h
    exact (by decide : (0 : Fin 4) ≠ 2) hfin
  have hside := putnam2019B1_square_side_qnorm_eq pZtoR hpZtoR p4 hsides
  have hdot := putnam2019B1_square_adjacent_dot_zero pZtoR hpZtoR p4 hne02 hsides hdiag
  have hmid := putnam2019B1_square_midpoint_int pZtoR hpZtoR p4 hne02 hsides hdiag
  have hne01 : p4 1 ≠ p4 0 := by
    intro h
    have hfin : (1 : Fin 4) = 0 := hinj h
    exact (by decide : (1 : Fin 4) ≠ 0) hfin
  rcases Putnam2019B1Pt.same_shell_cases h0 h1 with hsame | hopp | hrot | hnegrot
  · exact (hne01 hsame).elim
  · let w : Putnam2019B1Pt := 2 • Putnam2019B1Pt.rot (p4 0)
    have hwq : Putnam2019B1Pt.qnorm w ≠ 0 := by
      have hqw : Putnam2019B1Pt.qnorm w = 4 * Putnam2019B1Pt.qnorm (p4 0) := by
        dsimp [w]
        rw [Putnam2019B1Pt.qnorm_two_smul, Putnam2019B1Pt.qnorm_rot]
      rw [hqw, Putnam2019B1Pt.mem_shell_qnorm h0]
      exact ne_of_gt (by positivity)
    have hvq : Putnam2019B1Pt.qnorm (p4 2 - p4 1) = Putnam2019B1Pt.qnorm w := by
      rw [← hside]
      simp [w, hopp, Putnam2019B1Pt.qnorm, Putnam2019B1Pt.rot, Putnam2019B1Pt.mk,
        sub_eq_add_neg]
      ring_nf
    have hvdot : Putnam2019B1Pt.dot (Putnam2019B1Pt.rot w) (p4 2 - p4 1) = 0 := by
      simp [w, hopp, Putnam2019B1Pt.dot, Putnam2019B1Pt.rot, Putnam2019B1Pt.mk,
        sub_eq_add_neg] at hdot ⊢
      ring_nf at hdot ⊢
      linarith
    have hv := Putnam2019B1Pt.eq_or_eq_neg_of_qnorm_eq_of_rot_dot_eq_zero hwq hvq hvdot
    rcases hv with hv | hv
    · have hC : p4 2 = p4 1 + w := by
        ext i
        have hi := congrFun hv i
        simp [sub_eq_add_neg] at hi ⊢
        omega
      have hCq : Putnam2019B1Pt.qnorm (p4 2) = 5 * Putnam2019B1Pt.qnorm (p4 0) := by
        simp [hC, hopp, w, Putnam2019B1Pt.qnorm, Putnam2019B1Pt.rot,
          Putnam2019B1Pt.mk]
        ring_nf
      have hbad : (2 : ℤ) ^ c = 5 * (2 : ℤ) ^ a := by
        rw [← Putnam2019B1Pt.mem_shell_qnorm h2, hCq,
          Putnam2019B1Pt.mem_shell_qnorm h0]
      exact (putnam2019B1_two_pow_ne_five_mul_two_pow hbad).elim
    · have hC : p4 2 = p4 1 - w := by
        ext i
        have hi := congrFun hv i
        simp [sub_eq_add_neg] at hi ⊢
        omega
      have hCq : Putnam2019B1Pt.qnorm (p4 2) = 5 * Putnam2019B1Pt.qnorm (p4 0) := by
        simp [hC, hopp, w, Putnam2019B1Pt.qnorm, Putnam2019B1Pt.rot,
          Putnam2019B1Pt.mk]
        ring_nf
      have hbad : (2 : ℤ) ^ c = 5 * (2 : ℤ) ^ a := by
        rw [← Putnam2019B1Pt.mem_shell_qnorm h2, hCq,
          Putnam2019B1Pt.mem_shell_qnorm h0]
      exact (putnam2019B1_two_pow_ne_five_mul_two_pow hbad).elim
  · let w : Putnam2019B1Pt := p4 0 + Putnam2019B1Pt.rot (p4 0)
    have hwq : Putnam2019B1Pt.qnorm w ≠ 0 := by
      have hqw : Putnam2019B1Pt.qnorm w = 2 * Putnam2019B1Pt.qnorm (p4 0) := by
        dsimp [w]
        rw [Putnam2019B1Pt.qnorm_add_rot]
      rw [hqw, Putnam2019B1Pt.mem_shell_qnorm h0]
      exact ne_of_gt (by positivity)
    have hvq : Putnam2019B1Pt.qnorm (p4 2 - p4 1) = Putnam2019B1Pt.qnorm w := by
      rw [← hside]
      simp [w, hrot, Putnam2019B1Pt.qnorm, Putnam2019B1Pt.rot, Putnam2019B1Pt.mk,
        sub_eq_add_neg]
      ring_nf
    have hvdot : Putnam2019B1Pt.dot (Putnam2019B1Pt.rot w) (p4 2 - p4 1) = 0 := by
      simp [w, hrot, Putnam2019B1Pt.dot, Putnam2019B1Pt.rot, Putnam2019B1Pt.mk,
        sub_eq_add_neg] at hdot ⊢
      ring_nf at hdot ⊢
      linarith
    have hv := Putnam2019B1Pt.eq_or_eq_neg_of_qnorm_eq_of_rot_dot_eq_zero hwq hvq hvdot
    rcases hv with hv | hv
    · have hC : p4 2 = p4 1 + w := by
        ext i
        have hi := congrFun hv i
        simp [sub_eq_add_neg] at hi ⊢
        omega
      have hCq : Putnam2019B1Pt.qnorm (p4 2) = 5 * Putnam2019B1Pt.qnorm (p4 0) := by
        simp [hC, hrot, w, Putnam2019B1Pt.qnorm, Putnam2019B1Pt.rot,
          Putnam2019B1Pt.mk]
        ring_nf
      have hbad : (2 : ℤ) ^ c = 5 * (2 : ℤ) ^ a := by
        rw [← Putnam2019B1Pt.mem_shell_qnorm h2, hCq,
          Putnam2019B1Pt.mem_shell_qnorm h0]
      exact (putnam2019B1_two_pow_ne_five_mul_two_pow hbad).elim
    · have hC : p4 2 = -p4 0 := by
        ext i
        have hi := congrFun hv i
        simp [w, hrot, sub_eq_add_neg] at hi ⊢
        omega
      have hD : p4 3 = -Putnam2019B1Pt.rot (p4 0) := by
        ext i
        have hi := congrFun hmid i
        simp [hrot, hC, Pi.add_apply] at hi ⊢
        omega
      exact putnam2019B1_range_eq_shell_of_order h0 rfl hrot hC hD
  · let w : Putnam2019B1Pt := p4 0 - Putnam2019B1Pt.rot (p4 0)
    have hwq : Putnam2019B1Pt.qnorm w ≠ 0 := by
      have hqw : Putnam2019B1Pt.qnorm w = 2 * Putnam2019B1Pt.qnorm (p4 0) := by
        dsimp [w]
        rw [Putnam2019B1Pt.qnorm_sub_rot]
      rw [hqw, Putnam2019B1Pt.mem_shell_qnorm h0]
      exact ne_of_gt (by positivity)
    have hvq : Putnam2019B1Pt.qnorm (p4 2 - p4 1) = Putnam2019B1Pt.qnorm w := by
      rw [← hside]
      simp [w, hnegrot, Putnam2019B1Pt.qnorm, Putnam2019B1Pt.rot,
        Putnam2019B1Pt.mk, sub_eq_add_neg]
      ring_nf
    have hvdot : Putnam2019B1Pt.dot (Putnam2019B1Pt.rot w) (p4 2 - p4 1) = 0 := by
      simp [w, hnegrot, Putnam2019B1Pt.dot, Putnam2019B1Pt.rot,
        Putnam2019B1Pt.mk, sub_eq_add_neg] at hdot ⊢
      ring_nf at hdot ⊢
      linarith
    have hv := Putnam2019B1Pt.eq_or_eq_neg_of_qnorm_eq_of_rot_dot_eq_zero hwq hvq hvdot
    rcases hv with hv | hv
    · have hC : p4 2 = p4 1 + w := by
        ext i
        have hi := congrFun hv i
        simp [sub_eq_add_neg] at hi ⊢
        omega
      have hCq : Putnam2019B1Pt.qnorm (p4 2) = 5 * Putnam2019B1Pt.qnorm (p4 0) := by
        simp [hC, hnegrot, w, Putnam2019B1Pt.qnorm, Putnam2019B1Pt.rot,
          Putnam2019B1Pt.mk]
        ring_nf
      have hbad : (2 : ℤ) ^ c = 5 * (2 : ℤ) ^ a := by
        rw [← Putnam2019B1Pt.mem_shell_qnorm h2, hCq,
          Putnam2019B1Pt.mem_shell_qnorm h0]
      exact (putnam2019B1_two_pow_ne_five_mul_two_pow hbad).elim
    · have hC : p4 2 = -p4 0 := by
        ext i
        have hi := congrFun hv i
        simp [w, hnegrot, sub_eq_add_neg] at hi ⊢
        omega
      have hD : p4 3 = Putnam2019B1Pt.rot (p4 0) := by
        ext i
        have hi := congrFun hmid i
        simp [hnegrot, hC, Pi.add_apply] at hi ⊢
        omega
      -- Reorder by proving the same range extentionally.
      rw [Putnam2019B1Pt.shell_eq_orbit h0]
      ext q
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [hnegrot, hC, hD, Putnam2019B1Pt.rot_rot,
          or_assoc, or_left_comm, or_comm]
      · intro hq
        have hcases :
            q = p4 0 ∨ q = Putnam2019B1Pt.rot (p4 0) ∨ q = -p4 0 ∨
              q = -Putnam2019B1Pt.rot (p4 0) := by
          simpa using hq
        rcases hcases with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨3, hD⟩
        · exact ⟨2, hC⟩
        · exact ⟨1, hnegrot⟩

private lemma putnam2019B1_rev4_range (p4 : Fin 4 → Putnam2019B1Pt) :
    Set.range (putnam2019B1_rev4 p4) = Set.range p4 := by
  ext q
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [putnam2019B1_rev4]
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

private lemma putnam2019B1_rev4_injective {p4 : Fin 4 → Putnam2019B1Pt}
    (hinj : Function.Injective p4) :
    Function.Injective (putnam2019B1_rev4 p4) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [putnam2019B1_rev4] at h ⊢
  all_goals
    try exact hinj h
  all_goals
    have hfin := hinj h
    first | exact (by decide : (0 : Fin 4) ≠ 1) hfin
          | exact (by decide : (0 : Fin 4) ≠ 2) hfin
          | exact (by decide : (0 : Fin 4) ≠ 3) hfin
          | exact (by decide : (1 : Fin 4) ≠ 0) hfin
          | exact (by decide : (1 : Fin 4) ≠ 2) hfin
          | exact (by decide : (1 : Fin 4) ≠ 3) hfin
          | exact (by decide : (2 : Fin 4) ≠ 0) hfin
          | exact (by decide : (2 : Fin 4) ≠ 1) hfin
          | exact (by decide : (2 : Fin 4) ≠ 3) hfin
          | exact (by decide : (3 : Fin 4) ≠ 0) hfin
          | exact (by decide : (3 : Fin 4) ≠ 1) hfin
          | exact (by decide : (3 : Fin 4) ≠ 2) hfin

private lemma putnam2019B1_rev4_sides
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    {p4 : Fin 4 → Putnam2019B1Pt}
    (hsides : ∃ a > 0, ∀ i : Fin 4,
      dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = a) :
    ∃ a > 0, ∀ i : Fin 4,
      dist (pZtoR ((putnam2019B1_rev4 p4) i) : EuclideanSpace ℝ (Fin 2))
        (pZtoR ((putnam2019B1_rev4 p4) (i + 1))) = a := by
  rcases hsides with ⟨a, ha, hs⟩
  refine ⟨a, ha, ?_⟩
  intro i
  fin_cases i
  · simpa [putnam2019B1_rev4, dist_comm] using hs 3
  · simpa [putnam2019B1_rev4, dist_comm] using hs 2
  · simpa [putnam2019B1_rev4, dist_comm] using hs 1
  · simpa [putnam2019B1_rev4, dist_comm] using hs 0

private lemma putnam2019B1_rev4_diag
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    {p4 : Fin 4 → Putnam2019B1Pt}
    (hdiag : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) =
      dist (pZtoR (p4 1)) (pZtoR (p4 3))) :
    dist (pZtoR ((putnam2019B1_rev4 p4) 0) : EuclideanSpace ℝ (Fin 2))
        (pZtoR ((putnam2019B1_rev4 p4) 2)) =
      dist (pZtoR ((putnam2019B1_rev4 p4) 1))
        (pZtoR ((putnam2019B1_rev4 p4) 3)) := by
  simpa [putnam2019B1_rev4, dist_comm] using hdiag

private lemma putnam2019B1_shift4_range (r : Fin 4) (p4 : Fin 4 → Putnam2019B1Pt) :
    Set.range (putnam2019B1_shift4 r p4) = Set.range p4 := by
  ext q
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨r + i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i - r, ?_⟩
    simp [putnam2019B1_shift4, add_comm, add_left_comm, add_assoc]

private lemma putnam2019B1_shift4_sides
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    {p4 : Fin 4 → Putnam2019B1Pt} (r : Fin 4)
    (hsides : ∃ a > 0, ∀ i : Fin 4,
      dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = a) :
    ∃ a > 0, ∀ i : Fin 4,
      dist (pZtoR ((putnam2019B1_shift4 r p4) i) : EuclideanSpace ℝ (Fin 2))
        (pZtoR ((putnam2019B1_shift4 r p4) (i + 1))) = a := by
  rcases hsides with ⟨a, ha, hs⟩
  refine ⟨a, ha, ?_⟩
  intro i
  simpa [putnam2019B1_shift4, add_assoc] using (hs (r + i))

private lemma putnam2019B1_shift4_diag
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    {p4 : Fin 4 → Putnam2019B1Pt} (r : Fin 4)
    (hdiag : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) =
      dist (pZtoR (p4 1)) (pZtoR (p4 3))) :
    dist (pZtoR ((putnam2019B1_shift4 r p4) 0) : EuclideanSpace ℝ (Fin 2))
        (pZtoR ((putnam2019B1_shift4 r p4) 2)) =
      dist (pZtoR ((putnam2019B1_shift4 r p4) 1))
        (pZtoR ((putnam2019B1_shift4 r p4) 3)) := by
  fin_cases r
  · simpa [putnam2019B1_shift4] using hdiag
  · simpa [putnam2019B1_shift4, dist_comm] using hdiag.symm
  · simpa [putnam2019B1_shift4, dist_comm] using hdiag
  · simpa [putnam2019B1_shift4, dist_comm] using hdiag.symm

private lemma putnam2019B1_shift4_injective {p4 : Fin 4 → Putnam2019B1Pt} (r : Fin 4)
    (hinj : Function.Injective p4) :
    Function.Injective (putnam2019B1_shift4 r p4) := by
  intro i j h
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [putnam2019B1_shift4] at h ⊢
  all_goals
    try exact hinj h
  all_goals
    have hfin := hinj h
    first | exact (by decide : (0 : Fin 4) ≠ 1) hfin
          | exact (by decide : (0 : Fin 4) ≠ 2) hfin
          | exact (by decide : (0 : Fin 4) ≠ 3) hfin
          | exact (by decide : (1 : Fin 4) ≠ 0) hfin
          | exact (by decide : (1 : Fin 4) ≠ 2) hfin
          | exact (by decide : (1 : Fin 4) ≠ 3) hfin
          | exact (by decide : (2 : Fin 4) ≠ 0) hfin
          | exact (by decide : (2 : Fin 4) ≠ 1) hfin
          | exact (by decide : (2 : Fin 4) ≠ 3) hfin
          | exact (by decide : (3 : Fin 4) ≠ 0) hfin
          | exact (by decide : (3 : Fin 4) ≠ 1) hfin
          | exact (by decide : (3 : Fin 4) ≠ 2) hfin

private lemma putnam2019B1_finset_eq_of_range_eq
    {s : Finset Putnam2019B1Pt} {p4 : Fin 4 → Putnam2019B1Pt}
    {t : Finset Putnam2019B1Pt}
    (hrange : Set.range p4 = s) (h : Set.range p4 = t) :
    s = t := by
  ext q
  constructor
  · intro hq
    have hqr : q ∈ Set.range p4 := by
      rw [hrange]
      simpa using hq
    rw [h] at hqr
    simpa using hqr
  · intro hq
    have hqr : q ∈ Set.range p4 := by
      rw [h]
      simpa using hq
    rw [hrange] at hqr
    simpa using hqr

private lemma putnam2019B1_nozero_mem_shellSquares
    {n : ℕ} {Pn : Set Putnam2019B1Pt}
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨
      (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    {s : Finset Putnam2019B1Pt} {p4 : Fin 4 → Putnam2019B1Pt}
    (hsubset : (s : Set Putnam2019B1Pt) ⊆ Pn)
    (hcard : s.card = 4) (hrange : Set.range p4 = s)
    (hsides : ∃ a > 0, ∀ i : Fin 4,
      dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = a)
    (hdiag : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) =
      dist (pZtoR (p4 1)) (pZtoR (p4 3)))
    (hnonzero : ∀ i : Fin 4, p4 i ≠ 0) :
    s ∈ putnam2019B1_shellSquares n := by
  have hinj := putnam2019B1_p4_injective hcard hrange
  have hne02 : p4 0 ≠ p4 2 := by
    intro h
    have hfin : (0 : Fin 4) = 2 := hinj h
    exact (by decide : (0 : Fin 4) ≠ 2) hfin
  have hvertexPn : ∀ i : Fin 4, p4 i ∈ Pn := by
    intro i
    apply hsubset
    have hi : p4 i ∈ Set.range p4 := ⟨i, rfl⟩
    rw [hrange] at hi
    simpa using hi
  rcases putnam2019B1_shell_of_mem_Pn_ne_zero hPn (hvertexPn 0) (hnonzero 0) with
    ⟨k0, hk0n, hk0mem⟩
  rcases putnam2019B1_shell_of_mem_Pn_ne_zero hPn (hvertexPn 1) (hnonzero 1) with
    ⟨k1, hk1n, hk1mem⟩
  rcases putnam2019B1_shell_of_mem_Pn_ne_zero hPn (hvertexPn 2) (hnonzero 2) with
    ⟨k2, hk2n, hk2mem⟩
  rcases putnam2019B1_shell_of_mem_Pn_ne_zero hPn (hvertexPn 3) (hnonzero 3) with
    ⟨k3, hk3n, hk3mem⟩
  have hqsum := putnam2019B1_square_qnorm_sum pZtoR hpZtoR p4 hne02 hsides hdiag
  have hpowInt : (2 : ℤ) ^ k0 + (2 : ℤ) ^ k2 =
      (2 : ℤ) ^ k1 + (2 : ℤ) ^ k3 := by
    simpa [Putnam2019B1Pt.mem_shell_qnorm hk0mem,
      Putnam2019B1Pt.mem_shell_qnorm hk1mem, Putnam2019B1Pt.mem_shell_qnorm hk2mem,
      Putnam2019B1Pt.mem_shell_qnorm hk3mem] using hqsum
  have hpowNat : 2 ^ k0 + 2 ^ k2 = 2 ^ k1 + 2 ^ k3 := by
    exact_mod_cast hpowInt
  rcases putnam2019B1_pow_add_pow_eq_pow_add_pow hpowNat with hpair | hpair
  · rcases hpair with ⟨hk01, hk23⟩
    subst k1
    subst k3
    have hr := putnam2019B1_nozero_case01_range_shell pZtoR hpZtoR hinj hsides hdiag
      hk0mem hk1mem hk2mem hk3mem
    apply putnam2019B1_mem_shellSquares.mpr
    exact ⟨k0, hk0n, putnam2019B1_finset_eq_of_range_eq hrange hr⟩
  · rcases hpair with ⟨hk03, hk21⟩
    subst k3
    subst k2
    let p4r := putnam2019B1_rev4 p4
    have hrangeR : Set.range p4r = Putnam2019B1Pt.shell k0 := by
      have hr := putnam2019B1_nozero_case01_range_shell pZtoR hpZtoR
        (putnam2019B1_rev4_injective hinj)
        (putnam2019B1_rev4_sides pZtoR hsides)
        (putnam2019B1_rev4_diag pZtoR hdiag)
        (by simpa [p4r, putnam2019B1_rev4] using hk0mem)
        (by simpa [p4r, putnam2019B1_rev4] using hk3mem)
        (by simpa [p4r, putnam2019B1_rev4] using hk2mem)
        (by simpa [p4r, putnam2019B1_rev4] using hk1mem)
      simpa [p4r] using hr
    have hrangeOrig : Set.range p4 = Putnam2019B1Pt.shell k0 := by
      rw [← putnam2019B1_rev4_range p4]
      simpa [p4r] using hrangeR
    apply putnam2019B1_mem_shellSquares.mpr
    exact ⟨k0, hk0n, putnam2019B1_finset_eq_of_range_eq hrange hrangeOrig⟩

private lemma putnam2019B1_zero_any_mem_transSquares
    {n : ℕ} {Pn : Set Putnam2019B1Pt}
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨
      (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    {s : Finset Putnam2019B1Pt} {p4 : Fin 4 → Putnam2019B1Pt}
    (hsubset : (s : Set Putnam2019B1Pt) ⊆ Pn)
    (hcard : s.card = 4) (hrange : Set.range p4 = s)
    (hsides : ∃ a > 0, ∀ i : Fin 4,
      dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = a)
    (hdiag : dist (pZtoR (p4 0) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 2)) =
      dist (pZtoR (p4 1)) (pZtoR (p4 3)))
    (hzero : ∃ i : Fin 4, p4 i = 0) :
    s ∈ putnam2019B1_transSquares n := by
  rcases hzero with ⟨i, hi⟩
  let p4s := putnam2019B1_shift4 i p4
  have hranges : Set.range p4s = s := by
    change Set.range (putnam2019B1_shift4 i p4) = s
    rw [putnam2019B1_shift4_range i p4, hrange]
  have hp0 : p4s 0 = 0 := by
    simpa [p4s, putnam2019B1_shift4] using hi
  exact putnam2019B1_zero_at_zero_mem_transSquares pZtoR hPn hpZtoR hsubset hcard
    hranges (putnam2019B1_shift4_sides pZtoR i hsides)
    (putnam2019B1_shift4_diag pZtoR i hdiag) hp0

private lemma putnam2019B1_target_subset_allSquares
    {n : ℕ} {Pn : Set Putnam2019B1Pt}
    (pZtoR : Putnam2019B1Pt → EuclideanSpace ℝ (Fin 2))
    (sPnsquare : Finset Putnam2019B1Pt → Prop)
    (hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨
      (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (sPnsquare_def : ∀ sPn : Finset Putnam2019B1Pt, sPnsquare sPn ↔
      (sPn.card = 4 ∧ ∃ p4 : Fin 4 → Putnam2019B1Pt, Set.range p4 = sPn ∧
        (∃ s > 0, ∀ i : Fin 4,
          dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = s) ∧
        (dist (pZtoR (p4 0)) (pZtoR (p4 2)) =
          dist (pZtoR (p4 1)) (pZtoR (p4 3)))))
    {s : Finset Putnam2019B1Pt}
    (hs : (s : Set Putnam2019B1Pt) ⊆ Pn ∧ sPnsquare s) :
    s ∈ putnam2019B1_allSquares n := by
  rcases hs with ⟨hsubset, hsquare⟩
  rw [sPnsquare_def] at hsquare
  rcases hsquare with ⟨hcard, p4, hrange, hsides, hdiag⟩
  rw [putnam2019B1_allSquares]
  by_cases hzero : ∃ i : Fin 4, p4 i = 0
  · exact Finset.mem_union.mpr (Or.inr
      (putnam2019B1_zero_any_mem_transSquares pZtoR hPn hpZtoR hsubset hcard hrange
        hsides hdiag hzero))
  · have hnonzero : ∀ i : Fin 4, p4 i ≠ 0 := by
      intro i hi
      exact hzero ⟨i, hi⟩
    exact Finset.mem_union.mpr (Or.inl
      (putnam2019B1_nozero_mem_shellSquares pZtoR hPn hpZtoR hsubset hcard hrange
        hsides hdiag hnonzero))

-- (fun n : ℕ => 5 * n + 1)
/--
Denote by $\mathbb{Z}^2$ the set of all points $(x,y)$ in the plane with integer coordinates. For each integer $n \geq 0$, let $P_n$ be the subset of $\mathbb{Z}^2$ consisting of the point $(0,0)$ together with all points $(x,y)$ such that $x^2+y^2=2^k$ for some integer $k \leq n$. Determine, as a function of $n$, the number of four-point subsets of $P_n$ whose elements are the vertices of a square.
-/
theorem putnam_2019_b1
(n : ℕ)
(Pn : Set (Fin 2 → ℤ))
(pZtoR : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2))
(sPnsquare : Finset (Fin 2 → ℤ) → Prop)
(hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨ (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
(hpZtoR : ∀ p i, (pZtoR p) i = p i)
(sPnsquare_def : ∀ sPn : Finset (Fin 2 → ℤ), sPnsquare sPn ↔ (sPn.card = 4 ∧ ∃ p4 : Fin 4 → (Fin 2 → ℤ), Set.range p4 = sPn ∧ (∃ s > 0, ∀ i : Fin 4, dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = s) ∧ (dist (pZtoR (p4 0)) (pZtoR (p4 2)) = dist (pZtoR (p4 1)) (pZtoR (p4 3)))))
: {sPn : Finset (Fin 2 → ℤ) | (sPn : Set (Fin 2 → ℤ)) ⊆ Pn ∧ sPnsquare sPn}.encard = ((fun n : ℕ => 5 * n + 1) : ℕ → ℕ ) n := by
  have hset :
      {sPn : Finset Putnam2019B1Pt | (sPn : Set Putnam2019B1Pt) ⊆ Pn ∧
          sPnsquare sPn} =
        (putnam2019B1_allSquares n : Set (Finset Putnam2019B1Pt)) := by
    ext s
    constructor
    · intro hs
      exact putnam2019B1_target_subset_allSquares pZtoR sPnsquare hPn hpZtoR
        sPnsquare_def hs
    · intro hs
      exact putnam2019B1_allSquares_subset_target pZtoR sPnsquare hPn hpZtoR
        sPnsquare_def hs
  rw [hset, Set.encard_coe_eq_coe_finsetCard, putnam2019B1_allSquares_card]
