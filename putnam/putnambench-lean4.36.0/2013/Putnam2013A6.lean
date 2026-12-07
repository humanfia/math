import Mathlib

open Function Set

private def putnam2013A6Kernel : ℤ → ℤ → ℤ
  | -2, -2 => -1
  | -2, -1 => -2
  | -2, 0 => 2
  | -2, 1 => -2
  | -2, 2 => -1
  | -1, -2 => -2
  | -1, -1 => 4
  | -1, 0 => -4
  | -1, 1 => 4
  | -1, 2 => -2
  | 0, -2 => 2
  | 0, -1 => -4
  | 0, 0 => 12
  | 0, 1 => -4
  | 0, 2 => 2
  | 1, -2 => -2
  | 1, -1 => 4
  | 1, 0 => -4
  | 1, 1 => 4
  | 1, 2 => -2
  | 2, -2 => -1
  | 2, -1 => -2
  | 2, 0 => 2
  | 2, 1 => -2
  | 2, 2 => -1
  | _, _ => 0

private lemma putnam2013A6Kernel_eq_zero_left {a b : ℤ} (ha : |a| > 2) :
    putnam2013A6Kernel a b = 0 := by
  have ha_m2 : a ≠ -2 := by intro h; subst a; norm_num at ha
  have ha_m1 : a ≠ -1 := by intro h; subst a; norm_num at ha
  have ha_0 : a ≠ 0 := by intro h; subst a; norm_num at ha
  have ha_1 : a ≠ 1 := by intro h; subst a; norm_num at ha
  have ha_2 : a ≠ 2 := by intro h; subst a; norm_num at ha
  simp [putnam2013A6Kernel, ha_m2, ha_m1, ha_0, ha_1, ha_2]

private lemma putnam2013A6Kernel_eq_zero_right {a b : ℤ} (hb : |b| > 2) :
    putnam2013A6Kernel a b = 0 := by
  have hb_m2 : b ≠ -2 := by intro h; subst b; norm_num at hb
  have hb_m1 : b ≠ -1 := by intro h; subst b; norm_num at hb
  have hb_0 : b ≠ 0 := by intro h; subst b; norm_num at hb
  have hb_1 : b ≠ 1 := by intro h; subst b; norm_num at hb
  have hb_2 : b ≠ 2 := by intro h; subst b; norm_num at hb
  simp [putnam2013A6Kernel, hb_m2, hb_m1, hb_0, hb_1, hb_2]

private lemma putnam2013A6Kernel_neg (a b : ℤ) :
    putnam2013A6Kernel (-a) (-b) = putnam2013A6Kernel a b := by
  by_cases ha : |a| ≤ 2
  · by_cases hb : |b| ≤ 2
    · have ha_low : -2 ≤ a := (abs_le.mp ha).1
      have ha_high : a ≤ 2 := (abs_le.mp ha).2
      have hb_low : -2 ≤ b := (abs_le.mp hb).1
      have hb_high : b ≤ 2 := (abs_le.mp hb).2
      interval_cases a <;> interval_cases b <;> norm_num [putnam2013A6Kernel]
    · have hb_gt : |b| > 2 := by omega
      rw [putnam2013A6Kernel_eq_zero_right hb_gt]
      have hnb_gt : |-b| > 2 := by simpa using hb_gt
      rw [putnam2013A6Kernel_eq_zero_right (a := -a) hnb_gt]
  · have ha_gt : |a| > 2 := by omega
    rw [putnam2013A6Kernel_eq_zero_left ha_gt]
    have hna_gt : |-a| > 2 := by simpa using ha_gt
    rw [putnam2013A6Kernel_eq_zero_left (b := -b) hna_gt]

private lemma putnam2013A6_w_eq_kernel
    (w : ℤ → ℤ → ℤ)
    (hwn1 : w (-2) (-2) = -1 ∧ w 2 (-2) = -1 ∧ w (-2) 2 = -1 ∧ w 2 2 = -1)
    (hwn2 : w (-1) (-2) = -2 ∧ w 1 (-2) = -2 ∧ w (-2) (-1) = -2 ∧ w 2 (-1) = -2 ∧ w (-2) 1 = -2 ∧ w 2 1 = -2 ∧ w (-1) 2 = -2 ∧ w 1 2 = -2)
    (hw2 : w 0 (-2) = 2 ∧ w (-2) 0 = 2 ∧ w 2 0 = 2 ∧ w 0 2 = 2)
    (hw4 : w (-1) (-1) = 4 ∧ w 1 (-1) = 4 ∧ w (-1) 1 = 4 ∧ w 1 1 = 4)
    (hwn4 : w 0 (-1) = -4 ∧ w (-1) 0 = -4 ∧ w 1 0 = -4 ∧ w 0 1 = -4)
    (hw12 : w 0 0 = 12)
    (hw0 : ∀ a b : ℤ, (|a| > 2 ∨ |b| > 2) → w a b = 0) :
    ∀ a b : ℤ, w a b = putnam2013A6Kernel a b := by
  rcases hwn1 with ⟨hw_m2_m2, hw_2_m2, hw_m2_2, hw_2_2⟩
  rcases hwn2 with
    ⟨hw_m1_m2, hw_1_m2, hw_m2_m1, hw_2_m1, hw_m2_1, hw_2_1, hw_m1_2, hw_1_2⟩
  rcases hw2 with ⟨hw_0_m2, hw_m2_0, hw_2_0, hw_0_2⟩
  rcases hw4 with ⟨hw_m1_m1, hw_1_m1, hw_m1_1, hw_1_1⟩
  rcases hwn4 with ⟨hw_0_m1, hw_m1_0, hw_1_0, hw_0_1⟩
  intro a b
  by_cases ha : |a| ≤ 2
  · by_cases hb : |b| ≤ 2
    · have ha_low : -2 ≤ a := (abs_le.mp ha).1
      have ha_high : a ≤ 2 := (abs_le.mp ha).2
      have hb_low : -2 ≤ b := (abs_le.mp hb).1
      have hb_high : b ≤ 2 := (abs_le.mp hb).2
      interval_cases a <;> interval_cases b <;>
        simp [putnam2013A6Kernel, hw_m2_m2, hw_2_m2, hw_m2_2, hw_2_2,
          hw_m1_m2, hw_1_m2, hw_m2_m1, hw_2_m1, hw_m2_1, hw_2_1, hw_m1_2,
          hw_1_2, hw_0_m2, hw_m2_0, hw_2_0, hw_0_2, hw_m1_m1, hw_1_m1,
          hw_m1_1, hw_1_1, hw_0_m1, hw_m1_0, hw_1_0, hw_0_1, hw12]
    · have hb_gt : |b| > 2 := by omega
      rw [hw0 a b (Or.inr hb_gt), putnam2013A6Kernel_eq_zero_right hb_gt]
  · have ha_gt : |a| > 2 := by omega
    rw [hw0 a b (Or.inl ha_gt), putnam2013A6Kernel_eq_zero_left ha_gt]

private def putnam2013A6Symbol (x y : ℝ) : ℝ :=
  (x + y) ^ 2 - x * y * (1 + x) * (1 + y)

private lemma putnam2013A6_mul_le_one_of_mem_Icc {x y : ℝ}
    (hxlo : -1 ≤ x) (hxhi : x ≤ 1) (hylo : -1 ≤ y) (hyhi : y ≤ 1) :
    x * y ≤ 1 := by
  have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hxlo, hxhi⟩
  have hyabs : |y| ≤ 1 := abs_le.mpr ⟨hylo, hyhi⟩
  have hmulabs : |x * y| ≤ 1 := by
    rw [abs_mul]
    calc
      |x| * |y| ≤ 1 * 1 := mul_le_mul hxabs hyabs (abs_nonneg y) (by norm_num)
      _ = 1 := by norm_num
  exact le_trans (le_abs_self (x * y)) hmulabs

private lemma putnam2013A6Symbol_nonneg {x y : ℝ}
    (hxlo : -1 ≤ x) (hxhi : x ≤ 1) (hylo : -1 ≤ y) (hyhi : y ≤ 1) :
    0 ≤ putnam2013A6Symbol x y := by
  by_cases hxy : 0 ≤ x * y
  · have hxy_le : x * y ≤ 1 :=
      putnam2013A6_mul_le_one_of_mem_Icc hxlo hxhi hylo hyhi
    have h1m : 0 ≤ 1 - x * y := by linarith
    have h1 : 0 ≤ x * y * (1 - x * y) := mul_nonneg hxy h1m
    have h2m : 0 ≤ 1 - y := by linarith
    have h2 : 0 ≤ x ^ 2 * (1 - y) := mul_nonneg (sq_nonneg x) h2m
    have h3m : 0 ≤ 1 - x := by linarith
    have h3 : 0 ≤ y ^ 2 * (1 - x) := mul_nonneg (sq_nonneg y) h3m
    have hid :
        putnam2013A6Symbol x y =
          x * y * (1 - x * y) + x ^ 2 * (1 - y) + y ^ 2 * (1 - x) := by
      unfold putnam2013A6Symbol
      ring
    rw [hid]
    linarith
  · have hxy_nonpos : x * y ≤ 0 := by linarith
    have h1x : 0 ≤ 1 + x := by linarith
    have h1y : 0 ≤ 1 + y := by linarith
    have hterm : 0 ≤ -(x * y) * (1 + x) * (1 + y) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr hxy_nonpos) h1x) h1y
    have hsquare : 0 ≤ (x + y) ^ 2 := sq_nonneg (x + y)
    have hid :
        putnam2013A6Symbol x y =
          (x + y) ^ 2 + (-(x * y) * (1 + x) * (1 + y)) := by
      unfold putnam2013A6Symbol
      ring
    rw [hid]
    linarith

private lemma putnam2013A6Symbol_eq_zero {x y : ℝ}
    (hxlo : -1 ≤ x) (hxhi : x ≤ 1) (hylo : -1 ≤ y) (hyhi : y ≤ 1)
    (hzero : putnam2013A6Symbol x y = 0) :
    (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨
      (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) := by
  by_cases hxy : 0 ≤ x * y
  · have hxy_le : x * y ≤ 1 :=
      putnam2013A6_mul_le_one_of_mem_Icc hxlo hxhi hylo hyhi
    have h1_nonneg : 0 ≤ x * y * (1 - x * y) :=
      mul_nonneg hxy (by linarith)
    have h2_nonneg : 0 ≤ x ^ 2 * (1 - y) :=
      mul_nonneg (sq_nonneg x) (by linarith)
    have h3_nonneg : 0 ≤ y ^ 2 * (1 - x) :=
      mul_nonneg (sq_nonneg y) (by linarith)
    have hid :
        putnam2013A6Symbol x y =
          x * y * (1 - x * y) + x ^ 2 * (1 - y) + y ^ 2 * (1 - x) := by
      unfold putnam2013A6Symbol
      ring
    have hsum :
        x * y * (1 - x * y) + x ^ 2 * (1 - y) + y ^ 2 * (1 - x) = 0 := by
      simpa [hid] using hzero
    have h2_zero : x ^ 2 * (1 - y) = 0 := by
      nlinarith [h1_nonneg, h2_nonneg, h3_nonneg, hsum]
    have h3_zero : y ^ 2 * (1 - x) = 0 := by
      nlinarith [h1_nonneg, h2_nonneg, h3_nonneg, hsum]
    rcases mul_eq_zero.mp h2_zero with hx_sq_zero | hy_one
    · have hx0 : x = 0 := by nlinarith [sq_nonneg x, hx_sq_zero]
      have hy0 : y = 0 := by
        rcases mul_eq_zero.mp h3_zero with hy_sq_zero | hx_one
        · nlinarith [sq_nonneg y, hy_sq_zero]
        · nlinarith [hx0, hx_one]
      exact Or.inl ⟨hx0, hy0⟩
    · have hy1 : y = 1 := by linarith
      have hx1 : x = 1 := by
        rcases mul_eq_zero.mp h3_zero with hy_sq_zero | hx_one
        · nlinarith [hy1, hy_sq_zero]
        · linarith
      exact Or.inr (Or.inl ⟨hx1, hy1⟩)
  · have hxy_neg : x * y < 0 := by linarith
    have h1x : 0 ≤ 1 + x := by linarith
    have h1y : 0 ≤ 1 + y := by linarith
    have hterm_nonneg : 0 ≤ -(x * y) * (1 + x) * (1 + y) :=
      mul_nonneg (mul_nonneg (by linarith) h1x) h1y
    have hsquare_nonneg : 0 ≤ (x + y) ^ 2 := sq_nonneg (x + y)
    have hid :
        putnam2013A6Symbol x y =
          (x + y) ^ 2 + (-(x * y) * (1 + x) * (1 + y)) := by
      unfold putnam2013A6Symbol
      ring
    have hsum :
        (x + y) ^ 2 + (-(x * y) * (1 + x) * (1 + y)) = 0 := by
      simpa [hid] using hzero
    have hxy_sum : x + y = 0 := by
      have hsquare_zero : (x + y) ^ 2 = 0 := by
        nlinarith [hsquare_nonneg, hterm_nonneg, hsum]
      nlinarith [sq_nonneg (x + y), hsquare_zero]
    have hterm_zero : -(x * y) * (1 + x) * (1 + y) = 0 := by
      nlinarith [hsquare_nonneg, hterm_nonneg, hsum]
    have hneg_ne : -(x * y) ≠ 0 := by nlinarith
    rcases mul_eq_zero.mp hterm_zero with hleft | hy_factor
    · rcases mul_eq_zero.mp hleft with hneg_zero | hx_factor
      · exact False.elim (hneg_ne hneg_zero)
      · have hx : x = -1 := by linarith
        have hy : y = 1 := by linarith
        exact Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))
    · have hy : y = -1 := by linarith
      have hx : x = 1 := by linarith
      exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))

private lemma putnam2013A6Symbol_pos_of_not_zero_set {x y : ℝ}
    (hxlo : -1 ≤ x) (hxhi : x ≤ 1) (hylo : -1 ≤ y) (hyhi : y ≤ 1)
    (hnot : ¬ ((x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨
      (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1))) :
    0 < putnam2013A6Symbol x y := by
  have hnonneg := putnam2013A6Symbol_nonneg hxlo hxhi hylo hyhi
  have hne : putnam2013A6Symbol x y ≠ 0 := by
    intro hzero
    exact hnot (putnam2013A6Symbol_eq_zero hxlo hxhi hylo hyhi hzero)
  exact lt_of_le_of_ne hnonneg hne.symm

private def putnam2013A6Shift (i : Fin 5) : ℤ :=
  (i : ℕ) - 2

private def putnam2013A6ShiftTorus (N : ℕ) (i j : Fin 5) : ZMod N × ZMod N :=
  ((putnam2013A6Shift i : ZMod N), (putnam2013A6Shift j : ZMod N))

private noncomputable def putnam2013A6TorusChar {N : ℕ} [NeZero N]
    (u : ZMod N × ZMod N) : AddChar (ZMod N × ZMod N) ℂ where
  toFun x := ZMod.stdAddChar (u.1 * x.1 + u.2 * x.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    change ZMod.stdAddChar (u.1 * (x.1 + y.1) + u.2 * (x.2 + y.2)) =
      ZMod.stdAddChar (u.1 * x.1 + u.2 * x.2) *
        ZMod.stdAddChar (u.1 * y.1 + u.2 * y.2)
    rw [show u.1 * (x.1 + y.1) + u.2 * (x.2 + y.2) =
        (u.1 * x.1 + u.2 * x.2) + (u.1 * y.1 + u.2 * y.2) by ring]
    exact AddChar.map_add_eq_mul _ _ _

private lemma putnam2013A6StdAddChar_conj {N : ℕ} [NeZero N]
    (a : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar a) = (ZMod.stdAddChar a)⁻¹ := by
  rw [ZMod.stdAddChar_apply]
  rw [← Circle.coe_inv]
  rw [Circle.coe_inv_eq_conj]

private lemma putnam2013A6TorusChar_conj_neg {N : ℕ} [NeZero N]
    (u x : ZMod N × ZMod N) :
    (starRingEnd ℂ) (putnam2013A6TorusChar u (-x)) = putnam2013A6TorusChar u x := by
  rw [AddChar.map_neg_eq_inv]
  unfold putnam2013A6TorusChar
  simp only [AddChar.coe_mk]
  rw [Complex.conj_inv]
  rw [putnam2013A6StdAddChar_conj]
  simp

private lemma putnam2013A6TorusChar_shift_eq_zpow {N : ℕ} [NeZero N]
    (u : ZMod N × ZMod N) (i j : Fin 5) :
    putnam2013A6TorusChar u (putnam2013A6ShiftTorus N i j) =
      ZMod.stdAddChar u.1 ^ putnam2013A6Shift i *
        ZMod.stdAddChar u.2 ^ putnam2013A6Shift j := by
  have hpos2 (a : ZMod N) :
      ZMod.stdAddChar (a * (2 : ZMod N)) = ZMod.stdAddChar a ^ (2 : ℤ) := by
    rw [← AddChar.map_zsmul_eq_zpow (ZMod.stdAddChar (N := N)) (n := (2 : ℤ)) (a := a)]
    congr
    simp [two_mul, mul_two]
  have hneg1 (a : ZMod N) :
      ZMod.stdAddChar (-a) = ZMod.stdAddChar a ^ (-1 : ℤ) := by
    rw [AddChar.map_neg_eq_inv]
    group
  have hneg2 (a : ZMod N) :
      ZMod.stdAddChar (-(a * (2 : ZMod N))) = ZMod.stdAddChar a ^ (-2 : ℤ) := by
    have h :
        ZMod.stdAddChar (-(a * (2 : ZMod N))) =
          ZMod.stdAddChar ((-2 : ℤ) • a) := by
      congr
      simp [two_mul, mul_two, neg_add_rev]
    rw [h, AddChar.map_zsmul_eq_zpow]
  fin_cases i <;> fin_cases j <;>
    simp [putnam2013A6TorusChar, putnam2013A6ShiftTorus, putnam2013A6Shift,
      AddChar.map_add_eq_mul, hpos2, hneg1, mul_comm]

private lemma putnam2013A6TorusChar_sum_eq_zero {N : ℕ} [NeZero N]
    (a : ZMod N × ZMod N) (ha : a ≠ 0) :
    (∑ u : ZMod N × ZMod N, putnam2013A6TorusChar u a) = (0 : ℂ) := by
  rcases a with ⟨a1, a2⟩
  change
    (∑ u : ZMod N × ZMod N, ZMod.stdAddChar (u.1 * a1 + u.2 * a2)) = (0 : ℂ)
  by_cases h1 : a1 = 0
  · have h2 : a2 ≠ 0 := by
      intro h2
      apply ha
      simp [h1, h2]
    rw [Fintype.sum_prod_type]
    simp [h1]
    have hsum : (∑ x : ZMod N, ZMod.stdAddChar (x * a2)) = (0 : ℂ) := by
      have hprim := ZMod.isPrimitive_stdAddChar N
      simpa [h2] using
        AddChar.sum_mulShift (R := ZMod N) (R' := ℂ)
          (ψ := ZMod.stdAddChar (N := N)) a2 hprim
    simp [hsum]
  · rw [Fintype.sum_prod_type]
    have hsum : (∑ x : ZMod N, ZMod.stdAddChar (x * a1)) = (0 : ℂ) := by
      have hprim := ZMod.isPrimitive_stdAddChar N
      simpa [h1] using
        AddChar.sum_mulShift (R := ZMod N) (R' := ℂ)
          (ψ := ZMod.stdAddChar (N := N)) a1 hprim
    calc
      ∑ x : ZMod N, ∑ y : ZMod N, ZMod.stdAddChar (x * a1 + y * a2)
          = ∑ x : ZMod N,
              ZMod.stdAddChar (x * a1) * (∑ y : ZMod N, ZMod.stdAddChar (y * a2)) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro y hy
              rw [AddChar.map_add_eq_mul]
      _ = (∑ x : ZMod N, ZMod.stdAddChar (x * a1)) *
            (∑ y : ZMod N, ZMod.stdAddChar (y * a2)) := by
              rw [Finset.sum_mul]
      _ = 0 := by simp [hsum]

private lemma putnam2013A6TorusChar_sum {N : ℕ} [NeZero N]
    (a : ZMod N × ZMod N) :
    (∑ u : ZMod N × ZMod N, putnam2013A6TorusChar u a) =
      if a = 0 then ((N * N : ℕ) : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [Fintype.card_prod, ZMod.card]
  · simp [ha, putnam2013A6TorusChar_sum_eq_zero a ha]

private lemma putnam2013A6TorusChar_shift_sum {N : ℕ} [NeZero N]
    (d x y : ZMod N × ZMod N) :
    (∑ u : ZMod N × ZMod N, putnam2013A6TorusChar u (d - x + y)) =
      if d = x - y then ((N * N : ℕ) : ℂ) else 0 := by
  rw [putnam2013A6TorusChar_sum]
  congr 1
  apply propext
  constructor
  · intro h
    have h' := congrArg (fun t => t + x - y) h
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h'
  · intro h
    subst d
    simp [sub_eq_add_neg, add_comm, add_left_comm]

private noncomputable def putnam2013A6TorusSymbol {N : ℕ} [NeZero N]
    (u : ZMod N × ZMod N) : ℂ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (putnam2013A6Kernel (putnam2013A6Shift i) (putnam2013A6Shift j) : ℂ) *
      putnam2013A6TorusChar u (putnam2013A6ShiftTorus N i j)

private def putnam2013A6TorusKernel {N : ℕ}
    (d : ZMod N × ZMod N) : ℤ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    if putnam2013A6ShiftTorus N i j = d then
      putnam2013A6Kernel (putnam2013A6Shift i) (putnam2013A6Shift j)
    else
      0

private lemma putnam2013A6Shift_abs_le (i : Fin 5) :
    |putnam2013A6Shift i| ≤ 2 := by
  fin_cases i <;> norm_num [putnam2013A6Shift]

private lemma putnam2013A6Shift_injective :
    Function.Injective putnam2013A6Shift := by
  intro i j h
  apply Fin.ext
  have h' : ((i : ℕ) : ℤ) - 2 = ((j : ℕ) : ℤ) - 2 := by
    simpa [putnam2013A6Shift] using h
  omega

private lemma putnam2013A6Shift_exists_of_abs_le {a : ℤ} (ha : |a| ≤ 2) :
    ∃ i : Fin 5, putnam2013A6Shift i = a := by
  have hlow : -2 ≤ a := (abs_le.mp ha).1
  have hhigh : a ≤ 2 := (abs_le.mp ha).2
  interval_cases a
  · exact ⟨⟨0, by norm_num⟩, by norm_num [putnam2013A6Shift]⟩
  · exact ⟨⟨1, by norm_num⟩, by norm_num [putnam2013A6Shift]⟩
  · exact ⟨⟨2, by norm_num⟩, by norm_num [putnam2013A6Shift]⟩
  · exact ⟨⟨3, by norm_num⟩, by norm_num [putnam2013A6Shift]⟩
  · exact ⟨⟨4, by norm_num⟩, by norm_num [putnam2013A6Shift]⟩

private lemma putnam2013A6TorusKernel_eq_kernel_of_no_wrap {N : ℕ} {a b : ℤ}
    (hnoa : ∀ i : Fin 5,
      ((putnam2013A6Shift i : ZMod N) = (a : ZMod N)) → putnam2013A6Shift i = a)
    (hnob : ∀ j : Fin 5,
      ((putnam2013A6Shift j : ZMod N) = (b : ZMod N)) → putnam2013A6Shift j = b) :
    putnam2013A6TorusKernel (((a : ZMod N), (b : ZMod N))) =
      putnam2013A6Kernel a b := by
  by_cases ha : |a| ≤ 2
  · by_cases hb : |b| ≤ 2
    · rcases putnam2013A6Shift_exists_of_abs_le ha with ⟨ia, hia⟩
      rcases putnam2013A6Shift_exists_of_abs_le hb with ⟨jb, hjb⟩
      unfold putnam2013A6TorusKernel
      rw [Finset.sum_eq_single ia]
      · rw [Finset.sum_eq_single jb]
        · simp [putnam2013A6ShiftTorus, hia, hjb]
        · intro j hj hj_ne
          have hneq :
              putnam2013A6ShiftTorus N ia j ≠ (((a : ZMod N), (b : ZMod N))) := by
            intro h
            have hj_eq : putnam2013A6Shift j = b := hnob j (congrArg Prod.snd h)
            apply hj_ne
            apply putnam2013A6Shift_injective
            rw [hj_eq, hjb]
          simp [hneq]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ jb))
      · intro i hi hi_ne
        have hsum_zero :
            (∑ j : Fin 5,
              if putnam2013A6ShiftTorus N i j = (((a : ZMod N), (b : ZMod N))) then
                putnam2013A6Kernel (putnam2013A6Shift i) (putnam2013A6Shift j)
              else
                0) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro j hj
          have hneq :
              putnam2013A6ShiftTorus N i j ≠ (((a : ZMod N), (b : ZMod N))) := by
            intro h
            have hi_eq : putnam2013A6Shift i = a := hnoa i (congrArg Prod.fst h)
            apply hi_ne
            apply putnam2013A6Shift_injective
            rw [hi_eq, hia]
          simp [hneq]
        simpa using hsum_zero
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ ia))
    · have hb_gt : |b| > 2 := by omega
      rw [putnam2013A6Kernel_eq_zero_right hb_gt]
      unfold putnam2013A6TorusKernel
      refine Finset.sum_eq_zero ?_
      intro i hi
      refine Finset.sum_eq_zero ?_
      intro j hj
      have hneq :
          putnam2013A6ShiftTorus N i j ≠ (((a : ZMod N), (b : ZMod N))) := by
        intro h
        have hj_eq : putnam2013A6Shift j = b := hnob j (congrArg Prod.snd h)
        have hj_abs := putnam2013A6Shift_abs_le j
        have hb_abs : |b| ≤ 2 := by simpa [← hj_eq] using hj_abs
        omega
      simp [hneq]
  · have ha_gt : |a| > 2 := by omega
    rw [putnam2013A6Kernel_eq_zero_left ha_gt]
    unfold putnam2013A6TorusKernel
    refine Finset.sum_eq_zero ?_
    intro i hi
    refine Finset.sum_eq_zero ?_
    intro j hj
    have hneq :
        putnam2013A6ShiftTorus N i j ≠ (((a : ZMod N), (b : ZMod N))) := by
      intro h
      have hi_eq : putnam2013A6Shift i = a := hnoa i (congrArg Prod.fst h)
      have hi_abs := putnam2013A6Shift_abs_le i
      have ha_abs : |a| ≤ 2 := by simpa [← hi_eq] using hi_abs
      omega
    simp [hneq]

private lemma putnam2013A6TorusSymbol_inversion {N : ℕ} [NeZero N]
    (d : ZMod N × ZMod N) :
    (∑ u : ZMod N × ZMod N,
        putnam2013A6TorusSymbol u * putnam2013A6TorusChar u (-d)) =
      ((N * N : ℕ) : ℂ) * (putnam2013A6TorusKernel d : ℂ) := by
  have hsum (i j : Fin 5) :
      (∑ u : ZMod N × ZMod N,
          putnam2013A6TorusChar u (putnam2013A6ShiftTorus N i j) *
            putnam2013A6TorusChar u (-d)) =
        if putnam2013A6ShiftTorus N i j = d then ((N * N : ℕ) : ℂ) else 0 := by
    calc
      (∑ u : ZMod N × ZMod N,
          putnam2013A6TorusChar u (putnam2013A6ShiftTorus N i j) *
            putnam2013A6TorusChar u (-d))
          =
            ∑ u : ZMod N × ZMod N,
              putnam2013A6TorusChar u (putnam2013A6ShiftTorus N i j - d) := by
              refine Finset.sum_congr rfl ?_
              intro u hu
              rw [← AddChar.map_add_eq_mul]
              simp [sub_eq_add_neg]
      _ = if putnam2013A6ShiftTorus N i j - d = 0 then ((N * N : ℕ) : ℂ) else 0 := by
            rw [putnam2013A6TorusChar_sum]
      _ = if putnam2013A6ShiftTorus N i j = d then ((N * N : ℕ) : ℂ) else 0 := by
            congr 1
            apply propext
            constructor <;> intro h
            · exact sub_eq_zero.mp h
            · exact sub_eq_zero.mpr h
  calc
    (∑ u : ZMod N × ZMod N,
        putnam2013A6TorusSymbol u * putnam2013A6TorusChar u (-d))
        =
          ∑ i : Fin 5, ∑ j : Fin 5,
            (putnam2013A6Kernel (putnam2013A6Shift i) (putnam2013A6Shift j) : ℂ) *
              (∑ u : ZMod N × ZMod N,
                putnam2013A6TorusChar u (putnam2013A6ShiftTorus N i j) *
                  putnam2013A6TorusChar u (-d)) := by
          unfold putnam2013A6TorusSymbol
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]
    _ =
          ∑ i : Fin 5, ∑ j : Fin 5,
            (putnam2013A6Kernel (putnam2013A6Shift i) (putnam2013A6Shift j) : ℂ) *
              (if putnam2013A6ShiftTorus N i j = d then ((N * N : ℕ) : ℂ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [hsum i j]
    _ = ((N * N : ℕ) : ℂ) * (putnam2013A6TorusKernel d : ℂ) := by
          unfold putnam2013A6TorusKernel
          simp only [Int.cast_sum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          by_cases h : putnam2013A6ShiftTorus N i j = d
          · simp [h, mul_comm]
          · simp [h]

private lemma putnam2013A6TorusEnergy_symbol {N : ℕ} [NeZero N]
    (f : ZMod N × ZMod N → ℂ) :
    (∑ u : ZMod N × ZMod N,
        putnam2013A6TorusSymbol u *
          (∑ x : ZMod N × ZMod N, f x * putnam2013A6TorusChar u (-x)) *
          (∑ y : ZMod N × ZMod N, f y * putnam2013A6TorusChar u y)) =
      ((N * N : ℕ) : ℂ) *
        (∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
          f x * f y * (putnam2013A6TorusKernel (y - x) : ℂ)) := by
  calc
    (∑ u : ZMod N × ZMod N,
        putnam2013A6TorusSymbol u *
          (∑ x : ZMod N × ZMod N, f x * putnam2013A6TorusChar u (-x)) *
          (∑ y : ZMod N × ZMod N, f y * putnam2013A6TorusChar u y))
        =
          ∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
            f y * f x *
              (∑ u : ZMod N × ZMod N,
                putnam2013A6TorusSymbol u * putnam2013A6TorusChar u (-(y - x))) := by
          conv =>
            lhs
            simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro y hy
          calc
            (∑ u : ZMod N × ZMod N,
                putnam2013A6TorusSymbol u * (f y * putnam2013A6TorusChar u (-y)) *
                  (f x * putnam2013A6TorusChar u x))
                =
                  ∑ u : ZMod N × ZMod N,
                    f y * f x *
                      (putnam2013A6TorusSymbol u *
                        putnam2013A6TorusChar u (-(y - x))) := by
                  refine Finset.sum_congr rfl ?_
                  intro u hu
                  have hchar :
                      putnam2013A6TorusChar u (-y) * putnam2013A6TorusChar u x =
                        putnam2013A6TorusChar u (-(y - x)) := by
                    rw [← AddChar.map_add_eq_mul]
                    simp [sub_eq_add_neg, add_comm]
                  rw [← hchar]
                  ring
            _ =
                f y * f x *
                  (∑ u : ZMod N × ZMod N,
                    putnam2013A6TorusSymbol u *
                      putnam2013A6TorusChar u (-(y - x))) := by
                  rw [← Finset.mul_sum]
    _ =
          ∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
            f y * f x *
              (((N * N : ℕ) : ℂ) * (putnam2013A6TorusKernel (y - x) : ℂ)) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          refine Finset.sum_congr rfl ?_
          intro y hy
          rw [putnam2013A6TorusSymbol_inversion (d := y - x)]
    _ =
      ((N * N : ℕ) : ℂ) *
        (∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
          f x * f y * (putnam2013A6TorusKernel (y - x) : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro y hy
          ring

private lemma putnam2013A6TorusFourier_inversion {N : ℕ} [NeZero N]
    (f : ZMod N × ZMod N → ℂ) (x : ZMod N × ZMod N) :
    (∑ u : ZMod N × ZMod N,
        (∑ y : ZMod N × ZMod N, f y * putnam2013A6TorusChar u (-y)) *
          putnam2013A6TorusChar u x) =
      ((N * N : ℕ) : ℂ) * f x := by
  calc
    (∑ u : ZMod N × ZMod N,
        (∑ y : ZMod N × ZMod N, f y * putnam2013A6TorusChar u (-y)) *
          putnam2013A6TorusChar u x)
        =
          ∑ u : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
            (f y * putnam2013A6TorusChar u (-y)) *
              putnam2013A6TorusChar u x := by
          simp_rw [Finset.sum_mul]
    _ =
          ∑ y : ZMod N × ZMod N,
            f y * (∑ u : ZMod N × ZMod N, putnam2013A6TorusChar u (x - y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro y hy
          calc
            (∑ u : ZMod N × ZMod N,
                (f y * putnam2013A6TorusChar u (-y)) * putnam2013A6TorusChar u x)
                =
              ∑ u : ZMod N × ZMod N,
                f y * (putnam2013A6TorusChar u (-y) * putnam2013A6TorusChar u x) := by
              refine Finset.sum_congr rfl ?_
              intro u hu
              ring
            _ =
              ∑ u : ZMod N × ZMod N,
                f y * putnam2013A6TorusChar u (x - y) := by
              refine Finset.sum_congr rfl ?_
              intro u hu
              rw [← AddChar.map_add_eq_mul]
              simp [sub_eq_add_neg, add_comm]
            _ = f y * (∑ u : ZMod N × ZMod N, putnam2013A6TorusChar u (x - y)) := by
              rw [Finset.mul_sum]
    _ =
          ∑ y : ZMod N × ZMod N,
            f y * (if x - y = 0 then ((N * N : ℕ) : ℂ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro y hy
          rw [putnam2013A6TorusChar_sum]
    _ = ((N * N : ℕ) : ℂ) * f x := by
          rw [Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro y hy hyx
            have hxy : x - y ≠ 0 := by
              intro h
              exact hyx (sub_eq_zero.mp h).symm
            simp [hxy]
          · intro hx
            simp at hx

private noncomputable def putnam2013A6TorusIndicator {N : ℕ}
    (U : Finset (ZMod N × ZMod N)) : ZMod N × ZMod N → ℂ :=
  fun x => if x ∈ U then 1 else 0

private lemma putnam2013A6TorusIndicator_has_nonzero_coeff {N : ℕ} [NeZero N]
    (U : Finset (ZMod N × ZMod N)) (hU : U.Nonempty)
    (hproper : U.card < Fintype.card (ZMod N × ZMod N)) :
    ∃ u : ZMod N × ZMod N, u ≠ 0 ∧
      (∑ x : ZMod N × ZMod N,
          putnam2013A6TorusIndicator U x * putnam2013A6TorusChar u (-x)) ≠ 0 := by
  by_contra hnone
  push_neg at hnone
  rcases hU with ⟨p, hpU⟩
  have hcard : U.card < (Finset.univ : Finset (ZMod N × ZMod N)).card := by
    simpa using hproper
  rcases Finset.exists_mem_notMem_of_card_lt_card hcard with ⟨q, hq_univ, hqU⟩
  have hcollapse (x : ZMod N × ZMod N) :
      (∑ u : ZMod N × ZMod N,
          (∑ y : ZMod N × ZMod N,
            putnam2013A6TorusIndicator U y * putnam2013A6TorusChar u (-y)) *
            putnam2013A6TorusChar u x) =
        (∑ y : ZMod N × ZMod N,
          putnam2013A6TorusIndicator U y * putnam2013A6TorusChar (0 : ZMod N × ZMod N) (-y)) := by
    rw [Finset.sum_eq_single (0 : ZMod N × ZMod N)]
    · simp [putnam2013A6TorusChar]
    · intro u hu hune
      have hcoeff := hnone u hune
      simp [hcoeff]
    · intro h0
      simp at h0
  have hinvp := putnam2013A6TorusFourier_inversion (putnam2013A6TorusIndicator U) p
  have hinvq := putnam2013A6TorusFourier_inversion (putnam2013A6TorusIndicator U) q
  rw [hcollapse p] at hinvp
  rw [hcollapse q] at hinvq
  have hpval : putnam2013A6TorusIndicator U p = 1 := by
    simp [putnam2013A6TorusIndicator, hpU]
  have hqval : putnam2013A6TorusIndicator U q = 0 := by
    simp [putnam2013A6TorusIndicator, hqU]
  rw [hpval] at hinvp
  rw [hqval] at hinvq
  have hNN_ne : (((N * N : ℕ) : ℂ) ≠ 0) := by
    norm_num [NeZero.ne N]
  have hNN_zero : (((N * N : ℕ) : ℂ) = 0) := by
    rw [← mul_one (((N * N : ℕ) : ℂ)), ← hinvp, hinvq]
    simp
  exact hNN_ne hNN_zero

private lemma putnam2013A6TorusIndicator_coeff_plus_eq_star {N : ℕ} [NeZero N]
    (U : Finset (ZMod N × ZMod N)) (u : ZMod N × ZMod N) :
    (∑ y : ZMod N × ZMod N,
        putnam2013A6TorusIndicator U y * putnam2013A6TorusChar u y) =
      (starRingEnd ℂ)
        (∑ x : ZMod N × ZMod N,
          putnam2013A6TorusIndicator U x * putnam2013A6TorusChar u (-x)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro x hx
  by_cases hxU : x ∈ U <;>
    simp [putnam2013A6TorusIndicator, hxU, putnam2013A6TorusChar_conj_neg]

private def putnam2013A6ComplexSymbol (x y : ℂ) : ℂ :=
  (x + y) ^ 2 - x * y * (1 + x) * (1 + y)

private lemma putnam2013A6ComplexSymbol_ofReal (x y : ℝ) :
    putnam2013A6ComplexSymbol (x : ℂ) (y : ℂ) =
      (putnam2013A6Symbol x y : ℂ) := by
  unfold putnam2013A6ComplexSymbol putnam2013A6Symbol
  norm_num

private lemma putnam2013A6Kernel_symbol_eq_complex (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      (putnam2013A6Kernel (putnam2013A6Shift i) (putnam2013A6Shift j) : ℂ) *
        z ^ (putnam2013A6Shift i) * w ^ (putnam2013A6Shift j))
      =
        (16 : ℂ) *
          putnam2013A6ComplexSymbol ((z + z⁻¹) / (2 : ℂ)) ((w + w⁻¹) / (2 : ℂ)) := by
  rw [Fin.sum_univ_five]
  simp only [Fin.sum_univ_five]
  norm_num [putnam2013A6Shift, putnam2013A6Kernel, putnam2013A6ComplexSymbol]
  field_simp [hz, hw]
  ring

private lemma putnam2013A6TorusSymbol_eq_complex {N : ℕ} [NeZero N]
    (u : ZMod N × ZMod N) :
    putnam2013A6TorusSymbol u =
      (16 : ℂ) *
        putnam2013A6ComplexSymbol
          ((ZMod.stdAddChar u.1 + (ZMod.stdAddChar u.1)⁻¹) / (2 : ℂ))
          ((ZMod.stdAddChar u.2 + (ZMod.stdAddChar u.2)⁻¹) / (2 : ℂ)) := by
  let z : ℂ := ZMod.stdAddChar u.1
  let q : ℂ := ZMod.stdAddChar u.2
  have hz : z ≠ 0 := by
    dsimp [z]
    exact (AddChar.val_isUnit (ZMod.stdAddChar (N := N)) u.1).ne_zero
  have hq : q ≠ 0 := by
    dsimp [q]
    exact (AddChar.val_isUnit (ZMod.stdAddChar (N := N)) u.2).ne_zero
  rw [← putnam2013A6Kernel_symbol_eq_complex z q hz hq]
  unfold putnam2013A6TorusSymbol
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [putnam2013A6TorusChar_shift_eq_zpow]
  simp [z, q, mul_assoc]

private lemma putnam2013A6StdAddChar_mid_eq_ofReal {N : ℕ} [NeZero N]
    (a : ZMod N) :
    ((ZMod.stdAddChar a + (ZMod.stdAddChar a)⁻¹) / (2 : ℂ)) =
      (((ZMod.stdAddChar a).re : ℝ) : ℂ) := by
  rw [ZMod.stdAddChar_apply]
  rw [← Circle.coe_inv]
  rw [Circle.coe_inv_eq_conj]
  apply Complex.ext
  · simp [div_eq_mul_inv]
    ring
  · simp [div_eq_mul_inv]

private lemma putnam2013A6StdAddChar_re_bounds {N : ℕ} [NeZero N]
    (a : ZMod N) :
    -1 ≤ (ZMod.stdAddChar a).re ∧ (ZMod.stdAddChar a).re ≤ 1 := by
  have hnorm : ‖ZMod.stdAddChar a‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have h := Complex.abs_re_le_norm (ZMod.stdAddChar a)
  rw [hnorm] at h
  exact abs_le.mp h

private lemma putnam2013A6StdAddChar_eq_zero_of_re_eq_one {N : ℕ} [NeZero N]
    {a : ZMod N} (h : (ZMod.stdAddChar a).re = 1) :
    a = 0 := by
  have hnormSq : Complex.normSq (ZMod.stdAddChar a) = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.normSq_coe _
  have him : (ZMod.stdAddChar a).im = 0 := by
    rw [Complex.normSq_apply, h] at hnormSq
    nlinarith
  have hz : ZMod.stdAddChar a = 1 := by
    apply Complex.ext <;> simp [h, him]
  rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at hz
  exact ZMod.injective_stdAddChar hz

private lemma putnam2013A6StdAddChar_re_ne_neg_one_of_odd {N : ℕ} [NeZero N]
    (hodd : Odd N) (a : ZMod N) :
    (ZMod.stdAddChar a).re ≠ -1 := by
  intro h
  have hnormSq : Complex.normSq (ZMod.stdAddChar a) = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.normSq_coe _
  have him : (ZMod.stdAddChar a).im = 0 := by
    rw [Complex.normSq_apply, h] at hnormSq
    nlinarith
  have hz : ZMod.stdAddChar a = -1 := by
    apply Complex.ext <;> simp [h, him]
  have hpow : (ZMod.stdAddChar a) ^ N = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  rw [hz] at hpow
  have hneg : ((-1 : ℂ) ^ N = -1) := by
    simpa using hodd.neg_one_pow
  rw [hneg] at hpow
  norm_num at hpow

private lemma putnam2013A6StdAddChar_re_ne_zero_of_odd {N : ℕ} [NeZero N]
    (hodd : Odd N) (a : ZMod N) :
    (ZMod.stdAddChar a).re ≠ 0 := by
  intro h
  let z : ℂ := ZMod.stdAddChar a
  have hzre : z.re = 0 := by
    simpa [z] using h
  have hnormSq : Complex.normSq z = 1 := by
    dsimp [z]
    rw [ZMod.stdAddChar_apply]
    exact Circle.normSq_coe _
  have himsq : z.im * z.im = 1 := by
    rw [Complex.normSq_apply, hzre] at hnormSq
    nlinarith
  have hzsq : z ^ 2 = -1 := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, hzre, himsq]
    · simp [pow_two, Complex.mul_im, hzre]
  have hpow : z ^ N = 1 := by
    dsimp [z]
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have hpow2 : (z ^ 2) ^ N = 1 := by
    calc
      (z ^ 2) ^ N = z ^ (2 * N) := by rw [pow_mul]
      _ = z ^ (N * 2) := by rw [Nat.mul_comm]
      _ = (z ^ N) ^ 2 := by rw [pow_mul]
      _ = 1 := by simp [hpow]
  rw [hzsq] at hpow2
  have hneg : ((-1 : ℂ) ^ N = -1) := by
    simpa using hodd.neg_one_pow
  rw [hneg] at hpow2
  norm_num at hpow2

private lemma putnam2013A6TorusSymbol_re_nonneg {N : ℕ} [NeZero N]
    (u : ZMod N × ZMod N) :
    0 ≤ (putnam2013A6TorusSymbol u).re := by
  rw [putnam2013A6TorusSymbol_eq_complex]
  rw [putnam2013A6StdAddChar_mid_eq_ofReal,
    putnam2013A6StdAddChar_mid_eq_ofReal,
    putnam2013A6ComplexSymbol_ofReal]
  have hx := putnam2013A6StdAddChar_re_bounds u.1
  have hy := putnam2013A6StdAddChar_re_bounds u.2
  have hsym := putnam2013A6Symbol_nonneg hx.1 hx.2 hy.1 hy.2
  norm_num
  positivity

private lemma putnam2013A6TorusSymbol_im_zero {N : ℕ} [NeZero N]
    (u : ZMod N × ZMod N) :
    (putnam2013A6TorusSymbol u).im = 0 := by
  rw [putnam2013A6TorusSymbol_eq_complex]
  rw [putnam2013A6StdAddChar_mid_eq_ofReal,
    putnam2013A6StdAddChar_mid_eq_ofReal,
    putnam2013A6ComplexSymbol_ofReal]
  simp

private lemma putnam2013A6TorusSymbol_re_pos_of_ne_zero {N : ℕ} [NeZero N]
    (hodd : Odd N) {u : ZMod N × ZMod N} (hu : u ≠ 0) :
    0 < (putnam2013A6TorusSymbol u).re := by
  rw [putnam2013A6TorusSymbol_eq_complex]
  rw [putnam2013A6StdAddChar_mid_eq_ofReal,
    putnam2013A6StdAddChar_mid_eq_ofReal,
    putnam2013A6ComplexSymbol_ofReal]
  have hx := putnam2013A6StdAddChar_re_bounds u.1
  have hy := putnam2013A6StdAddChar_re_bounds u.2
  have hnot :
      ¬ (((ZMod.stdAddChar u.1).re = 0 ∧ (ZMod.stdAddChar u.2).re = 0) ∨
        ((ZMod.stdAddChar u.1).re = 1 ∧ (ZMod.stdAddChar u.2).re = 1) ∨
        ((ZMod.stdAddChar u.1).re = 1 ∧ (ZMod.stdAddChar u.2).re = -1) ∨
        ((ZMod.stdAddChar u.1).re = -1 ∧ (ZMod.stdAddChar u.2).re = 1)) := by
    intro hzero
    rcases hzero with h00 | hrest
    · exact putnam2013A6StdAddChar_re_ne_zero_of_odd hodd u.1 h00.1
    rcases hrest with h11 | hrest
    · apply hu
      have hu1 : u.1 = 0 :=
        putnam2013A6StdAddChar_eq_zero_of_re_eq_one (N := N) (by simpa using h11.1)
      have hu2 : u.2 = 0 :=
        putnam2013A6StdAddChar_eq_zero_of_re_eq_one (N := N) (by simpa using h11.2)
      exact Prod.ext hu1 hu2
    rcases hrest with h1m | hm1
    · exact putnam2013A6StdAddChar_re_ne_neg_one_of_odd hodd u.2 h1m.2
    · exact putnam2013A6StdAddChar_re_ne_neg_one_of_odd hodd u.1 hm1.1
  have hsym :=
    putnam2013A6Symbol_pos_of_not_zero_set hx.1 hx.2 hy.1 hy.2 hnot
  norm_num
  positivity

private lemma putnam2013A6TorusIndicator_symbol_term_re {N : ℕ} [NeZero N]
    (U : Finset (ZMod N × ZMod N)) (u : ZMod N × ZMod N) :
    (putnam2013A6TorusSymbol u *
        (∑ x : ZMod N × ZMod N,
          putnam2013A6TorusIndicator U x * putnam2013A6TorusChar u (-x)) *
        (∑ y : ZMod N × ZMod N,
          putnam2013A6TorusIndicator U y * putnam2013A6TorusChar u y)).re =
      (putnam2013A6TorusSymbol u).re *
        Complex.normSq
          (∑ x : ZMod N × ZMod N,
            putnam2013A6TorusIndicator U x * putnam2013A6TorusChar u (-x)) := by
  rw [putnam2013A6TorusIndicator_coeff_plus_eq_star]
  let c : ℂ :=
    ∑ x : ZMod N × ZMod N,
      putnam2013A6TorusIndicator U x * putnam2013A6TorusChar u (-x)
  have him := putnam2013A6TorusSymbol_im_zero u
  change (putnam2013A6TorusSymbol u * c * (starRingEnd ℂ) c).re =
    (putnam2013A6TorusSymbol u).re * Complex.normSq c
  rw [show putnam2013A6TorusSymbol u * c * (starRingEnd ℂ) c =
      putnam2013A6TorusSymbol u * (c * (starRingEnd ℂ) c) by ring]
  rw [Complex.mul_conj]
  simp [Complex.mul_re, him]

private lemma putnam2013A6TorusIndicator_energy_re_pos {N : ℕ} [NeZero N]
    (hodd : Odd N) (U : Finset (ZMod N × ZMod N)) (hU : U.Nonempty)
    (hproper : U.card < Fintype.card (ZMod N × ZMod N)) :
    0 <
      (∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
        putnam2013A6TorusIndicator U x * putnam2013A6TorusIndicator U y *
          (putnam2013A6TorusKernel (y - x) : ℂ)).re := by
  let f : ZMod N × ZMod N → ℂ := putnam2013A6TorusIndicator U
  let coeff : ZMod N × ZMod N → ℂ :=
    fun u => ∑ x : ZMod N × ZMod N, f x * putnam2013A6TorusChar u (-x)
  rcases putnam2013A6TorusIndicator_has_nonzero_coeff U hU hproper with
    ⟨u0, hu0_ne, hcoeff_ne⟩
  have hterm_nonneg :
      ∀ u ∈ (Finset.univ : Finset (ZMod N × ZMod N)),
        0 ≤
          (putnam2013A6TorusSymbol u *
            (∑ x : ZMod N × ZMod N, f x * putnam2013A6TorusChar u (-x)) *
            (∑ y : ZMod N × ZMod N, f y * putnam2013A6TorusChar u y)).re := by
    intro u hu
    rw [show f = putnam2013A6TorusIndicator U by rfl]
    rw [putnam2013A6TorusIndicator_symbol_term_re]
    exact mul_nonneg (putnam2013A6TorusSymbol_re_nonneg u) (Complex.normSq_nonneg _)
  have hterm_pos :
      0 <
        (putnam2013A6TorusSymbol u0 *
          (∑ x : ZMod N × ZMod N, f x * putnam2013A6TorusChar u0 (-x)) *
          (∑ y : ZMod N × ZMod N, f y * putnam2013A6TorusChar u0 y)).re := by
    rw [show f = putnam2013A6TorusIndicator U by rfl]
    rw [putnam2013A6TorusIndicator_symbol_term_re]
    exact mul_pos (putnam2013A6TorusSymbol_re_pos_of_ne_zero hodd hu0_ne)
      ((Complex.normSq_pos).2 hcoeff_ne)
  have hsum_pos :
      0 <
        ∑ u : ZMod N × ZMod N,
          (putnam2013A6TorusSymbol u *
            (∑ x : ZMod N × ZMod N, f x * putnam2013A6TorusChar u (-x)) *
            (∑ y : ZMod N × ZMod N, f y * putnam2013A6TorusChar u y)).re := by
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum hterm_nonneg (Finset.mem_univ u0))
  have hleft_pos :
      0 <
        (∑ u : ZMod N × ZMod N,
          putnam2013A6TorusSymbol u *
            (∑ x : ZMod N × ZMod N, f x * putnam2013A6TorusChar u (-x)) *
            (∑ y : ZMod N × ZMod N, f y * putnam2013A6TorusChar u y)).re := by
    simpa using hsum_pos
  have henergy := putnam2013A6TorusEnergy_symbol f
  have henergy_re := congrArg Complex.re henergy
  have hscaled_pos :
      0 <
        (((N * N : ℕ) : ℂ) *
          (∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
            f x * f y * (putnam2013A6TorusKernel (y - x) : ℂ))).re := by
    rwa [henergy_re] at hleft_pos
  have hscale_re :
      (((N * N : ℕ) : ℂ) *
          (∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
            f x * f y * (putnam2013A6TorusKernel (y - x) : ℂ))).re =
        ((N * N : ℕ) : ℝ) *
          (∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
            f x * f y * (putnam2013A6TorusKernel (y - x) : ℂ)).re := by
    simp [Complex.mul_re]
  rw [hscale_re] at hscaled_pos
  have hNpos : 0 < ((N * N : ℕ) : ℝ) := by
    have hNnat : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast Nat.mul_pos hNnat hNnat
  have hEpos :
      0 <
        (∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
          f x * f y * (putnam2013A6TorusKernel (y - x) : ℂ)).re := by
    nlinarith
  change 0 <
    (∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
      f x * f y * (putnam2013A6TorusKernel (y - x) : ℂ)).re
  exact hEpos

private lemma putnam2013A6Int_eq_of_zmod_eq_of_abs_sub_lt {N : ℕ} {a b : ℤ}
    (heq : (a : ZMod N) = (b : ZMod N)) (habs : |b - a| < (N : ℤ)) :
    a = b := by
  have hdvd : (N : ℤ) ∣ b - a := by
    rwa [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
  have hzero : b - a = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

/--
Define a function $w:\mathbb{Z} \times \mathbb{Z} \to \mathbb{Z}$ as follows. For $|a|,|b| \leq 2$, let $w(a,b)$ be as in the table shown; otherwise, let $w(a,b)=0$.
\begin{center}
\begin{tabular}{|cc|r|r|r|r|r|}
\hline
\multicolumn{2}{|c|}{\multirow{2}{*}{$w(a,b)$}} & \multicolumn{5}{|c|}{$b$} \\
& & -2 & -1 & 0 & 1 & 2 \\
\hline
& -2 & -1 & -2 & 2 & -2 & -1 \\
& -1 & -2 & 4 & -4 & 4 & -2 \\
$a$ & 0 & 2 & -4 & 12 & -4 & 2 \\
& 1 & -2 & 4 & -4 & 4 & -2 \\
& 2 & -1 & -2 & 2 & -2 & -1 \\
\hline
\end{tabular}
\end{center}
For every finite subset $S$ of $\mathbb{Z} \times \mathbb{Z}$, define $A(S)=\sum_{(\mathbf{s},\mathbf{s}') \in S \times S} w(\mathbf{s}-\mathbf{s}')$. Prove that if $S$ is any finite nonempty subset of $\mathbb{Z} \times \mathbb{Z}$, then $A(S)>0$. (For example, if $S=\{(0,1),(0,2),(2,0),(3,1)\}$, then the terms in $A(S)$ are $12,12,12,12,4,4,0,0,0,0,-1,-1,-2,-2,-4,-4$.)
-/
theorem putnam_2013_a6
  (w : ℤ → ℤ → ℤ)
  (A : Finset (ℤ × ℤ) → ℤ)
  (hwn1 : w (-2) (-2) = -1 ∧ w 2 (-2) = -1 ∧ w (-2) 2 = -1 ∧ w 2 2 = -1)
  (hwn2 : w (-1) (-2) = -2 ∧ w 1 (-2) = -2 ∧ w (-2) (-1) = -2 ∧ w 2 (-1) = -2 ∧ w (-2) 1 = -2 ∧ w 2 1 = -2 ∧ w (-1) 2 = -2 ∧ w 1 2 = -2)
  (hw2 : w 0 (-2) = 2 ∧ w (-2) 0 = 2 ∧ w 2 0 = 2 ∧ w 0 2 = 2)
  (hw4 : w (-1) (-1) = 4 ∧ w 1 (-1) = 4 ∧ w (-1) 1 = 4 ∧ w 1 1 = 4)
  (hwn4 : w 0 (-1) = -4 ∧ w (-1) 0 = -4 ∧ w 1 0 = -4 ∧ w 0 1 = -4)
  (hw12 : w 0 0 = 12)
  (hw0 : ∀ a b : ℤ, (|a| > 2 ∨ |b| > 2) → w a b = 0)
  (hA : ∀ S, A S = ∑ s ∈ S, ∑ s' ∈ S, w (s - s').1 (s - s').2) :
  ∀ S : Finset (ℤ × ℤ), Nonempty S → A S > 0 :=
by
  classical
  have hw_eq : ∀ a b : ℤ, w a b = putnam2013A6Kernel a b :=
    putnam2013A6_w_eq_kernel w hwn1 hwn2 hw2 hw4 hwn4 hw12 hw0
  have hA_kernel :
      ∀ T : Finset (ℤ × ℤ),
        A T = ∑ s ∈ T, ∑ s' ∈ T, putnam2013A6Kernel (s - s').1 (s - s').2 := by
    intro T
    rw [hA T]
    simp_rw [hw_eq]
  intro S hS
  let B : ℕ := S.sum (fun p => p.1.natAbs + p.2.natAbs) + S.card + 3
  let N : ℕ := 4 * B + 9
  have hNpos : 0 < N := by
    dsimp [N]
    omega
  have hNodd : Odd N := by
    use 2 * B + 4
    dsimp [N]
    omega
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let embed : ℤ × ℤ → ZMod N × ZMod N := fun p => ((p.1 : ZMod N), (p.2 : ZMod N))
  let U : Finset (ZMod N × ZMod N) := S.image embed
  rcases hS with ⟨p0, hp0⟩
  have hcoord_nat :
      ∀ p ∈ S, p.1.natAbs ≤ B ∧ p.2.natAbs ≤ B := by
    intro p hp
    have hsingle :
        p.1.natAbs + p.2.natAbs ≤
          S.sum (fun q => q.1.natAbs + q.2.natAbs) :=
      Finset.single_le_sum (s := S)
        (f := fun q : ℤ × ℤ => q.1.natAbs + q.2.natAbs)
        (by intro q hq; exact Nat.zero_le _) hp
    constructor <;> dsimp [B] <;> omega
  have hcoord_int :
      ∀ p ∈ S, |p.1| ≤ (B : ℤ) ∧ |p.2| ≤ (B : ℤ) := by
    intro p hp
    have hpB := hcoord_nat p hp
    constructor
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast hpB.1
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast hpB.2
  have hU_nonempty : U.Nonempty := by
    refine ⟨embed p0, ?_⟩
    change embed p0 ∈ S.image embed
    exact Finset.mem_image.mpr ⟨p0, hp0, rfl⟩
  have hembed_injOn : Set.InjOn embed (↑S : Set (ℤ × ℤ)) := by
    intro p hp q hq heq
    have hfst : (p.1 : ZMod N) = (q.1 : ZMod N) := congrArg Prod.fst heq
    have hsnd : (p.2 : ZMod N) = (q.2 : ZMod N) := congrArg Prod.snd heq
    have hfst_abs : |q.1 - p.1| < (N : ℤ) := by
      have hpB := (hcoord_int p hp).1
      have hqB := (hcoord_int q hq).1
      have htri : |q.1 - p.1| ≤ |q.1| + |p.1| := by
        simpa using abs_sub_le q.1 0 p.1
      dsimp [N] at *
      omega
    have hsnd_abs : |q.2 - p.2| < (N : ℤ) := by
      have hpB := (hcoord_int p hp).2
      have hqB := (hcoord_int q hq).2
      have htri : |q.2 - p.2| ≤ |q.2| + |p.2| := by
        simpa using abs_sub_le q.2 0 p.2
      dsimp [N] at *
      omega
    have hpq1 : p.1 = q.1 :=
      putnam2013A6Int_eq_of_zmod_eq_of_abs_sub_lt hfst hfst_abs
    have hpq2 : p.2 = q.2 :=
      putnam2013A6Int_eq_of_zmod_eq_of_abs_sub_lt hsnd hsnd_abs
    exact Prod.ext hpq1 hpq2
  have hU_card : U.card = S.card := by
    dsimp [U]
    exact Finset.card_image_of_injOn hembed_injOn
  have hU_proper : U.card < Fintype.card (ZMod N × ZMod N) := by
    have hcard_lt : S.card < N * N := by
      have hSltB : S.card < B := by
        dsimp [B]
        omega
      have hBltN : B < N := by
        dsimp [N]
        omega
      exact lt_of_lt_of_le (lt_trans hSltB hBltN) (Nat.le_mul_of_pos_right N hNpos)
    rw [hU_card]
    simpa [Fintype.card_prod, ZMod.card] using hcard_lt
  have htorus_pos :=
    putnam2013A6TorusIndicator_energy_re_pos hNodd U hU_nonempty hU_proper
  have htorus_over_U :
      (∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
        putnam2013A6TorusIndicator U x * putnam2013A6TorusIndicator U y *
          (putnam2013A6TorusKernel (y - x) : ℂ)) =
        ∑ x ∈ U, ∑ y ∈ U, (putnam2013A6TorusKernel (y - x) : ℂ) := by
    simp [putnam2013A6TorusIndicator]
  have htorus_over_S :
      (∑ x ∈ U, ∑ y ∈ U, (putnam2013A6TorusKernel (y - x) : ℂ)) =
        ∑ s ∈ S, ∑ s' ∈ S,
          (putnam2013A6TorusKernel (embed s' - embed s) : ℂ) := by
    dsimp [U]
    rw [Finset.sum_image hembed_injOn]
    refine Finset.sum_congr rfl ?_
    intro s hs
    rw [Finset.sum_image hembed_injOn]
  have htorus_kernel :
      ∀ s ∈ S, ∀ s' ∈ S,
        putnam2013A6TorusKernel (embed s' - embed s) =
          putnam2013A6Kernel (s - s').1 (s - s').2 := by
    intro s hs s' hs'
    let a : ℤ := s'.1 - s.1
    let b : ℤ := s'.2 - s.2
    have ha_bound : |a| ≤ 2 * (B : ℤ) := by
      have hsB := (hcoord_int s hs).1
      have hs'B := (hcoord_int s' hs').1
      have htri : |s'.1 - s.1| ≤ |s'.1| + |s.1| := by
        simpa using abs_sub_le s'.1 0 s.1
      dsimp [a]
      omega
    have hb_bound : |b| ≤ 2 * (B : ℤ) := by
      have hsB := (hcoord_int s hs).2
      have hs'B := (hcoord_int s' hs').2
      have htri : |s'.2 - s.2| ≤ |s'.2| + |s.2| := by
        simpa using abs_sub_le s'.2 0 s.2
      dsimp [b]
      omega
    have hnoa :
        ∀ i : Fin 5,
          ((putnam2013A6Shift i : ZMod N) = (a : ZMod N)) →
            putnam2013A6Shift i = a := by
      intro i hi
      refine putnam2013A6Int_eq_of_zmod_eq_of_abs_sub_lt hi ?_
      have hshift := putnam2013A6Shift_abs_le i
      have htri : |a - putnam2013A6Shift i| ≤ |a| + |putnam2013A6Shift i| := by
        simpa using abs_sub_le a 0 (putnam2013A6Shift i)
      dsimp [N] at *
      omega
    have hnob :
        ∀ j : Fin 5,
          ((putnam2013A6Shift j : ZMod N) = (b : ZMod N)) →
            putnam2013A6Shift j = b := by
      intro j hj
      refine putnam2013A6Int_eq_of_zmod_eq_of_abs_sub_lt hj ?_
      have hshift := putnam2013A6Shift_abs_le j
      have htri : |b - putnam2013A6Shift j| ≤ |b| + |putnam2013A6Shift j| := by
        simpa using abs_sub_le b 0 (putnam2013A6Shift j)
      dsimp [N] at *
      omega
    have hdiff :
        embed s' - embed s = (((a : ZMod N), (b : ZMod N))) := by
      ext <;> simp [embed, a, b, sub_eq_add_neg]
    calc
      putnam2013A6TorusKernel (embed s' - embed s)
          = putnam2013A6TorusKernel (((a : ZMod N), (b : ZMod N))) := by
              rw [hdiff]
      _ = putnam2013A6Kernel a b := by
              exact putnam2013A6TorusKernel_eq_kernel_of_no_wrap hnoa hnob
      _ = putnam2013A6Kernel (s - s').1 (s - s').2 := by
              have hneg :
                  putnam2013A6Kernel (s'.1 - s.1) (s'.2 - s.2) =
                    putnam2013A6Kernel (s.1 - s'.1) (s.2 - s'.2) := by
                rw [← putnam2013A6Kernel_neg (s.1 - s'.1) (s.2 - s'.2)]
                congr <;> ring
              simpa [a, b, sub_eq_add_neg] using hneg
  have htorus_sum_eq :
      (∑ s ∈ S, ∑ s' ∈ S,
        (putnam2013A6TorusKernel (embed s' - embed s) : ℂ)) =
        ∑ s ∈ S, ∑ s' ∈ S,
          (putnam2013A6Kernel (s - s').1 (s - s').2 : ℂ) := by
    refine Finset.sum_congr rfl ?_
    intro s hs
    refine Finset.sum_congr rfl ?_
    intro s' hs'
    rw [htorus_kernel s hs s' hs']
  have hA_complex :
      (A S : ℂ) =
        ∑ s ∈ S, ∑ s' ∈ S,
          (putnam2013A6Kernel (s - s').1 (s - s').2 : ℂ) := by
    rw [hA_kernel S]
    simp
  have henergy_eq_A :
      (∑ x : ZMod N × ZMod N, ∑ y : ZMod N × ZMod N,
        putnam2013A6TorusIndicator U x * putnam2013A6TorusIndicator U y *
          (putnam2013A6TorusKernel (y - x) : ℂ)) =
        (A S : ℂ) := by
    rw [htorus_over_U, htorus_over_S, htorus_sum_eq, ← hA_complex]
  have hA_re_pos : 0 < (A S : ℂ).re := by
    rwa [henergy_eq_A] at htorus_pos
  have hA_real_pos : 0 < (A S : ℝ) := by
    simpa using hA_re_pos
  exact_mod_cast hA_real_pos
