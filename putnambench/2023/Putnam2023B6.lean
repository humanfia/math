import Mathlib

open Nat Topology Filter
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private def putnam_2023_b6_canonical (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    ∑ x ∈ Finset.range (n + 1),
      if (i.1 + 1) ∣ x ∧ (j.1 + 1) ∣ n - x then (1 : ℤ) else 0

abbrev putnam_2023_b6_solution : ℕ → ℤ :=
  fun n : ℕ => (-1) ^ (⌈(n / 2 : ℚ)⌉₊ + 1) * 2 * ⌈(n / 2 : ℚ)⌉₊

private def putnam_2023_b6_divMu (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    if (i.1 + 1) ∣ (j.1 + 1) then
      μ ((j.1 + 1) / (i.1 + 1))
    else 0

private def putnam_2023_b6_divZeta (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (i.1 + 1) ∣ (j.1 + 1) then 1 else 0

private lemma putnam_2023_b6_divMu_det (n : ℕ) :
    (putnam_2023_b6_divMu n).det = 1 := by
  classical
  rw [Matrix.det_of_upperTriangular]
  · simp [putnam_2023_b6_divMu]
  · intro i j hji
    rw [putnam_2023_b6_divMu, if_neg]
    intro hdiv
    have hle : i.1 + 1 ≤ j.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdiv
    have hlt : j.1 < i.1 := hji
    omega

private lemma putnam_2023_b6_sum_moebius_divisors (m : ℕ) :
    (∑ d ∈ m.divisors, (μ d : ℤ)) = if m = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℤ)) m
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

private lemma putnam_2023_b6_divisor_shift_sum
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∑ d ∈ b.divisors, if a ∣ d then (μ (d / a) : ℤ) else 0) =
      if a = b then 1 else 0 := by
  by_cases hab : a ∣ b
  · have hsum :
        (∑ d ∈ b.divisors, if a ∣ d then (μ (d / a) : ℤ) else 0) =
          ∑ e ∈ (b / a).divisors, (μ e : ℤ) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun e _ => a * e) ?_ ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter]
        have hedvd : e ∣ b / a := Nat.dvd_of_mem_divisors he
        have haedvd : a * e ∣ b := (Nat.dvd_div_iff_mul_dvd hab).mp hedvd
        exact ⟨Nat.mem_divisors.mpr ⟨haedvd, hb.ne.symm⟩, Nat.dvd_mul_right a e⟩
      · intro e1 _ e2 _ hmul
        exact Nat.mul_left_cancel ha hmul
      · intro d hd
        rw [Finset.mem_filter] at hd
        rcases hd with ⟨hdb, had⟩
        have hddvd : d ∣ b := Nat.dvd_of_mem_divisors hdb
        refine ⟨d / a, ?_, ?_⟩
        · have hmul : a * (d / a) ∣ b := by
            have hd_eq : a * (d / a) = d := by
              rw [mul_comm, Nat.div_mul_cancel had]
            simpa [hd_eq] using hddvd
          exact Nat.mem_divisors.mpr
            ⟨(Nat.dvd_div_iff_mul_dvd hab).mpr hmul,
              (Nat.div_pos (Nat.le_of_dvd hb hab) ha).ne.symm⟩
        · change a * (d / a) = d
          rw [mul_comm, Nat.div_mul_cancel had]
      · intro e _
        simp [Nat.mul_div_right _ ha]
    rw [hsum, putnam_2023_b6_sum_moebius_divisors]
    by_cases hba : b / a = 1
    · have hab_eq : a = b := by
        have := Nat.eq_mul_of_div_eq_right hab hba
        omega
      rw [if_pos hba, if_pos hab_eq]
    · have hne : a ≠ b := by
        intro h
        subst b
        exact hba (Nat.div_self ha)
      rw [if_neg hba, if_neg hne]
  · have hzero :
        (∑ d ∈ b.divisors, if a ∣ d then (μ (d / a) : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro d hd
      rw [if_neg]
      intro had
      exact hab (dvd_trans had (Nat.dvd_of_mem_divisors hd))
    have hne : a ≠ b := by
      intro h
      subst b
      exact hab (dvd_refl a)
    simp [hzero, hne]

private lemma putnam_2023_b6_fin_divisor_sum
    (n a b : ℕ) (hbpos : 0 < b) (hbn : b ≤ n) :
    (∑ k ∈ (Finset.univ.filter (fun k : Fin n => k.1 + 1 ∣ b)),
        if a ∣ k.1 + 1 then (μ ((k.1 + 1) / a) : ℤ) else 0) =
      ∑ d ∈ b.divisors, if a ∣ d then (μ (d / a) : ℤ) else 0 := by
  refine Finset.sum_bij (fun k _ => k.1 + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact Nat.mem_divisors.mpr ⟨hk.2, hbpos.ne.symm⟩
  · intro k1 _ k2 _ h
    apply Fin.ext
    exact Nat.succ.inj h
  · intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hddvd : d ∣ b := Nat.dvd_of_mem_divisors hd
    have hdle : d ≤ b := Nat.le_of_dvd hbpos hddvd
    refine ⟨⟨d - 1, by omega⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      constructor
      · simp
      · simpa [Nat.sub_add_cancel hdpos] using hddvd
    · simp [Nat.sub_add_cancel hdpos]
  · intro k _
    rfl

private lemma putnam_2023_b6_fin_mu_zeta_delta
    (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hbn : b ≤ n) :
    (∑ k : Fin n,
        (if a ∣ k.1 + 1 then (μ ((k.1 + 1) / a) : ℤ) else 0) *
          (if k.1 + 1 ∣ b then (1 : ℤ) else 0)) =
      if a = b then 1 else 0 := by
  trans ∑ k ∈ (Finset.univ.filter (fun k : Fin n => k.1 + 1 ∣ b)),
      if a ∣ k.1 + 1 then (μ ((k.1 + 1) / a) : ℤ) else 0
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k.1 + 1 ∣ b <;> simp [h]
  · rw [putnam_2023_b6_fin_divisor_sum n a b hb hbn]
    exact putnam_2023_b6_divisor_shift_sum a b ha hb

private lemma putnam_2023_b6_divMu_mul_divZeta (n : ℕ) :
    putnam_2023_b6_divMu n * putnam_2023_b6_divZeta n = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hdelta := putnam_2023_b6_fin_mu_zeta_delta n (i.1 + 1) (j.1 + 1)
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_le_of_lt j.2)
  by_cases hij : i = j
  · subst j
    simpa [putnam_2023_b6_divMu, putnam_2023_b6_divZeta, Matrix.one_apply] using hdelta
  · have hval : i.1 ≠ j.1 := by
      intro h
      exact hij (Fin.ext h)
    simpa [putnam_2023_b6_divMu, putnam_2023_b6_divZeta, Matrix.one_apply, hij, hval]
      using hdelta

private def putnam_2023_b6_anti (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => if i.1 + j.1 = m - 1 then 1 else 0

private lemma putnam_2023_b6_anti_submatrix_last (m : ℕ) :
    (putnam_2023_b6_anti (m + 1)).submatrix Fin.succ (Fin.last m).succAbove =
      putnam_2023_b6_anti m := by
  ext i j
  rw [Fin.succAbove_last]
  simp [putnam_2023_b6_anti]
  by_cases h : i.1 + j.1 = m - 1
  · have : i.1.succ + j.1 = m := by omega
    simp [this, h]
  · have : i.1.succ + j.1 ≠ m := by omega
    simp [this, h]

private lemma putnam_2023_b6_anti_det (m : ℕ) :
    (putnam_2023_b6_anti m).det = (-1 : ℤ) ^ (m / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Matrix.det_succ_row_zero]
      trans (-1 : ℤ) ^ m * (putnam_2023_b6_anti m).det
      · rw [Finset.sum_eq_single (Fin.last m)]
        · rw [putnam_2023_b6_anti_submatrix_last, ih]
          simp [putnam_2023_b6_anti]
        · intro j _ hne
          have hjne : j.1 ≠ m := by
            intro hv
            exact hne (Fin.ext hv)
          simp [putnam_2023_b6_anti, hjne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      · rw [ih]
        by_cases hm : m % 2 = 0
        · have hpow : (-1 : ℤ) ^ m = 1 := Even.neg_one_pow ((Nat.even_iff).mpr hm)
          rw [hpow, one_mul]
          have hdiv : (m + 1) / 2 = m / 2 := by omega
          rw [hdiv]
        · have hmod : m % 2 = 1 := by omega
          have hpow : (-1 : ℤ) ^ m = -1 := Odd.neg_one_pow ((Nat.odd_iff).mpr hmod)
          rw [hpow, neg_one_mul]
          have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
          rw [hdiv, pow_succ]
          ring

private def putnam_2023_b6_blockSparse (m : ℕ) (alpha : Fin (m + 1) → ℤ) :
    Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ :=
  Matrix.fromBlocks (putnam_2023_b6_anti m)
    (fun i _ => alpha i.castSucc)
    (fun _ j => alpha j.castSucc)
    (fun _ _ => (2 : ℤ))

private lemma putnam_2023_b6_anti_mul_single
    (m : ℕ) (alpha : Fin (m + 1) → ℤ) (j : Fin m) :
    (∑ r : Fin m, (-alpha (Fin.castSucc r.rev)) * putnam_2023_b6_anti m r j) =
      -alpha j.castSucc := by
  rw [Finset.sum_eq_single j.rev]
  · have hanti : putnam_2023_b6_anti m j.rev j = 1 := by
      rw [putnam_2023_b6_anti, if_pos]
      rw [Fin.val_rev]
      omega
    rw [hanti, mul_one, Fin.rev_rev]
  · intro r _ hne
    have hnot : ¬ r.1 + j.1 = m - 1 := by
      intro h
      have hrv : r = j.rev := by
        apply Fin.ext
        rw [Fin.val_rev]
        omega
      exact hne hrv
    simp [putnam_2023_b6_anti, hnot]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

private lemma putnam_2023_b6_blockSparse_det
    (m : ℕ) (alpha : Fin (m + 1) → ℤ)
    (hsum : (∑ r : Fin m, alpha r.castSucc * alpha (Fin.castSucc r.rev)) =
      2 - (2 * (((m + 2) / 2 : ℕ) : ℤ))) :
    (putnam_2023_b6_blockSparse m alpha).det =
      (-1 : ℤ) ^ (((m + 2) / 2) + 1) *
        (2 * (((m + 2) / 2 : ℕ) : ℤ)) := by
  let R : Matrix (Fin 1) (Fin m) ℤ := fun _ r => -alpha (Fin.castSucc r.rev)
  let L : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ :=
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) 0 R
      (1 : Matrix (Fin 1) (Fin 1) ℤ)
  let scalar : ℤ := 2 - ∑ r : Fin m, alpha (Fin.castSucc r.rev) * alpha r.castSucc
  let U : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ :=
    Matrix.fromBlocks (putnam_2023_b6_anti m) (fun i _ => alpha i.castSucc) 0
      (fun _ _ => scalar)
  have hLdet : L.det = 1 := by
    simp [L]
  have hmul : L * putnam_2023_b6_blockSparse m alpha = U := by
    ext i j; rcases i with i | i <;> rcases j with j | j
    · simp [L, putnam_2023_b6_blockSparse, U, Matrix.fromBlocks_multiply]
    · simp [L, putnam_2023_b6_blockSparse, U, Matrix.fromBlocks_multiply]
    · simp [L, putnam_2023_b6_blockSparse, U, Matrix.fromBlocks_multiply]
      rw [Matrix.mul_apply]
      change (∑ x : Fin m,
          (-alpha (Fin.castSucc x.rev)) * putnam_2023_b6_anti m x j) +
          alpha j.castSucc = 0
      rw [putnam_2023_b6_anti_mul_single]
      ring
    · simp [L, putnam_2023_b6_blockSparse, U, Matrix.fromBlocks_multiply]
      rw [Matrix.mul_apply]
      have hsumneg :
          (∑ x : Fin m, (-alpha (Fin.castSucc x.rev)) * alpha x.castSucc) =
            -∑ x : Fin m, alpha (Fin.castSucc x.rev) * alpha x.castSucc := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [hsumneg]
      dsimp [scalar]
      ring
  have hdetU : U.det = (putnam_2023_b6_anti m).det * scalar := by
    simp [U]
  have hdet : (putnam_2023_b6_blockSparse m alpha).det = U.det := by
    have h := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, hLdet, one_mul] at h
    exact h
  rw [hdet, hdetU, putnam_2023_b6_anti_det]
  have hsum' : (∑ r : Fin m, alpha (Fin.castSucc r.rev) * alpha r.castSucc) =
      2 - (2 * (((m + 2) / 2 : ℕ) : ℤ)) := by
    rw [← hsum]
    apply Finset.sum_bij (fun r _ => r.rev) ?_ ?_ ?_ ?_
    · intro r _
      exact Finset.mem_univ _
    · intro _ _ _ _ h
      exact Fin.rev_injective h
    · intro b _
      exact ⟨b.rev, Finset.mem_univ _, by simp⟩
    · intro r _
      simp [Fin.rev_rev, mul_comm]
  have hscalar : scalar = 2 * (((m + 2) / 2 : ℕ) : ℤ) := by
    dsimp [scalar]
    rw [hsum']
    let k : ℤ := (((m + 2) / 2 : ℕ) : ℤ)
    change 2 - (2 - 2 * k) = 2 * k
    ring
  rw [hscalar]
  have hexp : ((m + 2) / 2 + 1) = m / 2 + 2 := by omega
  rw [hexp, pow_add, pow_two]
  ring

private lemma putnam_2023_b6_sum_mu_floor (N : ℕ) (hN : 0 < N) :
    (∑ d ∈ Finset.Ioc 0 N, (μ d : ℤ) * ((N / d : ℕ) : ℤ)) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
    (f := (μ : ArithmeticFunction ℤ)) N
  rw [← h]
  have hconv : (μ * (ζ : ArithmeticFunction ℤ)) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℤ)
  rw [hconv]
  rw [Finset.sum_eq_single 1]
  · simp [ArithmeticFunction.one_apply]
  · intro b _ hne
    rw [ArithmeticFunction.one_apply, if_neg hne]
  · intro hnot
    have hmem : 1 ∈ Finset.Ioc 0 N := by
      rw [Finset.mem_Ioc]
      omega
    exact False.elim (hnot hmem)

private lemma putnam_2023_b6_sum_fin_range {β : Type*} [AddCommMonoid β]
    (n : ℕ) (f : ℕ → β) :
    (∑ x : Fin (n + 1), f x.1) = ∑ x ∈ Finset.range (n + 1), f x := by
  symm
  refine Finset.sum_bij
    (fun x hx => (⟨x, by simpa [Finset.mem_range] using hx⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_univ _
  · intro _ _ _ _ h
    exact congr_arg Fin.val h
  · intro x _
    refine ⟨x.1, ?_, rfl⟩
    simpa [Finset.mem_range] using x.2
  · intro _ _
    rfl

private def putnam_2023_b6_B (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℤ :=
  fun i x => if (i.1 + 1) ∣ x.1 then 1 else 0

private def putnam_2023_b6_R (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun x y => if x.1 + y.1 = n then 1 else 0

private def putnam_2023_b6_alphaNat (n p : ℕ) : ℤ :=
  ∑ d ∈ Finset.Ioc 0 (n / p), (μ d : ℤ)

private def putnam_2023_b6_alpha (n : ℕ) : Fin n → ℤ :=
  fun i => putnam_2023_b6_alphaNat n (i.1 + 1)

private def putnam_2023_b6_E (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℤ :=
  fun i x =>
    if x.1 = 0 then putnam_2023_b6_alpha n i else if i.1 + 1 = x.1 then 1 else 0

private def putnam_2023_b6_count (n a b : ℕ) : ℤ :=
  ∑ p ∈ Finset.Ioc 0 (n - 1),
    if a * p ≤ n ∧ b * (n - p) ≤ n then (1 : ℤ) else 0

private def putnam_2023_b6_scalar (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.Ioc 0 (n - 1),
    putnam_2023_b6_alphaNat n p * putnam_2023_b6_alphaNat n (n - p)

private lemma putnam_2023_b6_R_mul_B_transpose_apply
    (n : ℕ) (x : Fin (n + 1)) (j : Fin n) :
    (∑ y : Fin (n + 1),
        putnam_2023_b6_R n x y * (putnam_2023_b6_B n).transpose y j) =
      if (j.1 + 1) ∣ n - x.1 then (1 : ℤ) else 0 := by
  let y0 : Fin (n + 1) := ⟨n - x.1, by omega⟩
  rw [Finset.sum_eq_single y0]
  · have hxsum : x.1 + y0.1 = n := by
      dsimp [y0]
      omega
    simp [putnam_2023_b6_R, putnam_2023_b6_B, hxsum, y0]
  · intro y _ hy
    have hneq : x.1 + y.1 ≠ n := by
      intro hsum
      apply hy
      apply Fin.ext
      dsimp [y0]
      omega
    simp [putnam_2023_b6_R, hneq]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

private lemma putnam_2023_b6_canonical_eq_mul (n : ℕ) :
    putnam_2023_b6_canonical n =
      putnam_2023_b6_B n * putnam_2023_b6_R n * (putnam_2023_b6_B n).transpose := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  symm
  trans ∑ x : Fin (n + 1),
      (if (i.1 + 1) ∣ x.1 then (1 : ℤ) else 0) *
        (if (j.1 + 1) ∣ n - x.1 then (1 : ℤ) else 0)
  · apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.mul_apply, putnam_2023_b6_R_mul_B_transpose_apply]
    simp [putnam_2023_b6_B]
  · rw [putnam_2023_b6_sum_fin_range n
        (fun x => (if (i.1 + 1) ∣ x then (1 : ℤ) else 0) *
          (if (j.1 + 1) ∣ n - x then (1 : ℤ) else 0))]
    change (∑ x ∈ Finset.range (n + 1),
        (if (i.1 + 1) ∣ x then (1 : ℤ) else 0) *
          (if (j.1 + 1) ∣ n - x then (1 : ℤ) else 0)) =
      ∑ x ∈ Finset.range (n + 1),
        if (i.1 + 1) ∣ x ∧ (j.1 + 1) ∣ n - x then (1 : ℤ) else 0
    apply Finset.sum_congr rfl
    intro x _
    by_cases hi : (i.1 + 1) ∣ x
    · by_cases hj : (j.1 + 1) ∣ n - x <;> simp [hi, hj]
    · simp [hi]

private lemma putnam_2023_b6_fin_mu_zero_sum
    (n a : ℕ) (ha : 0 < a) :
    (∑ k : Fin n, if a ∣ k.1 + 1 then (μ ((k.1 + 1) / a) : ℤ) else 0) =
      ∑ d ∈ Finset.Ioc 0 (n / a), (μ d : ℤ) := by
  trans ∑ k ∈ (Finset.univ.filter (fun k : Fin n => a ∣ k.1 + 1)),
      (μ ((k.1 + 1) / a) : ℤ)
  · rw [Finset.sum_filter]
  · symm
    refine Finset.sum_bij (fun d _ => (⟨a * d - 1, by
      have hdmem : d ∈ Finset.Ioc 0 (n / a) := by assumption
      rw [Finset.mem_Ioc] at hdmem
      have hmul' : d * a ≤ n := (Nat.le_div_iff_mul_le ha).mp hdmem.2
      have hmul : a * d ≤ n := by simpa [Nat.mul_comm] using hmul'
      have hpos : 0 < a * d := Nat.mul_pos ha hdmem.1
      omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter]
      constructor
      · exact Finset.mem_univ _
      · rw [Nat.sub_add_cancel]
        · exact dvd_mul_right a d
        · rw [Finset.mem_Ioc] at hd
          exact Nat.mul_pos ha hd.1
    · intro d1 hd1 d2 hd2 hfin
      have hval := congr_arg Fin.val hfin
      change a * d1 - 1 = a * d2 - 1 at hval
      rw [Finset.mem_Ioc] at hd1 hd2
      have hpos1 : 0 < a * d1 := Nat.mul_pos ha hd1.1
      have hpos2 : 0 < a * d2 := Nat.mul_pos ha hd2.1
      have hmul : a * d1 = a * d2 := by omega
      exact Nat.mul_left_cancel ha hmul
    · intro k hk
      rw [Finset.mem_filter] at hk
      rcases hk with ⟨_, hkdiv⟩
      refine ⟨(k.1 + 1) / a, ?_, ?_⟩
      · rw [Finset.mem_Ioc]
        constructor
        · exact Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hkdiv) ha
        · rw [Nat.le_div_iff_mul_le ha]
          rw [Nat.div_mul_cancel hkdiv]
          exact Nat.succ_le_iff.mpr k.2
      · apply Fin.ext
        simp
        rw [mul_comm a, Nat.div_mul_cancel hkdiv]
        omega
    · intro d hd
      rw [Nat.sub_add_cancel]
      · rw [Nat.mul_div_right _ ha]
      · rw [Finset.mem_Ioc] at hd
        exact Nat.mul_pos ha hd.1

private lemma putnam_2023_b6_divMu_mul_B (n : ℕ) :
    putnam_2023_b6_divMu n * putnam_2023_b6_B n = putnam_2023_b6_E n := by
  ext i x
  rw [Matrix.mul_apply]
  by_cases hx0 : x.1 = 0
  · simp [putnam_2023_b6_B, putnam_2023_b6_E, putnam_2023_b6_alpha,
      putnam_2023_b6_alphaNat, putnam_2023_b6_divMu, hx0,
      putnam_2023_b6_fin_mu_zero_sum]
  · have hxpos : 0 < x.1 := Nat.pos_of_ne_zero hx0
    have hxle : x.1 ≤ n := by omega
    have hdelta := putnam_2023_b6_fin_mu_zeta_delta n (i.1 + 1) x.1
      (Nat.succ_pos _) hxpos hxle
    rw [putnam_2023_b6_E]
    simp [hx0]
    by_cases hix : i.1 + 1 = x.1
    · simp [hix]
      simpa [putnam_2023_b6_divMu, putnam_2023_b6_B, hix] using hdelta
    · simp [hix]
      have hne : i.1 + 1 ≠ x.1 := hix
      simpa [putnam_2023_b6_divMu, putnam_2023_b6_B, hne] using hdelta

private lemma putnam_2023_b6_R_mul_E_transpose_apply
    (n : ℕ) (x : Fin (n + 1)) (j : Fin n) :
    (∑ y : Fin (n + 1),
        putnam_2023_b6_R n x y * (putnam_2023_b6_E n).transpose y j) =
      if n - x.1 = 0 then putnam_2023_b6_alpha n j
      else if j.1 + 1 = n - x.1 then (1 : ℤ) else 0 := by
  let y0 : Fin (n + 1) := ⟨n - x.1, by omega⟩
  rw [Finset.sum_eq_single y0]
  · have hxsum : x.1 + y0.1 = n := by
      dsimp [y0]
      omega
    simp [putnam_2023_b6_R, putnam_2023_b6_E, hxsum, y0]
  · intro y _ hy
    have hneq : x.1 + y.1 ≠ n := by
      intro hsum
      apply hy
      apply Fin.ext
      dsimp [y0]
      omega
    simp [putnam_2023_b6_R, hneq]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

private lemma putnam_2023_b6_E_R_E_apply_of_pos
    (n : ℕ) (hn : 0 < n) (i j : Fin n) :
    (putnam_2023_b6_E n * putnam_2023_b6_R n * (putnam_2023_b6_E n).transpose) i j =
      (if j.1 + 1 = n then putnam_2023_b6_alpha n i else 0) +
        (if i.1 + 1 = n then putnam_2023_b6_alpha n j
         else if i.1 + 1 + (j.1 + 1) = n then (1 : ℤ) else 0) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  trans ∑ x : Fin (n + 1), putnam_2023_b6_E n i x *
        (if n - x.1 = 0 then putnam_2023_b6_alpha n j
         else if j.1 + 1 = n - x.1 then (1 : ℤ) else 0)
  · apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.mul_apply, putnam_2023_b6_R_mul_E_transpose_apply]
  · rw [Fin.sum_univ_succ]
    trans putnam_2023_b6_alpha n i * (if j.1 + 1 = n then (1 : ℤ) else 0) +
        ∑ x : Fin n, (if i.1 = x.1 then (1 : ℤ) else 0) *
          (if n - (x.1 + 1) = 0 then putnam_2023_b6_alpha n j
           else if j.1 + 1 = n - (x.1 + 1) then (1 : ℤ) else 0)
    · congr 1
      · simp [putnam_2023_b6_E, hn.ne.symm]
      · apply Finset.sum_congr rfl
        intro x _
        simp [putnam_2023_b6_E]
    · rw [Finset.sum_eq_single i]
      · by_cases hj : j.1 + 1 = n
        · simp [hj]
          by_cases hi : i.1 + 1 = n
          · simp [hi]
          · have hz : n - (i.1 + 1) ≠ 0 := by omega
            have hnneq : n ≠ n - (i.1 + 1) := by omega
            simp [hi, hz, hnneq]
        · simp [hj]
          by_cases hi : i.1 + 1 = n
          · simp [hi]
          · have hz : n - (i.1 + 1) ≠ 0 := by omega
            by_cases hsum : i.1 + 1 + (j.1 + 1) = n
            · have hsub : j.1 + 1 = n - (i.1 + 1) := by omega
              simp [hi, hz, hsub]
            · have hsub : j.1 + 1 ≠ n - (i.1 + 1) := by omega
              simp [hi, hz, hsub, hsum]
      · intro x _ hxi
        have hxne : i.1 ≠ x.1 := by
          intro h
          exact hxi (Fin.ext h.symm)
        simp [hxne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))

private lemma putnam_2023_b6_alpha_last (m : ℕ) :
    putnam_2023_b6_alpha (m + 1) (Fin.last m) = 1 := by
  simp [putnam_2023_b6_alpha, putnam_2023_b6_alphaNat]

private lemma putnam_2023_b6_E_R_E_reindex_blockSparse (m : ℕ) :
    (putnam_2023_b6_E (m + 1) * putnam_2023_b6_R (m + 1) *
        (putnam_2023_b6_E (m + 1)).transpose).submatrix
        (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1))
        (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1)) =
      putnam_2023_b6_blockSparse m (putnam_2023_b6_alpha (m + 1)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rw [Matrix.submatrix_apply, putnam_2023_b6_E_R_E_apply_of_pos]
    · have hival : i.1 ≠ m := by omega
      have hjval : j.1 ≠ m := by omega
      have hci : (Fin.castAdd 1 i : Fin (m + 1)) = i.castSucc := by
        apply Fin.ext
        rfl
      have hcj : (Fin.castAdd 1 j : Fin (m + 1)) = j.castSucc := by
        apply Fin.ext
        rfl
      simp [putnam_2023_b6_blockSparse, putnam_2023_b6_anti, hival, hjval, hci, hcj]
      by_cases hanti : i.1 + j.1 = m - 1
      · have hsum : i.1 + 1 + (j.1 + 1) = m + 1 := by omega
        simp [hanti, hsum]
      · have hsum : i.1 + 1 + (j.1 + 1) ≠ m + 1 := by omega
        simp [hanti, hsum]
    · omega
  · rw [Matrix.submatrix_apply, putnam_2023_b6_E_R_E_apply_of_pos]
    · have hival : i.1 ≠ m := by omega
      have hci : (Fin.castAdd 1 i : Fin (m + 1)) = i.castSucc := by
        apply Fin.ext
        rfl
      fin_cases j
      simp [putnam_2023_b6_blockSparse, hival, hci, finSumFinEquiv]
    · omega
  · rw [Matrix.submatrix_apply, putnam_2023_b6_E_R_E_apply_of_pos]
    · have hjval : j.1 ≠ m := by omega
      have hcj : (Fin.castAdd 1 j : Fin (m + 1)) = j.castSucc := by
        apply Fin.ext
        rfl
      fin_cases i
      simp [putnam_2023_b6_blockSparse, hjval, hcj, finSumFinEquiv]
    · omega
  · rw [Matrix.submatrix_apply, putnam_2023_b6_E_R_E_apply_of_pos]
    · fin_cases i
      fin_cases j
      have hlast : (Fin.natAdd m (0 : Fin 1) : Fin (m + 1)) = Fin.last m := by
        apply Fin.ext
        simp
      simp [putnam_2023_b6_blockSparse, hlast, putnam_2023_b6_alpha_last, finSumFinEquiv]
    · omega

private lemma putnam_2023_b6_count_11 (n : ℕ) :
    putnam_2023_b6_count n 1 1 = (n - 1 : ℕ) := by
  unfold putnam_2023_b6_count
  trans ∑ p ∈ Finset.Ioc 0 (n - 1), (1 : ℤ)
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_Ioc] at hp
    simp
    omega
  · simp

private lemma putnam_2023_b6_count_1b (n b : ℕ) (hb : 2 ≤ b) :
    putnam_2023_b6_count n 1 b = (n / b : ℕ) := by
  have hbpos : 0 < b := by omega
  unfold putnam_2023_b6_count
  trans ∑ p ∈ Finset.Ioc 0 (n - 1), if b * (n - p) ≤ n then (1 : ℤ) else 0
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_Ioc] at hp
    have hp_le : p ≤ n := by omega
    simp [hp_le]
  · rw [Finset.sum_boole]
    have hcard :
        ((Finset.Ioc 0 (n - 1)).filter (fun p => b * (n - p) ≤ n)).card =
          (Finset.Ioc 0 (n / b)).card := by
      refine Finset.card_bij (fun p _ => n - p) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpI, hcond⟩
        rw [Finset.mem_Ioc] at hpI ⊢
        constructor
        · exact Nat.sub_pos_of_lt (by omega : p < n)
        · rw [Nat.le_div_iff_mul_le hbpos]
          simpa [mul_comm] using hcond
      · intro p hp q hq heq
        rw [Finset.mem_filter] at hp hq
        rw [Finset.mem_Ioc] at hp hq
        change n - p = n - q at heq
        omega
      · intro q hq
        rw [Finset.mem_Ioc] at hq
        refine ⟨n - q, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · constructor
            · have hqb : q * b ≤ n := (Nat.le_div_iff_mul_le hbpos).mp hq.2
              have hq_lt_n : q < n := by nlinarith
              exact Nat.sub_pos_of_lt hq_lt_n
            · omega
          · have hqb : q * b ≤ n := (Nat.le_div_iff_mul_le hbpos).mp hq.2
            have hqn : q ≤ n := by nlinarith
            have hsub : n - (n - q) = q := by omega
            simpa [hsub, mul_comm] using hqb
        · change n - (n - q) = q
          have hqb : q * b ≤ n := (Nat.le_div_iff_mul_le hbpos).mp hq.2
          have hqn : q ≤ n := by nlinarith
          omega
    rw [hcard]
    simp

private lemma putnam_2023_b6_count_a1 (n a : ℕ) (ha : 2 ≤ a) :
    putnam_2023_b6_count n a 1 = (n / a : ℕ) := by
  have hapos : 0 < a := by omega
  unfold putnam_2023_b6_count
  trans ∑ p ∈ Finset.Ioc 0 (n - 1), if a * p ≤ n then (1 : ℤ) else 0
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_Ioc] at hp
    simp
  · rw [Finset.sum_boole]
    have hcard :
        ((Finset.Ioc 0 (n - 1)).filter (fun p => a * p ≤ n)).card =
          (Finset.Ioc 0 (n / a)).card := by
      refine Finset.card_bij (fun p _ => p) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpI, hcond⟩
        rw [Finset.mem_Ioc] at hpI ⊢
        constructor
        · exact hpI.1
        · rw [Nat.le_div_iff_mul_le hapos]
          simpa [mul_comm] using hcond
      · intro p _ q _ h
        exact h
      · intro p hp
        rw [Finset.mem_Ioc] at hp
        refine ⟨p, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · constructor
          · exact hp.1
          · have hpa : p * a ≤ n := (Nat.le_div_iff_mul_le hapos).mp hp.2
            have hp_lt_n : p < n := by nlinarith
            omega
        · have hpa : p * a ≤ n := (Nat.le_div_iff_mul_le hapos).mp hp.2
          simpa [mul_comm] using hpa
    rw [hcard]
    simp

private lemma putnam_2023_b6_count_condition_ge2
    (n a b p : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hp : p ∈ Finset.Ioc 0 (n - 1))
    (hcond : a * p ≤ n ∧ b * (n - p) ≤ n) :
    a = 2 ∧ b = 2 ∧ Even n ∧ p = n / 2 := by
  rw [Finset.mem_Ioc] at hp
  have hppos : 0 < p := hp.1
  have hqpos : 0 < n - p := by omega
  have h2p : 2 * p ≤ n := by
    exact (Nat.mul_le_mul_right p ha).trans hcond.1
  have h2q : 2 * (n - p) ≤ n := by
    exact (Nat.mul_le_mul_right (n - p) hb).trans hcond.2
  have hp_eq : 2 * p = n := by omega
  have hq_eq : 2 * (n - p) = n := by omega
  have ha_le : a ≤ 2 :=
    Nat.le_of_mul_le_mul_right (show a * p ≤ 2 * p by omega) hppos
  have hb_le : b ≤ 2 :=
    Nat.le_of_mul_le_mul_right (show b * (n - p) ≤ 2 * (n - p) by omega) hqpos
  refine ⟨by omega, by omega, ?_, by omega⟩
  exact ⟨p, by omega⟩

private lemma putnam_2023_b6_count_ab
    (n a b : ℕ) (hn : 0 < n) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    putnam_2023_b6_count n a b =
      if a = 2 ∧ b = 2 ∧ Even n then (1 : ℤ) else 0 := by
  by_cases hcase : a = 2 ∧ b = 2 ∧ Even n
  · rw [if_pos hcase]
    rcases hcase with ⟨rfl, rfl, hev⟩
    rcases hev with ⟨k, hk⟩
    have hndiv : n / 2 = k := by omega
    unfold putnam_2023_b6_count
    rw [Finset.sum_eq_single (n / 2)]
    · rw [if_pos]
      constructor <;> rw [hndiv] <;> omega
    · intro p hp hpne
      rw [if_neg]
      intro hcond
      have hinfo := putnam_2023_b6_count_condition_ge2 n 2 2 p
        (by omega) (by omega) hp hcond
      exact hpne hinfo.2.2.2
    · intro hnot
      have hmem : n / 2 ∈ Finset.Ioc 0 (n - 1) := by
        rw [Finset.mem_Ioc]
        constructor <;> rw [hndiv] <;> omega
      exact False.elim (hnot hmem)
  · rw [if_neg hcase]
    unfold putnam_2023_b6_count
    apply Finset.sum_eq_zero
    intro p hp
    rw [if_neg]
    intro hcond
    have hinfo := putnam_2023_b6_count_condition_ge2 n a b p ha hb hp hcond
    exact hcase ⟨hinfo.1, hinfo.2.1, hinfo.2.2.1⟩

private lemma putnam_2023_b6_mu_two : (μ 2 : ℤ) = -1 := by
  native_decide

private lemma putnam_2023_b6_alphaNat_indicator (n p : ℕ) (hp : 0 < p) :
    putnam_2023_b6_alphaNat n p =
      ∑ a ∈ Finset.Ioc 0 n, if a * p ≤ n then (μ a : ℤ) else 0 := by
  unfold putnam_2023_b6_alphaNat
  rw [← Finset.sum_filter]
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc]
  constructor
  · rintro ⟨ha0, hadiv⟩
    have hap : a * p ≤ n := (Nat.le_div_iff_mul_le hp).mp hadiv
    have han : a ≤ n := by
      have hp1 : 1 ≤ p := Nat.succ_le_of_lt hp
      nlinarith
    exact ⟨⟨ha0, han⟩, hap⟩
  · rintro ⟨⟨ha0, _han⟩, hap⟩
    exact ⟨ha0, (Nat.le_div_iff_mul_le hp).mpr hap⟩

private lemma putnam_2023_b6_scalar_expand (n : ℕ) :
    putnam_2023_b6_scalar n =
      ∑ a ∈ Finset.Ioc 0 n, ∑ b ∈ Finset.Ioc 0 n,
        (μ a : ℤ) * (μ b : ℤ) * putnam_2023_b6_count n a b := by
  unfold putnam_2023_b6_scalar
  trans ∑ p ∈ Finset.Ioc 0 (n - 1),
      (∑ a ∈ Finset.Ioc 0 n, if a * p ≤ n then (μ a : ℤ) else 0) *
        (∑ b ∈ Finset.Ioc 0 n, if b * (n - p) ≤ n then (μ b : ℤ) else 0)
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_Ioc] at hp
    have hp_pos : 0 < p := hp.1
    have hnp_pos : 0 < n - p := by omega
    rw [putnam_2023_b6_alphaNat_indicator n p hp_pos,
      putnam_2023_b6_alphaNat_indicator n (n - p) hnp_pos]
  · trans ∑ p ∈ Finset.Ioc 0 (n - 1), ∑ a ∈ Finset.Ioc 0 n, ∑ b ∈ Finset.Ioc 0 n,
        (if a * p ≤ n then (μ a : ℤ) else 0) *
          (if b * (n - p) ≤ n then (μ b : ℤ) else 0)
    · apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      unfold putnam_2023_b6_count
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      by_cases haCond : a * p ≤ n
      · by_cases hbCond : b * (n - p) ≤ n
        · simp [haCond, hbCond]
        · simp [haCond, hbCond]
      · simp [haCond]

private lemma putnam_2023_b6_sum_mu_floor_tail (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ (Finset.Ioc 0 n).erase 1, (μ d : ℤ) * ((n / d : ℕ) : ℤ)) =
      1 - (n : ℤ) := by
  have hmem : 1 ∈ Finset.Ioc 0 n := by
    rw [Finset.mem_Ioc]
    omega
  have hsplit := Finset.sum_erase_add (Finset.Ioc 0 n)
    (fun d => (μ d : ℤ) * ((n / d : ℕ) : ℤ)) hmem
  have hfull := putnam_2023_b6_sum_mu_floor n hn
  rw [hfull] at hsplit
  have hsplit2 :
      (∑ d ∈ (Finset.Ioc 0 n).erase 1, (μ d : ℤ) * ((n / d : ℕ) : ℤ)) +
          (n : ℤ) = 1 := by
    simpa using hsplit
  omega

private lemma putnam_2023_b6_row_one (n : ℕ) (hn : 0 < n) :
    (∑ b ∈ Finset.Ioc 0 n,
      (μ 1 : ℤ) * (μ b : ℤ) * putnam_2023_b6_count n 1 b) = 0 := by
  have hmem : 1 ∈ Finset.Ioc 0 n := by
    rw [Finset.mem_Ioc]
    omega
  rw [← Finset.sum_erase_add (Finset.Ioc 0 n)
    (fun b => (μ 1 : ℤ) * (μ b : ℤ) * putnam_2023_b6_count n 1 b) hmem]
  have htail : (∑ b ∈ (Finset.Ioc 0 n).erase 1,
      (μ 1 : ℤ) * (μ b : ℤ) * putnam_2023_b6_count n 1 b) = 1 - (n : ℤ) := by
    trans ∑ b ∈ (Finset.Ioc 0 n).erase 1, (μ b : ℤ) * ((n / b : ℕ) : ℤ)
    · apply Finset.sum_congr rfl
      intro b hb
      have hb2 : 2 ≤ b := by
        rw [Finset.mem_erase, Finset.mem_Ioc] at hb
        omega
      rw [putnam_2023_b6_count_1b n b hb2]
      simp
    · exact putnam_2023_b6_sum_mu_floor_tail n hn
  rw [htail]
  rw [putnam_2023_b6_count_11]
  simp
  omega

private lemma putnam_2023_b6_col_tail (n : ℕ) (hn : 0 < n) :
    (∑ a ∈ (Finset.Ioc 0 n).erase 1,
      (μ a : ℤ) * (μ 1 : ℤ) * putnam_2023_b6_count n a 1) = 1 - (n : ℤ) := by
  trans ∑ a ∈ (Finset.Ioc 0 n).erase 1, (μ a : ℤ) * ((n / a : ℕ) : ℤ)
  · apply Finset.sum_congr rfl
    intro a ha
    have ha2 : 2 ≤ a := by
      rw [Finset.mem_erase, Finset.mem_Ioc] at ha
      omega
    rw [putnam_2023_b6_count_a1 n a ha2]
    simp
  · exact putnam_2023_b6_sum_mu_floor_tail n hn

private lemma putnam_2023_b6_tailtail (n : ℕ) (hn : 0 < n) :
    (∑ a ∈ (Finset.Ioc 0 n).erase 1, ∑ b ∈ (Finset.Ioc 0 n).erase 1,
      (μ a : ℤ) * (μ b : ℤ) * putnam_2023_b6_count n a b) =
        if Even n then (1 : ℤ) else 0 := by
  by_cases hev : Even n
  · rw [if_pos hev]
    have hn2 : 2 ≤ n := by
      rcases hev with ⟨k, hk⟩
      omega
    have h2mem : 2 ∈ (Finset.Ioc 0 n).erase 1 := by
      rw [Finset.mem_erase, Finset.mem_Ioc]
      omega
    rw [Finset.sum_eq_single_of_mem 2 h2mem]
    · rw [Finset.sum_eq_single_of_mem 2 h2mem]
      · rw [putnam_2023_b6_count_ab n 2 2 hn (by omega) (by omega), if_pos]
        · simp [putnam_2023_b6_mu_two]
        · exact ⟨rfl, rfl, hev⟩
      · intro b hb hbne
        have hb2 : 2 ≤ b := by
          rw [Finset.mem_erase, Finset.mem_Ioc] at hb
          omega
        rw [putnam_2023_b6_count_ab n 2 b hn (by omega) hb2, if_neg]
        · simp
        · intro h
          exact hbne h.2.1
    · intro a ha hane
      apply Finset.sum_eq_zero
      intro b hb
      have ha2 : 2 ≤ a := by
        rw [Finset.mem_erase, Finset.mem_Ioc] at ha
        omega
      have hb2 : 2 ≤ b := by
        rw [Finset.mem_erase, Finset.mem_Ioc] at hb
        omega
      rw [putnam_2023_b6_count_ab n a b hn ha2 hb2, if_neg]
      · simp
      · intro h
        exact hane h.1
  · rw [if_neg hev]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    have ha2 : 2 ≤ a := by
      rw [Finset.mem_erase, Finset.mem_Ioc] at ha
      omega
    have hb2 : 2 ≤ b := by
      rw [Finset.mem_erase, Finset.mem_Ioc] at hb
      omega
    rw [putnam_2023_b6_count_ab n a b hn ha2 hb2, if_neg]
    · simp
    · intro h
      exact hev h.2.2

private lemma putnam_2023_b6_scalar_eval (n : ℕ) (hn : 0 < n) :
    putnam_2023_b6_scalar n =
      1 - (n : ℤ) + if Even n then (1 : ℤ) else 0 := by
  rw [putnam_2023_b6_scalar_expand n]
  have hmem : 1 ∈ Finset.Ioc 0 n := by
    rw [Finset.mem_Ioc]
    omega
  rw [← Finset.sum_erase_add (Finset.Ioc 0 n)
    (fun a => ∑ b ∈ Finset.Ioc 0 n,
      (μ a : ℤ) * (μ b : ℤ) * putnam_2023_b6_count n a b) hmem]
  rw [putnam_2023_b6_row_one n hn]
  have htailRows :
      (∑ a ∈ (Finset.Ioc 0 n).erase 1,
        ∑ b ∈ Finset.Ioc 0 n, (μ a : ℤ) * (μ b : ℤ) * putnam_2023_b6_count n a b) =
          (1 - (n : ℤ)) + (if Even n then (1 : ℤ) else 0) := by
    trans ∑ a ∈ (Finset.Ioc 0 n).erase 1,
        ((μ a : ℤ) * (μ 1 : ℤ) * putnam_2023_b6_count n a 1 +
          ∑ b ∈ (Finset.Ioc 0 n).erase 1,
            (μ a : ℤ) * (μ b : ℤ) * putnam_2023_b6_count n a b)
    · apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_erase_add (Finset.Ioc 0 n)
        (fun b => (μ a : ℤ) * (μ b : ℤ) * putnam_2023_b6_count n a b) hmem]
      ring
    · rw [Finset.sum_add_distrib]
      rw [putnam_2023_b6_col_tail n hn, putnam_2023_b6_tailtail n hn]
  rw [htailRows]
  ring

private lemma putnam_2023_b6_scalar_eval_closed (n : ℕ) (hn : 0 < n) :
    putnam_2023_b6_scalar n = 2 - 2 * (((n + 1) / 2 : ℕ) : ℤ) := by
  rw [putnam_2023_b6_scalar_eval n hn]
  by_cases hEven : Even n
  · have hEven' := hEven
    rcases hEven with ⟨k, hk⟩
    have hdiv : (n + 1) / 2 = k := by omega
    rw [if_pos hEven', hdiv]
    omega
  · have hOdd : Odd n := Nat.not_even_iff_odd.mp hEven
    rcases hOdd with ⟨k, hk⟩
    have hdiv : (n + 1) / 2 = k + 1 := by omega
    rw [if_neg hEven, hdiv]
    omega

private lemma putnam_2023_b6_alpha_inner_eq_scalar (m : ℕ) :
    (∑ r : Fin m,
      putnam_2023_b6_alpha (m + 1) r.castSucc *
        putnam_2023_b6_alpha (m + 1) (Fin.castSucc r.rev)) =
      putnam_2023_b6_scalar (m + 1) := by
  unfold putnam_2023_b6_scalar putnam_2023_b6_alpha
  symm
  refine Finset.sum_bij (fun p hp => (⟨p - 1, by
    rw [Finset.mem_Ioc] at hp
    omega⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro p hp q hq heq
    have hval := congr_arg Fin.val heq
    rw [Finset.mem_Ioc] at hp hq
    change p - 1 = q - 1 at hval
    omega
  · intro r _
    refine ⟨r.1 + 1, ?_, ?_⟩
    · rw [Finset.mem_Ioc]
      omega
    · apply Fin.ext
      simp
  · intro p hp
    rw [Finset.mem_Ioc] at hp
    simp
    have hp1 : p - 1 + 1 = p := by omega
    rw [hp1]
    have hp2 : m - p + 1 = m + 1 - p := by omega
    rw [hp2]

private lemma putnam_2023_b6_canonical_det_blockSparse (m : ℕ) :
    (putnam_2023_b6_canonical (m + 1)).det =
      (putnam_2023_b6_blockSparse m (putnam_2023_b6_alpha (m + 1))).det := by
  let M := putnam_2023_b6_divMu (m + 1)
  let C := putnam_2023_b6_canonical (m + 1)
  let B := putnam_2023_b6_B (m + 1)
  let R := putnam_2023_b6_R (m + 1)
  let E := putnam_2023_b6_E (m + 1)
  have htransform : M * C * M.transpose = E * R * E.transpose := by
    calc
      M * C * M.transpose = M * (B * R * B.transpose) * M.transpose := by
        dsimp [C, B, R]
        rw [putnam_2023_b6_canonical_eq_mul]
      _ = (M * B) * R * (B.transpose * M.transpose) := by
        simp [Matrix.mul_assoc]
      _ = (M * B) * R * (M * B).transpose := by
        rw [Matrix.transpose_mul]
      _ = E * R * E.transpose := by
        rw [putnam_2023_b6_divMu_mul_B]
  have hdet_left : (M * C * M.transpose).det = C.det := by
    rw [Matrix.det_mul, Matrix.det_mul, putnam_2023_b6_divMu_det,
      Matrix.det_transpose, putnam_2023_b6_divMu_det]
    ring
  have hdet_right : (E * R * E.transpose).det =
      (putnam_2023_b6_blockSparse m (putnam_2023_b6_alpha (m + 1))).det := by
    have h := congr_arg Matrix.det (putnam_2023_b6_E_R_E_reindex_blockSparse m)
    rw [Matrix.det_submatrix_equiv_self] at h
    exact h
  calc
    C.det = (M * C * M.transpose).det := hdet_left.symm
    _ = (E * R * E.transpose).det := by rw [htransform]
    _ = (putnam_2023_b6_blockSparse m (putnam_2023_b6_alpha (m + 1))).det := hdet_right

private lemma putnam_2023_b6_canonical_det_closed (m : ℕ) :
    (putnam_2023_b6_canonical (m + 1)).det =
      (-1 : ℤ) ^ (((m + 2) / 2) + 1) *
        (2 * (((m + 2) / 2 : ℕ) : ℤ)) := by
  rw [putnam_2023_b6_canonical_det_blockSparse]
  apply putnam_2023_b6_blockSparse_det
  rw [putnam_2023_b6_alpha_inner_eq_scalar]
  exact putnam_2023_b6_scalar_eval_closed (m + 1) (Nat.succ_pos _)

private lemma putnam_2023_b6_natCeil_half (n : ℕ) :
    ⌈(n / 2 : ℚ)⌉₊ = (n + 1) / 2 := by
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_ceil_eq_ceil]
  · change ⌈((n : ℚ) / (2 : ℕ))⌉ = (↑((n + 1) / 2) : ℤ)
    rw [Rat.ceil_natCast_div_natCast]
    omega
  · positivity

private lemma putnam_2023_b6_inner_tsum_eq_sum_range
    (n a p q : ℕ) (hq : 0 < q) :
    (∑' b : ℕ,
        if ((a : ℤ) * (p : ℤ) + (b : ℤ) * (q : ℤ) = (n : ℤ)) then
          (1 : ℤ)
        else 0) =
      ∑ b ∈ Finset.range (n + 1),
        if ((a : ℤ) * (p : ℤ) + (b : ℤ) * (q : ℤ) = (n : ℤ)) then
          (1 : ℤ)
        else 0 := by
  refine tsum_eq_sum ?_
  intro b hb
  rw [Finset.mem_range] at hb
  rw [if_neg]
  intro heq
  have hnat : a * p + b * q = n := by
    exact_mod_cast heq
  have hbge : n + 1 ≤ b := Nat.le_of_not_gt hb
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt hq
  have hbig : n < a * p + b * q := by
    have hbq : b ≤ b * q := by
      simpa using Nat.mul_le_mul_left b hq1
    nlinarith
  omega

private lemma putnam_2023_b6_double_tsum_eq_sum_range
    (n p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑' a : ℕ, ∑' b : ℕ,
        if ((a : ℤ) * (p : ℤ) + (b : ℤ) * (q : ℤ) = (n : ℤ)) then
          (1 : ℤ)
        else 0) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        if ((a : ℤ) * (p : ℤ) + (b : ℤ) * (q : ℤ) = (n : ℤ)) then
          (1 : ℤ)
        else 0 := by
  rw [tsum_eq_sum]
  · apply Finset.sum_congr rfl
    intro a _ha
    exact putnam_2023_b6_inner_tsum_eq_sum_range n a p q hq
  · intro a ha
    rw [Finset.mem_range] at ha
    have hfun :
        (fun b : ℕ =>
          if ((a : ℤ) * (p : ℤ) + (b : ℤ) * (q : ℤ) = (n : ℤ)) then
            (1 : ℤ)
          else 0) = fun _ => 0 := by
      funext b
      rw [if_neg]
      intro heq
      have hnat : a * p + b * q = n := by
        exact_mod_cast heq
      have hage : n + 1 ≤ a := Nat.le_of_not_gt ha
      have hp1 : 1 ≤ p := Nat.succ_le_of_lt hp
      have hbig : n < a * p + b * q := by
        have hap : a ≤ a * p := by
          simpa using Nat.mul_le_mul_left a hp1
        nlinarith
      omega
    rw [hfun]
    simp

private lemma putnam_2023_b6_finite_count_eq_divisor_sum
    (n p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        if ((a : ℤ) * (p : ℤ) + (b : ℤ) * (q : ℤ) = (n : ℤ)) then
          (1 : ℤ)
        else 0) =
      ∑ x ∈ Finset.range (n + 1), if p ∣ x ∧ q ∣ n - x then (1 : ℤ) else 0 := by
  let f : ℕ × ℕ → ℤ := fun ab =>
    if ((ab.1 : ℤ) * (p : ℤ) + (ab.2 : ℤ) * (q : ℤ) = (n : ℤ)) then
      1
    else 0
  let A : Finset (ℕ × ℕ) :=
    ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
      (fun ab => ((ab.1 : ℤ) * (p : ℤ) + (ab.2 : ℤ) * (q : ℤ) = (n : ℤ)))
  let B : Finset ℕ :=
    (Finset.range (n + 1)).filter (fun x => p ∣ x ∧ q ∣ n - x)
  have hcard : A.card = B.card := by
    refine Finset.card_bij (fun ab _ => ab.1 * p) ?_ ?_ ?_
    · intro ab hab
      rcases ab with ⟨a, b⟩
      rw [Finset.mem_filter] at hab
      rcases hab with ⟨_hprod, heq⟩
      have hnat : a * p + b * q = n := by
        exact_mod_cast heq
      simp [B, Finset.mem_range]
      constructor
      · omega
      · refine ⟨b, ?_⟩
        have hsub : n - a * p = b * q := by
          rw [← hnat]
          exact Nat.add_sub_cancel_left (a * p) (b * q)
        simpa [mul_comm] using hsub
    · intro ab1 hab1 ab2 hab2 hx
      rcases ab1 with ⟨a1, b1⟩
      rcases ab2 with ⟨a2, b2⟩
      change a1 * p = a2 * p at hx
      rw [Finset.mem_filter] at hab1 hab2
      rcases hab1 with ⟨_hprod1, heq1⟩
      rcases hab2 with ⟨_hprod2, heq2⟩
      have hnat1 : a1 * p + b1 * q = n := by
        exact_mod_cast heq1
      have hnat2 : a2 * p + b2 * q = n := by
        exact_mod_cast heq2
      have haeq : a1 = a2 := Nat.mul_right_cancel hp hx
      subst a2
      have hbmul : b1 * q = b2 * q := by
        omega
      have hbeq : b1 = b2 := Nat.mul_right_cancel hq hbmul
      subst b2
      rfl
    · intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨hxrange, hpdiv, hqdiv⟩
      rw [Finset.mem_range] at hxrange
      refine ⟨(x / p, (n - x) / q), ?_, ?_⟩
      · rw [Finset.mem_filter]
        constructor
        · simp [Finset.mem_product, Finset.mem_range]
          constructor
          · exact le_trans (Nat.div_le_self x p) (Nat.le_of_lt_succ hxrange)
          · exact le_trans (Nat.div_le_self (n - x) q) (Nat.sub_le n x)
        · have hxp : x / p * p = x := Nat.div_mul_cancel hpdiv
          have hxq : (n - x) / q * q = n - x := Nat.div_mul_cancel hqdiv
          have hnat : x / p * p + (n - x) / q * q = n := by
            omega
          exact_mod_cast hnat
      · have hxp : x / p * p = x := Nat.div_mul_cancel hpdiv
        simp [hxp]
  have hleft :
      (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        if ((a : ℤ) * (p : ℤ) + (b : ℤ) * (q : ℤ) = (n : ℤ)) then
          (1 : ℤ)
        else 0) = (A.card : ℤ) := by
    change (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
      f (a, b)) = (A.card : ℤ)
    rw [← Finset.sum_product]
    rw [Finset.sum_boole]
    rfl
  have hright :
      (∑ x ∈ Finset.range (n + 1),
        if p ∣ x ∧ q ∣ n - x then (1 : ℤ) else 0) = (B.card : ℤ) := by
    rw [Finset.sum_boole]
  calc
    (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        if ((a : ℤ) * (p : ℤ) + (b : ℤ) * (q : ℤ) = (n : ℤ)) then
          (1 : ℤ)
        else 0) = (A.card : ℤ) := hleft
    _ = (B.card : ℤ) := by exact_mod_cast hcard
    _ = ∑ x ∈ Finset.range (n + 1), if p ∣ x ∧ q ∣ n - x then (1 : ℤ) else 0 :=
      hright.symm

private lemma putnam_2023_b6_count_eq_divisor_sum
    (n p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑' a : ℕ, ∑' b : ℕ,
        if ((a : ℤ) * (p : ℤ) + (b : ℤ) * (q : ℤ) = (n : ℤ)) then
          (1 : ℤ)
        else 0) =
      ∑ x ∈ Finset.range (n + 1), if p ∣ x ∧ q ∣ n - x then (1 : ℤ) else 0 := by
  rw [putnam_2023_b6_double_tsum_eq_sum_range n p q hp hq,
    putnam_2023_b6_finite_count_eq_divisor_sum n p q hp hq]
/--
Let $n$ be a positive integer. For $i$ and $j$ in $\{1,2,\dots,n\}$, let $s(i,j)$ be the number of pairs $(a,b)$ of nonnegative integers satisfying $ai+bj=n$. Let $S$ be the $n$-by-$n$ matrix whose $(i,j)$ entry is $s(i,j)$. For example, when $n=5$, we have $S = \begin{bmatrix}
6 & 3 & 2 & 2 & 2 \\
3 & 0 & 1 & 0 & 1 \\
2 & 1 & 0 & 0 & 1 \\
2 & 0 & 0 & 0 & 1 \\
2 & 1 & 1 & 1 & 2
\end{bmatrix}$. Compute the determinant of $S$.
-/
theorem putnam_2023_b6
(n : ℕ)
(S : Matrix (Fin n) (Fin n) ℤ)
(npos : n > 0)
(hS : ∀ i j : Fin n, S i j = ∑' a : ℕ, ∑' b : ℕ, if a * (i.1 + 1) + b * (j.1 + 1) = (n : ℤ) then 1 else 0)
: S.det = putnam_2023_b6_solution n :=
by
  have hScanon : S = putnam_2023_b6_canonical n := by
    ext i j
    rw [hS i j]
    simpa [putnam_2023_b6_canonical] using
      putnam_2023_b6_count_eq_divisor_sum n (i.1 + 1) (j.1 + 1)
        (Nat.succ_pos _) (Nat.succ_pos _)
  rw [hScanon]
  cases n with
  | zero => omega
  | succ m =>
      rw [putnam_2023_b6_canonical_det_closed]
      unfold putnam_2023_b6_solution
      rw [putnam_2023_b6_natCeil_half (m + 1)]
      ring
