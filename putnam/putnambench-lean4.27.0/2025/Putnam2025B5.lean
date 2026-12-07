import Mathlib

open Finset Polynomial

def modInv (p : ℕ) (k : ℕ) : ℕ := ZMod.val ((k : ZMod p)⁻¹)

def descentCount (p : ℕ) : ℕ :=
  #{k ∈ Finset.Icc 1 (p - 2) | modInv p (k + 1) < modInv p k}

def bigPred (p : ℕ) (m : ℕ) : Prop := p + 1 < m + modInv p m

noncomputable def bigSet (p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (p - 1)).filter (bigPred p)

def halfSet (p : ℕ) : Finset ℕ := Finset.Icc 1 ((p - 1) / 2)

def badPred (p : ℕ) (m : ℕ) : Prop :=
  m + modInv p m = p - 1 ∨
    m + modInv p m = p ∨
      m + modInv p m = p + 1 ∨
        m + modInv p m = p + 2

noncomputable def badHalf (p : ℕ) : Finset ℕ := by
  classical
  exact (halfSet p).filter (badPred p)

noncomputable def goodHalf (p : ℕ) : Finset ℕ := by
  classical
  exact (halfSet p).filter fun m => ¬ badPred p m

noncomputable def pairChoice (p : ℕ) (m : ℕ) : ℕ := by
  classical
  exact if bigPred p m then m else p - m

def descentSet (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (p - 2)).filter fun k => modInv p (k + 1) < modInv p k

def badBelow (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter fun m => m + modInv p m = p - 1

def badEqual (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter fun m => m + modInv p m = p

def badAbove (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter fun m => m + modInv p m = p + 1

def badTop (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter fun m => m + modInv p m = p + 2

lemma zmod_natCast_ne_zero_of_pos_lt {p k : ℕ} [Fact p.Prime]
    (hk0 : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  intro hkz
  rw [CharP.cast_eq_zero_iff (ZMod p) p k] at hkz
  exact Nat.not_dvd_of_pos_of_lt hk0 hkp hkz

lemma modInv_cast_eq_inv (p k : ℕ) [Fact p.Prime] :
    ((modInv p k : ℕ) : ZMod p) = (k : ZMod p)⁻¹ := by
  dsimp [modInv]
  exact ZMod.natCast_zmod_val ((k : ZMod p)⁻¹)

lemma modInv_mul_eq_one {p k : ℕ} [Fact p.Prime]
    (hk0 : 0 < k) (hkp : k < p) :
    (k : ZMod p) * (modInv p k : ZMod p) = 1 := by
  rw [modInv_cast_eq_inv]
  exact mul_inv_cancel₀ (zmod_natCast_ne_zero_of_pos_lt hk0 hkp)

lemma modInv_pos {p k : ℕ} [Fact p.Prime]
    (hk0 : 0 < k) (hkp : k < p) : 0 < modInv p k := by
  rw [Nat.pos_iff_ne_zero]
  intro hzero
  have hmul := modInv_mul_eq_one (p := p) (k := k) hk0 hkp
  rw [hzero, Nat.cast_zero, mul_zero] at hmul
  exact zero_ne_one hmul

lemma modInv_lt {p k : ℕ} [Fact p.Prime] (hp0 : p ≠ 0) : modInv p k < p := by
  dsimp [modInv]
  haveI : NeZero p := ⟨hp0⟩
  exact ZMod.val_lt ((k : ZMod p)⁻¹)

lemma modInv_eq_of_mul_eq_one {p k a : ℕ} [Fact p.Prime]
    (hk0 : 0 < k) (hkp : k < p) (ha_lt : a < p)
    (h : (k : ZMod p) * (a : ZMod p) = 1) : modInv p k = a := by
  have hk_ne := zmod_natCast_ne_zero_of_pos_lt (p := p) hk0 hkp
  have ha_eq : (a : ZMod p) = (k : ZMod p)⁻¹ := by
    calc
      (a : ZMod p) = ((k : ZMod p)⁻¹ * (k : ZMod p)) * (a : ZMod p) := by
        rw [inv_mul_cancel₀ hk_ne]
        simp
      _ = (k : ZMod p)⁻¹ * ((k : ZMod p) * (a : ZMod p)) := by
        rw [mul_assoc]
      _ = (k : ZMod p)⁻¹ := by
        rw [h, mul_one]
  have hval := congrArg ZMod.val ha_eq
  simpa [modInv, ZMod.val_cast_of_lt ha_lt] using hval.symm

lemma modInv_one {p : ℕ} [Fact p.Prime] (hp_gt : 1 < p) : modInv p 1 = 1 := by
  apply modInv_eq_of_mul_eq_one (p := p) (k := 1) (a := 1)
  · norm_num
  · exact hp_gt
  · exact hp_gt
  · simp

lemma zmod_natCast_pred_eq_neg_one {p : ℕ} [Fact p.Prime] (hp_prime : p.Prime) :
    ((p - 1 : ℕ) : ZMod p) = (-1 : ZMod p) := by
  rw [eq_neg_iff_add_eq_zero]
  rw [← Nat.cast_one (R := ZMod p)]
  rw [← Nat.cast_add]
  have hsum : p - 1 + 1 = p := Nat.sub_add_cancel hp_prime.one_lt.le
  rw [hsum, ZMod.natCast_self]

lemma modInv_ne_p_sub_one {p k : ℕ} [Fact p.Prime]
    (hp_prime : p.Prime) (hklt : k < p - 1) :
    modInv p k ≠ p - 1 := by
  intro h
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  have hkltp : k < p := lt_of_lt_of_le hklt (Nat.sub_le p 1)
  have hkinv : (k : ZMod p)⁻¹ = (-1 : ZMod p) := by
    have hcast := modInv_cast_eq_inv (p := p) k
    rw [h] at hcast
    have hpred : ((p - 1 : ℕ) : ZMod p) = (-1 : ZMod p) :=
      zmod_natCast_pred_eq_neg_one (p := p) hp_prime
    simpa [hpred] using hcast.symm
  have hk_eq_neg : (k : ZMod p) = (-1 : ZMod p) := by
    have := congrArg Inv.inv hkinv
    simpa using this
  have hval := congrArg ZMod.val hk_eq_neg
  have hp_pred_lt : p - 1 < p := Nat.sub_one_lt hp0
  have hkval : ZMod.val (k : ZMod p) = k := ZMod.val_cast_of_lt hkltp
  have hnegval : ZMod.val (-1 : ZMod p) = p - 1 := by
    rw [← zmod_natCast_pred_eq_neg_one (p := p) hp_prime]
    exact ZMod.val_cast_of_lt hp_pred_lt
  have : k = p - 1 := by simpa [hkval, hnegval] using hval
  omega

lemma modInv_neg {p m : ℕ} [Fact p.Prime]
    (hp_prime : p.Prime) (hm0 : 0 < m) (hmp : m < p) :
    modInv p (p - m) = p - modInv p m := by
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  have hp_pos : 0 < p := hp_prime.pos
  have hmInv_pos := modInv_pos (p := p) (k := m) hm0 hmp
  have hmInv_lt := modInv_lt (p := p) (k := m) hp0
  have hpm0 : 0 < p - m := Nat.sub_pos_of_lt hmp
  have hpmp : p - m < p := Nat.sub_lt hp_pos hm0
  apply modInv_eq_of_mul_eq_one (p := p) (k := p - m) (a := p - modInv p m) hpm0 hpmp
  · exact Nat.sub_lt hp_pos hmInv_pos
  · have hmul := modInv_mul_eq_one (p := p) (k := m) hm0 hmp
    have hmcast : ((p - m : ℕ) : ZMod p) = -(m : ZMod p) := by
      rw [eq_neg_iff_add_eq_zero]
      rw [← Nat.cast_add]
      have hsum : p - m + m = p := Nat.sub_add_cancel hmp.le
      rw [hsum, ZMod.natCast_self]
    have hIcast : ((p - modInv p m : ℕ) : ZMod p) = -(modInv p m : ZMod p) := by
      rw [eq_neg_iff_add_eq_zero]
      rw [← Nat.cast_add]
      have hsum : p - modInv p m + modInv p m = p := Nat.sub_add_cancel hmInv_lt.le
      rw [hsum, ZMod.natCast_self]
    rw [hmcast, hIcast]
    simpa using congrArg Neg.neg hmul

lemma quadratic_roots_card_le_two {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    ((Finset.univ : Finset (ZMod p)).filter
      (fun x => x ^ 2 + a * x + b = 0)).card ≤ 2 := by
  classical
  let P : (ZMod p)[X] := X ^ 2 + C a * X + C b
  have hP0 : P ≠ 0 := by
    dsimp [P]
    intro h
    have := congrArg (fun q : (ZMod p)[X] => q.coeff 2) h
    simp at this
  have hle : ((Finset.univ : Finset (ZMod p)).filter (fun x => P.eval x = 0)).card ≤
      P.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    rw [Finset.mem_val, Finset.mem_filter] at hx
    exact (Polynomial.mem_roots hP0).mpr (by simpa [Polynomial.IsRoot.def] using hx.2)
  have hdeg : P.natDegree ≤ 2 := by
    dsimp [P]
    have hcaX : (C a * X : (ZMod p)[X]).natDegree ≤ 1 := by
      calc
        (C a * X : (ZMod p)[X]).natDegree ≤
            (C a : (ZMod p)[X]).natDegree + (X : (ZMod p)[X]).natDegree := natDegree_mul_le
        _ = 1 := by simp [natDegree_C, natDegree_X]
    have hleft : (X ^ 2 + C a * X : (ZMod p)[X]).natDegree ≤ 2 := by
      calc
        (X ^ 2 + C a * X : (ZMod p)[X]).natDegree
            ≤ max (X ^ 2 : (ZMod p)[X]).natDegree (C a * X : (ZMod p)[X]).natDegree :=
              natDegree_add_le _ _
        _ ≤ 2 := by
          rw [natDegree_X_pow]
          exact max_le (by norm_num) (le_trans hcaX (by norm_num))
    calc
      (X ^ 2 + C a * X + C b : (ZMod p)[X]).natDegree
          ≤ max (X ^ 2 + C a * X : (ZMod p)[X]).natDegree (C b : (ZMod p)[X]).natDegree :=
            natDegree_add_le _ _
      _ ≤ 2 := by
        rw [natDegree_C]
        exact max_le hleft (by norm_num)
  simpa [P, eval_add, eval_mul, eval_pow] using le_trans hle hdeg

lemma card_nat_roots_quadratic_le_two {p : ℕ} [Fact p.Prime]
    (S : Finset ℕ) (a b : ZMod p)
    (hSlt : ∀ m ∈ S, m < p)
    (hroot : ∀ m ∈ S, (m : ZMod p) ^ 2 + a * (m : ZMod p) + b = 0) :
    S.card ≤ 2 := by
  classical
  let f : ℕ → ZMod p := fun m => (m : ZMod p)
  have hinj : Set.InjOn f ↑S := by
    intro x hx y hy hxy
    have hxlt := hSlt x hx
    have hylt := hSlt y hy
    have hval := congrArg ZMod.val hxy
    simpa [f, ZMod.val_cast_of_lt hxlt, ZMod.val_cast_of_lt hylt] using hval
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset (ZMod p)).filter
          (fun x => x ^ 2 + a * x + b = 0)).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨m, hmS, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot m hmS⟩
    _ ≤ 2 := quadratic_roots_card_le_two (p := p) a b

lemma badBelow_card_le_two {p : ℕ} [Fact p.Prime] (hp_prime : p.Prime) :
    (badBelow p).card ≤ 2 := by
  apply card_nat_roots_quadratic_le_two (p := p) (S := badBelow p) (a := 1) (b := 1)
  · intro m hm
    simp [badBelow] at hm
    exact lt_of_le_of_lt hm.1.2 (Nat.sub_one_lt hp_prime.ne_zero)
  · intro m hm
    simp [badBelow] at hm
    have hm0 : 0 < m := hm.1.1
    have hmp : m < p := lt_of_le_of_lt hm.1.2 (Nat.sub_one_lt hp_prime.ne_zero)
    have hmul := modInv_mul_eq_one (p := p) (k := m) hm0 hmp
    have hsumz : (m : ZMod p) + (modInv p m : ZMod p) = (-1 : ZMod p) := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hm.2
      simpa [Nat.cast_add, zmod_natCast_pred_eq_neg_one (p := p) hp_prime] using hcast
    have hmulsum :
        (m : ZMod p) * ((m : ZMod p) + (modInv p m : ZMod p)) =
          (m : ZMod p) * (-1 : ZMod p) := by
      rw [hsumz]
    rw [mul_add, hmul] at hmulsum
    linear_combination hmulsum

lemma badEqual_card_le_two {p : ℕ} [Fact p.Prime] (hp_prime : p.Prime) :
    (badEqual p).card ≤ 2 := by
  apply card_nat_roots_quadratic_le_two (p := p) (S := badEqual p) (a := 0) (b := 1)
  · intro m hm
    simp [badEqual] at hm
    exact lt_of_le_of_lt hm.1.2 (Nat.sub_one_lt hp_prime.ne_zero)
  · intro m hm
    simp [badEqual] at hm
    have hm0 : 0 < m := hm.1.1
    have hmp : m < p := lt_of_le_of_lt hm.1.2 (Nat.sub_one_lt hp_prime.ne_zero)
    have hmul := modInv_mul_eq_one (p := p) (k := m) hm0 hmp
    have hsumz : (m : ZMod p) + (modInv p m : ZMod p) = (0 : ZMod p) := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hm.2
      simpa [Nat.cast_add, ZMod.natCast_self] using hcast
    have hmulsum :
        (m : ZMod p) * ((m : ZMod p) + (modInv p m : ZMod p)) =
          (m : ZMod p) * (0 : ZMod p) := by
      rw [hsumz]
    rw [mul_add, hmul] at hmulsum
    linear_combination hmulsum

lemma badAbove_card_le_two {p : ℕ} [Fact p.Prime] (hp_prime : p.Prime) :
    (badAbove p).card ≤ 2 := by
  apply card_nat_roots_quadratic_le_two (p := p) (S := badAbove p) (a := -1) (b := 1)
  · intro m hm
    simp [badAbove] at hm
    exact lt_of_le_of_lt hm.1.2 (Nat.sub_one_lt hp_prime.ne_zero)
  · intro m hm
    simp [badAbove] at hm
    have hm0 : 0 < m := hm.1.1
    have hmp : m < p := lt_of_le_of_lt hm.1.2 (Nat.sub_one_lt hp_prime.ne_zero)
    have hmul := modInv_mul_eq_one (p := p) (k := m) hm0 hmp
    have hsumz : (m : ZMod p) + (modInv p m : ZMod p) = (1 : ZMod p) := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hm.2
      have hpcast : ((p + 1 : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [Nat.cast_add, ZMod.natCast_self]
        simp
      simpa [Nat.cast_add, hpcast] using hcast
    have hmulsum :
        (m : ZMod p) * ((m : ZMod p) + (modInv p m : ZMod p)) =
          (m : ZMod p) * (1 : ZMod p) := by
      rw [hsumz]
    rw [mul_add, hmul] at hmulsum
    linear_combination hmulsum

lemma badTop_card_le_two {p : ℕ} [Fact p.Prime] (hp_prime : p.Prime) :
    (badTop p).card ≤ 2 := by
  apply card_nat_roots_quadratic_le_two (p := p) (S := badTop p) (a := -2) (b := 1)
  · intro m hm
    simp [badTop] at hm
    exact lt_of_le_of_lt hm.1.2 (Nat.sub_one_lt hp_prime.ne_zero)
  · intro m hm
    simp [badTop] at hm
    have hm0 : 0 < m := hm.1.1
    have hmp : m < p := lt_of_le_of_lt hm.1.2 (Nat.sub_one_lt hp_prime.ne_zero)
    have hmul := modInv_mul_eq_one (p := p) (k := m) hm0 hmp
    have hsumz : (m : ZMod p) + (modInv p m : ZMod p) = (2 : ZMod p) := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hm.2
      have hpcast : ((p + 2 : ℕ) : ZMod p) = (2 : ZMod p) := by
        rw [Nat.cast_add, ZMod.natCast_self]
        simp
      simpa [Nat.cast_add, hpcast] using hcast
    have hmulsum :
        (m : ZMod p) * ((m : ZMod p) + (modInv p m : ZMod p)) =
          (m : ZMod p) * (2 : ZMod p) := by
      rw [hsumz]
    rw [mul_add, hmul] at hmulsum
    linear_combination hmulsum

lemma badHalf_card_le_eight {p : ℕ} [Fact p.Prime]
    (hp_prime : p.Prime) : (badHalf p).card ≤ 8 := by
  have hsub : badHalf p ⊆ badBelow p ∪ badEqual p ∪ badAbove p ∪ badTop p := by
    intro m hm
    simp [badHalf, halfSet, badPred] at hm
    rcases hm with ⟨hmHalf, hbad⟩
    have hmAll : m ∈ Finset.Icc 1 (p - 1) := by
      simp at hmHalf ⊢
      omega
    rcases hbad with h | h | h | h
    · simp [badBelow, badEqual, badAbove, badTop, hmAll, h]
    · simp [badBelow, badEqual, badAbove, badTop, hmAll, h]
    · simp [badBelow, badEqual, badAbove, badTop, hmAll, h]
    · simp [badBelow, badEqual, badAbove, badTop, hmAll, h]
  have h12 := Finset.card_union_le (badBelow p) (badEqual p)
  have h123 := Finset.card_union_le (badBelow p ∪ badEqual p) (badAbove p)
  have h1234 := Finset.card_union_le (badBelow p ∪ badEqual p ∪ badAbove p) (badTop p)
  have h1 := badBelow_card_le_two (p := p) hp_prime
  have h2 := badEqual_card_le_two (p := p) hp_prime
  have h3 := badAbove_card_le_two (p := p) hp_prime
  have h4 := badTop_card_le_two (p := p) hp_prime
  calc
    (badHalf p).card ≤ (badBelow p ∪ badEqual p ∪ badAbove p ∪ badTop p).card :=
      Finset.card_le_card hsub
    _ ≤ (badBelow p ∪ badEqual p ∪ badAbove p).card + (badTop p).card := h1234
    _ ≤ ((badBelow p ∪ badEqual p).card + (badAbove p).card) + (badTop p).card := by
      exact Nat.add_le_add_right h123 (badTop p).card
    _ ≤ (((badBelow p).card + (badEqual p).card) + (badAbove p).card) + (badTop p).card := by
      exact Nat.add_le_add_right (Nat.add_le_add_right h12 (badAbove p).card) (badTop p).card
    _ ≤ 8 := by omega

lemma pairChoice_mem_bigSet {p m : ℕ} [Fact p.Prime]
    (hp_prime : p.Prime) (hp_large : 31 ≤ p) (hm : m ∈ goodHalf p) :
    pairChoice p m ∈ bigSet p := by
  simp [goodHalf, halfSet] at hm
  rcases hm with ⟨hmHalf, hmNotBad⟩
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  have hm0 : 0 < m := by omega
  have hmp : m < p := by omega
  by_cases hbig : bigPred p m
  · have hmAll : m ∈ Finset.Icc 1 (p - 1) := by
      simp
      omega
    simp [pairChoice, bigSet, hbig, hmAll]
  · have hmInv_pos := modInv_pos (p := p) (k := m) hm0 hmp
    have hmInv_lt := modInv_lt (p := p) (k := m) hp0
    have hne1 : m + modInv p m ≠ p - 1 := by
      intro h
      exact hmNotBad (Or.inl h)
    have hne2 : m + modInv p m ≠ p := by
      intro h
      exact hmNotBad (Or.inr (Or.inl h))
    have hne3 : m + modInv p m ≠ p + 1 := by
      intro h
      exact hmNotBad (Or.inr (Or.inr (Or.inl h)))
    have hne4 : m + modInv p m ≠ p + 2 := by
      intro h
      exact hmNotBad (Or.inr (Or.inr (Or.inr h)))
    have hsum_lt : m + modInv p m < p - 1 := by
      have hle : m + modInv p m ≤ p + 1 := Nat.le_of_not_gt hbig
      omega
    have hneg := modInv_neg (p := p) (m := m) hp_prime hm0 hmp
    have hchoice_range : p - m ∈ Finset.Icc 1 (p - 1) := by
      simp
      omega
    have hchoice_big : bigPred p (p - m) := by
      dsimp [bigPred]
      rw [hneg]
      have hpm_add : p - m + m = p := Nat.sub_add_cancel hmp.le
      have hpI_add : p - modInv p m + modInv p m = p := Nat.sub_add_cancel hmInv_lt.le
      omega
    simp [pairChoice, bigSet, hbig, hchoice_range, hchoice_big]

lemma pairChoice_inj_on_goodHalf {p : ℕ} (hp_large : 31 ≤ p) :
    Set.InjOn (pairChoice p) ↑(goodHalf p) := by
  intro m hm n hn hmn
  simp [goodHalf, halfSet] at hm hn
  rcases hm with ⟨hmHalf, _⟩
  rcases hn with ⟨hnHalf, _⟩
  by_cases hmBig : bigPred p m <;> by_cases hnBig : bigPred p n
  · simpa [pairChoice, hmBig, hnBig] using hmn
  · simp [pairChoice, hmBig, hnBig] at hmn
    omega
  · simp [pairChoice, hmBig, hnBig] at hmn
    omega
  · simp [pairChoice, hmBig, hnBig] at hmn
    omega

lemma bigSet_card_lower {p : ℕ} [Fact p.Prime]
    (hp_prime : p.Prime) (hp_large : 31 ≤ p) :
    (p - 1) / 2 - 8 ≤ (bigSet p).card := by
  classical
  have hGood_le_big : (goodHalf p).card ≤ (bigSet p).card := by
    calc
      (goodHalf p).card = ((goodHalf p).image (pairChoice p)).card :=
        (Finset.card_image_of_injOn (pairChoice_inj_on_goodHalf (p := p) hp_large)).symm
      _ ≤ (bigSet p).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨m, hm, rfl⟩
        exact pairChoice_mem_bigSet (p := p) hp_prime hp_large hm
  have hpartition :
      (badHalf p).card + (goodHalf p).card = (halfSet p).card := by
    simpa [badHalf, goodHalf] using
      (Finset.card_filter_add_card_filter_not (badPred p) (s := halfSet p))
  have hgood_eq : (goodHalf p).card = (halfSet p).card - (badHalf p).card := by
    have hsum : (goodHalf p).card + (badHalf p).card = (halfSet p).card := by
      simpa [Nat.add_comm] using hpartition
    exact Nat.eq_sub_of_add_eq hsum
  have hHalf_card : (halfSet p).card = (p - 1) / 2 := by
    simp [halfSet, Nat.card_Icc]
  have hbad := badHalf_card_le_eight (p := p) hp_prime
  calc
    (p - 1) / 2 - 8 = (halfSet p).card - 8 := by rw [hHalf_card]
    _ ≤ (halfSet p).card - (badHalf p).card := Nat.sub_le_sub_left hbad (halfSet p).card
    _ = (goodHalf p).card := hgood_eq.symm
    _ ≤ (bigSet p).card := hGood_le_big

lemma natCast_sub_one_eq_sub_one {p : ℕ} (hp : 1 ≤ p) :
    ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
  rw [Nat.cast_sub hp]
  norm_num

lemma rational_bound_of_count {p d : ℕ}
    (hp_large : 31 ≤ p) (hodd : p % 2 = 1) (hD : (p - 1) / 2 - 8 ≤ d) :
    (p : ℚ) / 4 - 1 < (d : ℚ) := by
  have htwice : 2 * ((p - 1) / 2) = p - 1 := by omega
  have htwiceQ' : (2 : ℚ) * (((p - 1) / 2 : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) := by
    exact_mod_cast htwice
  have hpminusQ : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 :=
    natCast_sub_one_eq_sub_one (p := p) (by omega)
  have htwiceQ : (2 : ℚ) * (((p - 1) / 2 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [htwiceQ', hpminusQ]
  have hsub : 8 ≤ (p - 1) / 2 := by omega
  have hcast : (((p - 1) / 2 - 8 : ℕ) : ℚ) ≤ d := by
    rw [Nat.cast_sub hsub]
    exact_mod_cast hD
  have hbase : (p : ℚ) / 4 - 1 < (((p - 1) / 2 - 8 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hsub]
    have hpQ : (31 : ℚ) ≤ p := by exact_mod_cast hp_large
    nlinarith
  exact lt_of_lt_of_le hbase hcast

lemma bigSet_le_descentCount {p : ℕ} [Fact p.Prime]
    (hp_prime : p.Prime) : (bigSet p).card ≤ descentCount p := by
  classical
  let f : ℕ → ℕ := fun m => modInv p (m - 1)
  have hmap : ∀ m ∈ bigSet p, f m ∈ descentSet p := by
    intro m hm
    simp [bigSet, bigPred] at hm
    rcases hm with ⟨hmRange, hbig⟩
    have hp0 : p ≠ 0 := hp_prime.ne_zero
    have hm_ge_two : 2 ≤ m := by
      by_contra hlt
      have hm_eq : m = 1 := by omega
      subst m
      rw [modInv_one (p := p) hp_prime.one_lt] at hbig
      omega
    have hm0 : 0 < m := by omega
    have hmp : m < p := by omega
    have hm1_pos : 0 < m - 1 := by omega
    have hm1_lt_p : m - 1 < p := by omega
    have hm1_lt_pred : m - 1 < p - 1 := by omega
    have hk_pos : 0 < f m := modInv_pos (p := p) (k := m - 1) hm1_pos hm1_lt_p
    have hk_lt_p : f m < p := modInv_lt (p := p) (k := m - 1) hp0
    have hk_ne_pred : f m ≠ p - 1 := modInv_ne_p_sub_one (p := p) hp_prime hm1_lt_pred
    have hk_lt_pred : f m < p - 1 := by omega
    have hk_mem : f m ∈ Finset.Icc 1 (p - 2) := by
      simp
      omega
    have hInv_k : modInv p (f m) = m - 1 := by
      apply modInv_eq_of_mul_eq_one (p := p) (k := f m) (a := m - 1) hk_pos hk_lt_p hm1_lt_p
      have hmul := modInv_mul_eq_one (p := p) (k := m - 1) hm1_pos hm1_lt_p
      simpa [f, mul_comm] using hmul
    have hmcast_sub_one : ((m - 1 : ℕ) : ZMod p) = (m : ZMod p) - 1 := by
      rw [eq_sub_iff_add_eq]
      rw [← Nat.cast_one (R := ZMod p)]
      rw [← Nat.cast_add]
      have hsum : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      rw [hsum]
    have hmInv_lt_main := modInv_lt (p := p) (k := m) hp0
    have htarget_cast :
        ((p + 1 - modInv p m : ℕ) : ZMod p) =
          (1 : ZMod p) - (modInv p m : ZMod p) := by
      rw [eq_sub_iff_add_eq]
      rw [← Nat.cast_add]
      have hsum : p + 1 - modInv p m + modInv p m = p + 1 := by
        exact Nat.sub_add_cancel (by omega)
      rw [hsum, Nat.cast_add, ZMod.natCast_self]
      simp
    have htarget_lt : p + 1 - modInv p m < p := by
      omega
    have hprod :
        ((f m + 1 : ℕ) : ZMod p) * ((p + 1 - modInv p m : ℕ) : ZMod p) = 1 := by
      have hm_ne : (m : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_pos_lt hm0 hmp
      have hm1_ne : (m : ZMod p) - 1 ≠ 0 := by
        rw [← hmcast_sub_one]
        exact zmod_natCast_ne_zero_of_pos_lt hm1_pos hm1_lt_p
      rw [Nat.cast_add, Nat.cast_one, htarget_cast]
      rw [show ((f m : ℕ) : ZMod p) = ((m - 1 : ℕ) : ZMod p)⁻¹ by
        simpa [f] using modInv_cast_eq_inv (p := p) (m - 1)]
      rw [hmcast_sub_one, modInv_cast_eq_inv]
      field_simp [hm_ne, hm1_ne]
      ring
    have hInv_succ : modInv p (f m + 1) = p + 1 - modInv p m := by
      apply modInv_eq_of_mul_eq_one (p := p) (k := f m + 1)
          (a := p + 1 - modInv p m) (by omega) (by omega) htarget_lt
      exact hprod
    have hsum_ne_top : m + modInv p m ≠ p + 2 := by
      intro htop
      have hmul := modInv_mul_eq_one (p := p) (k := m) hm0 hmp
      have hsumz : (m : ZMod p) + (modInv p m : ZMod p) = (2 : ZMod p) := by
        have hcast := congrArg (fun n : ℕ => (n : ZMod p)) htop
        have hpcast : ((p + 2 : ℕ) : ZMod p) = (2 : ZMod p) := by
          rw [Nat.cast_add, ZMod.natCast_self]
          simp
        simpa [Nat.cast_add, hpcast] using hcast
      have hmulsum :
          (m : ZMod p) * ((m : ZMod p) + (modInv p m : ZMod p)) =
            (m : ZMod p) * (2 : ZMod p) := by
        rw [hsumz]
      rw [mul_add, hmul] at hmulsum
      have hquad : (m : ZMod p) ^ 2 + (-2) * (m : ZMod p) + 1 = 0 := by
        linear_combination hmulsum
      have hm_one_z : (m : ZMod p) = 1 := by
        have hsq : ((m : ZMod p) - 1) ^ 2 = 0 := by
          linear_combination hquad
        have hx : (m : ZMod p) - 1 = 0 := sq_eq_zero_iff.mp hsq
        linear_combination hx
      have hm_eq_one : m = 1 := by
        have hval := congrArg ZMod.val hm_one_z
        have hmval : ZMod.val (m : ZMod p) = m := ZMod.val_cast_of_lt hmp
        have h1val : ZMod.val (1 : ZMod p) = 1 := by
          simpa using ZMod.val_one p
        simpa [hmval, h1val] using hval
      omega
    have hdesc : modInv p (f m + 1) < modInv p (f m) := by
      rw [hInv_succ, hInv_k]
      omega
    simp [descentSet, hk_mem, hdesc]
  have hinj : Set.InjOn f ↑(bigSet p) := by
    intro m hm n hn hmn
    simp [bigSet] at hm hn
    have hmRange := hm.1
    have hnRange := hn.1
    simp at hmRange hnRange
    have hm_ge_two : 2 ≤ m := by
      by_contra hlt
      have hm_eq : m = 1 := by omega
      subst m
      dsimp [bigPred] at hm
      rw [modInv_one (p := p) hp_prime.one_lt] at hm
      omega
    have hn_ge_two : 2 ≤ n := by
      by_contra hlt
      have hn_eq : n = 1 := by omega
      subst n
      dsimp [bigPred] at hn
      rw [modInv_one (p := p) hp_prime.one_lt] at hn
      omega
    have hm1_pos : 0 < m - 1 := by omega
    have hn1_pos : 0 < n - 1 := by omega
    have hm1_lt : m - 1 < p := by omega
    have hn1_lt : n - 1 < p := by omega
    have hcast_m := modInv_cast_eq_inv (p := p) (m - 1)
    have hcast_n := modInv_cast_eq_inv (p := p) (n - 1)
    have hinv_eq : ((m - 1 : ℕ) : ZMod p)⁻¹ = ((n - 1 : ℕ) : ZMod p)⁻¹ := by
      rw [← hcast_m, ← hcast_n]
      exact congrArg (fun x : ℕ => (x : ZMod p)) hmn
    have hbase_eq : ((m - 1 : ℕ) : ZMod p) = ((n - 1 : ℕ) : ZMod p) := by
      exact inv_injective hinv_eq
    have hval := congrArg ZMod.val hbase_eq
    have hm1_val : ZMod.val ((m - 1 : ℕ) : ZMod p) = m - 1 := ZMod.val_cast_of_lt hm1_lt
    have hn1_val : ZMod.val ((n - 1 : ℕ) : ZMod p) = n - 1 := ZMod.val_cast_of_lt hn1_lt
    have : m - 1 = n - 1 := by simpa [hm1_val, hn1_val] using hval
    omega
  calc
    (bigSet p).card = ((bigSet p).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (descentSet p).card := by
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨m, hm, rfl⟩
      exact hmap m hm
    _ = descentCount p := by
      simp [descentSet, descentCount]

/--
Let $p$ be a prime number greater than 3. For each $k \in \{1, \ldots, p-1\}$,
let $I(k) \in \{1, 2, \ldots, p-1\}$ be such that $k \cdot I(k) \equiv 1 \pmod{p}$.
Prove that the number of integers $k \in \{1, \ldots, p-2\}$ such that
$I(k+1) < I(k)$ is greater than $p/4 - 1$.
-/
theorem putnam_2025_b5
    (p : ℕ)
    (hp_prime : p.Prime)
    (hp_gt : 3 < p) :
    (p : ℚ) / 4 - 1 < descentCount p := by
  classical
  by_cases hp_large : 31 ≤ p
  · haveI : Fact p.Prime := ⟨hp_prime⟩
    have hodd : p % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with htwo | hodd
      · omega
      · exact hodd
    have hcount : (p - 1) / 2 - 8 ≤ descentCount p := by
      exact (bigSet_card_lower (p := p) hp_prime hp_large).trans
        (bigSet_le_descentCount (p := p) hp_prime)
    exact rational_bound_of_count hp_large hodd hcount
  · have hp_lt : p < 31 := by omega
    interval_cases p <;> first | contradiction | native_decide
