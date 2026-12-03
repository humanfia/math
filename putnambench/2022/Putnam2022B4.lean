import Mathlib

open Polynomial

-- Note: uses (ℕ → ℝ) instead of (Fin n → ℝ)
abbrev putnam_2022_b4_solution : Set ℕ := {n : ℕ | 3 ∣ n ∧ n ≥ 9}
-- {n : ℕ | 3 ∣ n ∧ n ≥ 9}

private def DyadicRep (q : ℚ) (r : ZMod 3) : Prop :=
  ∃ z : ℤ, ∃ k : ℕ,
    q * ((2 : ℚ) ^ k) = (z : ℚ) ∧
      r * ((2 : ZMod 3) ^ k) = (z : ZMod 3)

private lemma dyadic_zero : DyadicRep 0 0 := by
  refine ⟨0, 0, ?_, ?_⟩ <;> norm_num

private lemma dyadic_one : DyadicRep 1 1 := by
  refine ⟨1, 0, ?_, ?_⟩ <;> norm_num

private lemma dyadic_zero_res {r : ZMod 3} (h : DyadicRep 0 r) : r = 0 := by
  rcases h with ⟨z, k, hq, hr⟩
  have hzq : (z : ℚ) = 0 := by simpa using hq.symm
  have hz : z = 0 := by exact_mod_cast hzq
  subst z
  have hpow : ((2 : ZMod 3) ^ k) ≠ 0 := by
    exact pow_ne_zero _ (by decide)
  exact mul_right_cancel₀ hpow (by simpa using hr)

private lemma dyadic_add {a b : ℚ} {ra rb : ZMod 3}
    (ha : DyadicRep a ra) (hb : DyadicRep b rb) :
    DyadicRep (a + b) (ra + rb) := by
  rcases ha with ⟨za, ka, haq, har⟩
  rcases hb with ⟨zb, kb, hbq, hbr⟩
  refine ⟨za * (2 : ℤ) ^ kb + zb * (2 : ℤ) ^ ka, ka + kb, ?_, ?_⟩
  · rw [pow_add]
    calc
      (a + b) * ((2 : ℚ) ^ ka * 2 ^ kb)
          = a * 2 ^ ka * 2 ^ kb + b * 2 ^ kb * 2 ^ ka := by ring
      _ = (za : ℚ) * 2 ^ kb + (zb : ℚ) * 2 ^ ka := by rw [haq, hbq]
      _ = ↑(za * (2 : ℤ) ^ kb + zb * (2 : ℤ) ^ ka) := by norm_num
  · rw [pow_add]
    calc
      (ra + rb) * ((2 : ZMod 3) ^ ka * 2 ^ kb)
          = ra * 2 ^ ka * 2 ^ kb + rb * 2 ^ kb * 2 ^ ka := by ring
      _ = (za : ZMod 3) * 2 ^ kb + (zb : ZMod 3) * 2 ^ ka := by rw [har, hbr]
      _ = ↑(za * (2 : ℤ) ^ kb + zb * (2 : ℤ) ^ ka) := by norm_num

private lemma dyadic_neg {a : ℚ} {ra : ZMod 3}
    (ha : DyadicRep a ra) : DyadicRep (-a) (-ra) := by
  rcases ha with ⟨z, k, hq, hr⟩
  refine ⟨-z, k, ?_, ?_⟩
  · rw [neg_mul, hq]
    norm_num
  · rw [neg_mul, hr]
    norm_num

private lemma dyadic_mul_int (m : ℤ) {a : ℚ} {ra : ZMod 3}
    (ha : DyadicRep a ra) : DyadicRep ((m : ℚ) * a) ((m : ZMod 3) * ra) := by
  rcases ha with ⟨z, k, hq, hr⟩
  refine ⟨m * z, k, ?_, ?_⟩
  · calc
      ((m : ℚ) * a) * 2 ^ k = (m : ℚ) * (a * 2 ^ k) := by ring
      _ = (m : ℚ) * (z : ℚ) := by rw [hq]
      _ = ↑(m * z) := by norm_num
  · calc
      ((m : ZMod 3) * ra) * 2 ^ k = (m : ZMod 3) * (ra * 2 ^ k) := by ring
      _ = (m : ZMod 3) * (z : ZMod 3) := by rw [hr]
      _ = ↑(m * z) := by norm_num

private lemma dyadic_half {a : ℚ} {ra : ZMod 3}
    (ha : DyadicRep a ra) : DyadicRep (a / 2) (ra / 2) := by
  rcases ha with ⟨z, k, hq, hr⟩
  refine ⟨z, k + 1, ?_, ?_⟩
  · rw [pow_succ]
    calc
      (a / 2) * ((2 : ℚ) ^ k * 2) = a * 2 ^ k := by ring
      _ = z := hq
  · rw [pow_succ]
    calc
      (ra / 2) * ((2 : ZMod 3) ^ k * 2) = ra * 2 ^ k := by
        rw [div_eq_mul_inv]
        have h2 : ((2 : ZMod 3)⁻¹) * 2 = 1 := by
          rw [show ((2 : ZMod 3)⁻¹) = 2 by decide]
          native_decide
        calc
          (ra * 2⁻¹) * (2 ^ k * 2) = ra * 2 ^ k * (2⁻¹ * 2) := by ring
          _ = ra * 2 ^ k := by rw [h2]; ring
      _ = z := hr

private lemma dyadic_sub {a b : ℚ} {ra rb : ZMod 3}
    (ha : DyadicRep a ra) (hb : DyadicRep b rb) :
    DyadicRep (a - b) (ra - rb) := by
  simpa [sub_eq_add_neg] using dyadic_add ha (dyadic_neg hb)

private lemma dyadic_two_mul_sub {a b : ℚ} {ra rb : ZMod 3}
    (ha : DyadicRep a ra) (hb : DyadicRep b rb) :
    DyadicRep (2 * b - a) (2 * rb - ra) := by
  exact dyadic_sub (dyadic_mul_int 2 hb) ha

private lemma dyadic_two_mul_sub_left {a b : ℚ} {ra rb : ZMod 3}
    (ha : DyadicRep a ra) (hb : DyadicRep b rb) :
    DyadicRep (2 * a - b) (2 * ra - rb) := by
  exact dyadic_sub (dyadic_mul_int 2 ha) hb

private lemma dyadic_avg {a b : ℚ} {ra rb : ZMod 3}
    (ha : DyadicRep a ra) (hb : DyadicRep b rb) :
    DyadicRep ((a + b) / 2) ((ra + rb) / 2) := by
  exact dyadic_half (dyadic_add ha hb)

private lemma zmod_step₁ (i : ZMod 3) : 2 * (i + 1) - i = i + 2 := by
  ring

private lemma zmod_step₂ (i : ZMod 3) : 2 * i - (i + 1) = i + 2 := by
  fin_cases i <;> native_decide

private lemma zmod_step₃ (i : ZMod 3) : (i + (i + 1)) / 2 = i + 2 := by
  fin_cases i <;> native_decide

private lemma ap3_cases (a b c : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ o0 o1 o2 : ℝ,
      (o0 < o1 ∧ o1 < o2 ∧ ({o0, o1, o2} : Set ℝ) = {a, b, c}) →
        o1 - o0 = o2 - o1) :
    c = 2 * b - a ∨ c = 2 * a - b ∨ c = (a + b) / 2 := by
  rcases lt_or_gt_of_ne hab with hablt | hbalt
  · rcases lt_or_gt_of_ne hbc with hbclt | hcb
    · left
      have hg := h a b c ⟨hablt, hbclt, rfl⟩
      linarith
    · rcases lt_or_gt_of_ne hac with haclt | hca
      · right; right
        have hset : ({a, c, b} : Set ℝ) = {a, b, c} := by
          ext y
          simp
          tauto
        have hg := h a c b ⟨haclt, hcb, hset⟩
        linarith
      · right; left
        have hset : ({c, a, b} : Set ℝ) = {a, b, c} := by
          ext y
          simp
          tauto
        have hg := h c a b ⟨hca, hablt, hset⟩
        linarith
  · rcases lt_or_gt_of_ne hac with haclt | hca
    · right; left
      have hset : ({b, a, c} : Set ℝ) = {a, b, c} := by
        ext y
        simp
        tauto
      have hg := h b a c ⟨hbalt, haclt, hset⟩
      linarith
    · rcases lt_or_gt_of_ne hbc with hbclt | hcb
      · right; right
        have hset : ({b, c, a} : Set ℝ) = {a, b, c} := by
          ext y
          simp
          tauto
        have hg := h b c a ⟨hbclt, hca, hset⟩
        linarith
      · left
        have hset : ({c, b, a} : Set ℝ) = {a, b, c} := by
          ext y
          simp
          tauto
        have hg := h c b a ⟨hcb, hbalt, hset⟩
        linarith

private lemma ordered_ap_of_relation (a b c : ℝ)
    (hrel : c = 2 * b - a ∨ c = 2 * a - b ∨ c = (a + b) / 2) :
    ∀ o0 o1 o2 : ℝ,
      (o0 < o1 ∧ o1 < o2 ∧ ({o0, o1, o2} : Set ℝ) = {a, b, c}) →
        o1 - o0 = o2 - o1 := by
  intro o0 o1 o2 h
  rcases h with ⟨h01, h12, hset⟩
  have ho0 : o0 = a ∨ o0 = b ∨ o0 = c := by
    have : o0 ∈ ({a, b, c} : Set ℝ) := by
      rw [← hset]
      simp
    simpa using this
  have ho1 : o1 = a ∨ o1 = b ∨ o1 = c := by
    have : o1 ∈ ({a, b, c} : Set ℝ) := by
      rw [← hset]
      simp
    simpa using this
  have ho2 : o2 = a ∨ o2 = b ∨ o2 = c := by
    have : o2 ∈ ({a, b, c} : Set ℝ) := by
      rw [← hset]
      simp
    simpa using this
  rcases hrel with hrel | hrel | hrel <;>
    rcases ho0 with rfl | rfl | rfl <;>
    rcases ho1 with rfl | rfl | rfl <;>
    rcases ho2 with rfl | rfl | rfl <;> linarith

private lemma nplus_one_mod (n : ℕ) (hn : n ≥ 4) : (n + 1) % n = 1 := by
  rw [Nat.add_mod, Nat.mod_self]
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  simp [h1]

private lemma mod_succ_ne_self {n m : ℕ} (hn : n ≥ 4) (hm : m < n) :
    m % n ≠ (m + 1) % n := by
  rw [Nat.mod_eq_of_lt hm]
  by_cases h : m + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have hm1 : m + 1 = n := by omega
    rw [hm1, Nat.mod_self]
    omega

private lemma mod_add_two_ne_self {n m : ℕ} (hn : n ≥ 4) (hm : m < n) :
    m % n ≠ (m + 2) % n := by
  rw [Nat.mod_eq_of_lt hm]
  by_cases hlt : m + 2 < n
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hcases : m + 2 = n ∨ m + 2 = n + 1 := by omega
    rcases hcases with heq | heq
    · rw [heq, Nat.mod_self]
      omega
    · rw [heq, nplus_one_mod n hn]
      omega

private lemma mod_succ_ne_add_two {n m : ℕ} (hn : n ≥ 4) (hm : m < n) :
    (m + 1) % n ≠ (m + 2) % n := by
  by_cases h1 : m + 1 < n
  · rw [Nat.mod_eq_of_lt h1]
    by_cases h2 : m + 2 < n
    · rw [Nat.mod_eq_of_lt h2]
      omega
    · have hcases : m + 2 = n ∨ m + 2 = n + 1 := by omega
      rcases hcases with heq | heq
      · rw [heq, Nat.mod_self]
        omega
      · rw [heq, nplus_one_mod n hn]
        omega
  · have hm1 : m + 1 = n := by omega
    rw [hm1, Nat.mod_self]
    have hmod : (m + 2) % n = 1 := by
      have heq : m + 2 = n + 1 := by omega
      rw [heq, nplus_one_mod n hn]
    rw [hmod]
    omega

private lemma coeffs_of_rel (n : ℕ) (y : ℕ → ℝ)
    (hrel : ∀ m, m < n →
      y (m + 2) = 2 * y (m + 1) - y m ∨
        y (m + 2) = 2 * y m - y (m + 1) ∨
        y (m + 2) = (y m + y (m + 1)) / 2) :
    ∀ k, k ≤ n + 1 →
      ∃ q : ℚ, DyadicRep q (k : ZMod 3) ∧
        y k = (1 - (q : ℝ)) * y 0 + (q : ℝ) * y 1 := by
  refine Nat.twoStepInduction ?zero ?one ?step
  · intro hk
    refine ⟨0, dyadic_zero, ?_⟩
    norm_num
  · intro hk
    refine ⟨1, dyadic_one, ?_⟩
    norm_num
  · intro m ihm ihs hm2
    have hm : m < n := by omega
    rcases ihm (by omega) with ⟨qa, hqa, hya⟩
    rcases ihs (by omega) with ⟨qb, hqb, hyb⟩
    rcases hrel m hm with hcase | hcase | hcase
    · refine ⟨2 * qb - qa, ?_, ?_⟩
      · have hrep := dyadic_two_mul_sub hqa hqb
        simpa [Nat.cast_add, zmod_step₁ (m : ZMod 3)] using hrep
      · rw [hcase, hya, hyb]
        norm_num
        ring
    · refine ⟨2 * qa - qb, ?_, ?_⟩
      · have hrep := dyadic_two_mul_sub_left hqa hqb
        simpa [Nat.cast_add, zmod_step₂ (m : ZMod 3)] using hrep
      · rw [hcase, hya, hyb]
        norm_num
        ring
    · refine ⟨(qa + qb) / 2, ?_, ?_⟩
      · have hrep := dyadic_avg hqa hqb
        simpa [Nat.cast_add, zmod_step₃ (m : ZMod 3)] using hrep
      · rw [hcase, hya, hyb]
        norm_num
        ring

private lemma affine_coeff_eq {q r : ℚ} {a b : ℝ} (hab : a ≠ b)
    (h : (1 - (q : ℝ)) * a + (q : ℝ) * b =
      (1 - (r : ℝ)) * a + (r : ℝ) * b) : q = r := by
  have hbsub : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hmul : (((q : ℝ) - (r : ℝ)) * (b - a)) = 0 := by
    linarith
  have hqr : (q : ℝ) = (r : ℝ) := by
    rcases mul_eq_zero.mp hmul with hzero | hzero
    · linarith
    · contradiction
  exact_mod_cast hqr

private def sixStep : Fin 3 → ℚ → ℚ → ℚ
  | 0, a, b => 2 * b - a
  | 1, a, b => 2 * a - b
  | 2, a, b => (a + b) / 2

private def sixBranchSeq (c : Fin 6 → Fin 3) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      if hm : m < 6 then
        sixStep (c ⟨m, hm⟩) (sixBranchSeq c m) (sixBranchSeq c (m + 1))
      else 0

private lemma no_six_branch :
    ¬ ∃ c : Fin 6 → Fin 3,
      sixBranchSeq c 6 = 0 ∧ sixBranchSeq c 7 = 1 ∧
        (∀ i j : Fin 6, i ≠ j → sixBranchSeq c i.1 ≠ sixBranchSeq c j.1) := by
  native_decide

private lemma no_six_coeffs (q : Fin 8 → ℚ)
    (h0 : q ⟨0, by decide⟩ = 0) (h1 : q ⟨1, by decide⟩ = 1)
    (h6 : q ⟨6, by decide⟩ = 0) (h7 : q ⟨7, by decide⟩ = 1)
    (hrel : ∀ i : Fin 6,
      q ⟨i.1 + 2, by omega⟩ = 2 * q ⟨i.1 + 1, by omega⟩ - q ⟨i.1, by omega⟩ ∨
        q ⟨i.1 + 2, by omega⟩ = 2 * q ⟨i.1, by omega⟩ - q ⟨i.1 + 1, by omega⟩ ∨
        q ⟨i.1 + 2, by omega⟩ = (q ⟨i.1, by omega⟩ + q ⟨i.1 + 1, by omega⟩) / 2)
    (hdist : ∀ i j : Fin 6, i ≠ j → q ⟨i.1, by omega⟩ ≠ q ⟨j.1, by omega⟩) :
    False := by
  classical
  have hex : ∀ i : Fin 6,
      ∃ t : Fin 3,
        q ⟨i.1 + 2, by omega⟩ = sixStep t (q ⟨i.1, by omega⟩) (q ⟨i.1 + 1, by omega⟩) := by
    intro i
    rcases hrel i with h | h | h
    · refine ⟨0, ?_⟩
      simpa [sixStep] using h
    · refine ⟨1, ?_⟩
      simpa [sixStep] using h
    · refine ⟨2, ?_⟩
      simpa [sixStep] using h
  let c : Fin 6 → Fin 3 := fun i => Classical.choose (hex i)
  have hc : ∀ i : Fin 6,
      q ⟨i.1 + 2, by omega⟩ = sixStep (c i) (q ⟨i.1, by omega⟩) (q ⟨i.1 + 1, by omega⟩) := by
    intro i
    exact Classical.choose_spec (hex i)
  have hbranch : ∀ k (hk : k < 8), q ⟨k, hk⟩ = sixBranchSeq c k := by
    refine Nat.twoStepInduction ?zero ?one ?step
    · intro hk
      simpa [sixBranchSeq] using h0
    · intro hk
      simpa [sixBranchSeq] using h1
    · intro m ihm ih1 hm8
      have hm6 : m < 6 := by omega
      rw [sixBranchSeq]
      simp [hm6]
      have hc' := hc ⟨m, hm6⟩
      rw [← ihm (by omega), ← ih1 (by omega)]
      simpa using hc'
  apply no_six_branch
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [← hbranch 6 (by decide)]
    exact h6
  · rw [← hbranch 7 (by decide)]
    exact h7
  · intro i j hij heq
    apply hdist i j hij
    rw [hbranch i.1 (by omega), hbranch j.1 (by omega)]
    exact heq

private def b4valZ (m r : ℕ) : ℤ :=
  if r < 2 * m then (2 * r + 1 : ℤ)
  else if r = 2 * m then (4 * m : ℤ) - 2
  else if r ≤ 3 * m + 1 then (4 * m : ℤ) - 4 * (r - (2 * m + 1) : ℕ)
  else 2

private lemma b4valZ_inj (m : ℕ) (hm : m ≥ 2) {i j : ℕ}
    (hi : i < 3 * m + 3) (hj : j < 3 * m + 3)
    (h : b4valZ m i = b4valZ m j) : i = j := by
  unfold b4valZ at h
  split_ifs at h with hiA hiB hiC hjA hjB hjC <;> omega

private lemma b4valZ_ap_relation (m : ℕ) (hm : m ≥ 2) {r : ℕ}
    (hr : r < 3 * m + 3) :
    ((b4valZ m ((r + 2) % (3 * m + 3)) : ℝ) =
        2 * (b4valZ m ((r + 1) % (3 * m + 3)) : ℝ) -
          (b4valZ m (r % (3 * m + 3)) : ℝ)) ∨
      ((b4valZ m ((r + 2) % (3 * m + 3)) : ℝ) =
        2 * (b4valZ m (r % (3 * m + 3)) : ℝ) -
          (b4valZ m ((r + 1) % (3 * m + 3)) : ℝ)) ∨
      ((b4valZ m ((r + 2) % (3 * m + 3)) : ℝ) =
        ((b4valZ m (r % (3 * m + 3)) : ℝ) +
          (b4valZ m ((r + 1) % (3 * m + 3)) : ℝ)) / 2) := by
  by_cases hA : r + 2 < 2 * m
  · left
    have hr1 : r + 1 < 3 * m + 3 := by omega
    have hr2 : r + 2 < 3 * m + 3 := by omega
    rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2]
    unfold b4valZ
    split_ifs <;> norm_num <;> ring_nf <;> omega
  · by_cases hB : r + 2 = 2 * m
    · right; right
      have hr1 : r + 1 < 3 * m + 3 := by omega
      have hr2 : r + 2 < 3 * m + 3 := by omega
      rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2]
      have hv0 : b4valZ m r = (4 * m : ℤ) - 3 := by
        unfold b4valZ
        split_ifs <;> omega
      have hv1 : b4valZ m (r + 1) = (4 * m : ℤ) - 1 := by
        unfold b4valZ
        split_ifs <;> omega
      have hv2 : b4valZ m (r + 2) = (4 * m : ℤ) - 2 := by
        unfold b4valZ
        split_ifs
        omega
      rw [hv0, hv1, hv2]
      norm_num
      ring
    · by_cases hC : r + 1 = 2 * m
      · right; left
        have hr1 : r + 1 < 3 * m + 3 := by omega
        have hr2 : r + 2 < 3 * m + 3 := by omega
        rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2]
        have hv0 : b4valZ m r = (4 * m : ℤ) - 1 := by
          unfold b4valZ
          split_ifs <;> omega
        have hv1 : b4valZ m (r + 1) = (4 * m : ℤ) - 2 := by
          unfold b4valZ
          split_ifs <;> omega
        have hv2 : b4valZ m (r + 2) = (4 * m : ℤ) := by
          unfold b4valZ
          split_ifs <;> omega
        rw [hv0, hv1, hv2]
        norm_num
        ring
      · by_cases hD : r = 2 * m
        · right; left
          have hr1 : r + 1 < 3 * m + 3 := by omega
          have hr2 : r + 2 < 3 * m + 3 := by omega
          rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2]
          have hv0 : b4valZ m r = (4 * m : ℤ) - 2 := by
            unfold b4valZ
            split_ifs <;> omega
          have hv1 : b4valZ m (r + 1) = (4 * m : ℤ) := by
            unfold b4valZ
            split_ifs <;> omega
          have hv2 : b4valZ m (r + 2) = (4 * m : ℤ) - 4 := by
            unfold b4valZ
            split_ifs <;> omega
          rw [hv0, hv1, hv2]
          norm_num
          ring
        · by_cases hE : r + 2 ≤ 3 * m + 1
          · left
            have hr1 : r + 1 < 3 * m + 3 := by omega
            have hr2 : r + 2 < 3 * m + 3 := by omega
            rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2]
            have hv0 : b4valZ m r = (4 * m : ℤ) - 4 * (r - (2 * m + 1) : ℕ) := by
              unfold b4valZ
              split_ifs <;> omega
            have hv1 :
                b4valZ m (r + 1) =
                  (4 * m : ℤ) - 4 * ((r + 1) - (2 * m + 1) : ℕ) := by
              unfold b4valZ
              split_ifs <;> omega
            have hv2 :
                b4valZ m (r + 2) =
                  (4 * m : ℤ) - 4 * ((r + 2) - (2 * m + 1) : ℕ) := by
              unfold b4valZ
              split_ifs
              omega
            have hsub1 : (r + 1) - (2 * m + 1) = (r - (2 * m + 1)) + 1 := by omega
            have hsub2 : (r + 2) - (2 * m + 1) = (r - (2 * m + 1)) + 2 := by omega
            rw [hv0, hv1, hv2, hsub1, hsub2]
            norm_num
            ring
          · have htail : r = 3 * m ∨ r = 3 * m + 1 ∨ r = 3 * m + 2 := by omega
            rcases htail with hR | hR | hR
            · right; right
              have hr1 : r + 1 < 3 * m + 3 := by omega
              have hr2 : r + 2 < 3 * m + 3 := by omega
              rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2]
              have hv0 : b4valZ m r = 4 := by unfold b4valZ; split_ifs <;> omega
              have hv1 : b4valZ m (r + 1) = 0 := by unfold b4valZ; split_ifs <;> omega
              have hv2 : b4valZ m (r + 2) = 2 := by
                unfold b4valZ
                split_ifs
                omega
              rw [hv0, hv1, hv2]
              norm_num
            · right; right
              have hr1 : r + 1 < 3 * m + 3 := by omega
              have hr2eq : r + 2 = 3 * m + 3 := by omega
              rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr1, hr2eq, Nat.mod_self]
              have hv0 : b4valZ m r = 0 := by unfold b4valZ; split_ifs <;> omega
              have hv1 : b4valZ m (r + 1) = 2 := by unfold b4valZ; split_ifs <;> omega
              have hv2 : b4valZ m 0 = 1 := by unfold b4valZ; split_ifs <;> omega
              rw [hv0, hv1, hv2]
              norm_num
            · right; left
              have hN : 3 * m + 3 ≥ 4 := by omega
              have hr1eq : r + 1 = 3 * m + 3 := by omega
              have hr2eq : r + 2 = (3 * m + 3) + 1 := by omega
              rw [Nat.mod_eq_of_lt hr, hr1eq, Nat.mod_self, hr2eq,
                nplus_one_mod (3 * m + 3) hN]
              have hv0 : b4valZ m r = 2 := by unfold b4valZ; split_ifs <;> omega
              have hv1 : b4valZ m 0 = 1 := by unfold b4valZ; split_ifs <;> omega
              have hv2 : b4valZ m 1 = 3 := by unfold b4valZ; split_ifs <;> omega
              rw [hv0, hv1, hv2]
              norm_num
/--
Find all integers $n$ with $n \geq 4$ for which there exists a sequence of distinct real numbers $x_1,\dots,x_n$ such that each of the sets $\{x_1,x_2,x_3\},\{x_2,x_3,x_4\},\dots,\{x_{n-2},x_{n-1},x_n\},\{x_{n-1},x_n,x_1\}$, and $\{x_n,x_1,x_2\}$ forms a $3$-term arithmetic progression when arranged in increasing order.
-/
theorem putnam_2022_b4
  (n : ℕ)
  (hn : n ≥ 4)
  (ap3 : ℝ → ℝ → ℝ → Prop)
  (xprog : (ℕ → ℝ) → Prop)
  (hap3 : ∀ x0 x1 x2, ap3 x0 x1 x2 ↔ ∀ o0 o1 o2 : ℝ, (o0 < o1 ∧ o1 < o2 ∧ ({o0, o1, o2} : Set ℝ) = {x0, x1, x2}) → (o1 - o0 = o2 - o1))
  (hxprog : ∀ x, xprog x ↔
    ((∀ i j : Fin n, i.1 ≠ j.1 → x i.1 ≠ x j.1) ∧ (∀ i : Fin n, ap3 (x i.1) (x ((i.1 + 1) % n)) (x ((i.1 + 2) % n))))) :
  (∃ x, xprog x) ↔ n ∈ putnam_2022_b4_solution :=
by
  classical
  unfold putnam_2022_b4_solution
  constructor
  · rintro ⟨x, hx⟩
    rcases (hxprog x).mp hx with ⟨hdistinct, htriples⟩
    let y : ℕ → ℝ := fun k => x (k % n)
    have hnpos : 0 < n := by omega
    have hrel : ∀ m, m < n →
      y (m + 2) = 2 * y (m + 1) - y m ∨
        y (m + 2) = 2 * y m - y (m + 1) ∨
        y (m + 2) = (y m + y (m + 1)) / 2 := by
      intro m hm
      have h0 : m % n = m := Nat.mod_eq_of_lt hm
      have hne01 : m % n ≠ (m + 1) % n := mod_succ_ne_self hn hm
      have hne02 : m % n ≠ (m + 2) % n := mod_add_two_ne_self hn hm
      have hne12 : (m + 1) % n ≠ (m + 2) % n := mod_succ_ne_add_two hn hm
      have hd01 :
          x (m % n) ≠ x ((m + 1) % n) :=
        hdistinct ⟨m % n, Nat.mod_lt _ hnpos⟩
          ⟨(m + 1) % n, Nat.mod_lt _ hnpos⟩ hne01
      have hd02 :
          x (m % n) ≠ x ((m + 2) % n) :=
        hdistinct ⟨m % n, Nat.mod_lt _ hnpos⟩
          ⟨(m + 2) % n, Nat.mod_lt _ hnpos⟩ hne02
      have hd12 :
          x ((m + 1) % n) ≠ x ((m + 2) % n) :=
        hdistinct ⟨(m + 1) % n, Nat.mod_lt _ hnpos⟩
          ⟨(m + 2) % n, Nat.mod_lt _ hnpos⟩ hne12
      have ht :
          ap3 (x (m % n)) (x ((m + 1) % n)) (x ((m + 2) % n)) := by
        simpa [h0] using htriples ⟨m, hm⟩
      have hordered :=
        (hap3 (x (m % n)) (x ((m + 1) % n)) (x ((m + 2) % n))).mp ht
      have hcases :=
        ap3_cases (x (m % n)) (x ((m + 1) % n)) (x ((m + 2) % n))
          hd01 hd02 hd12 hordered
      simpa [y, h0] using hcases
    have hcoeff := coeffs_of_rel n y hrel
    have hy01 : y 0 ≠ y 1 := by
      have hne : (⟨0, hnpos⟩ : Fin n).1 ≠ (⟨1, by omega⟩ : Fin n).1 := by simp
      have hxne := hdistinct ⟨0, hnpos⟩ ⟨1, by omega⟩ hne
      simpa [y, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < n)] using hxne
    rcases hcoeff n (by omega) with ⟨qn, hqn, hyqn⟩
    have hq0n : qn = 0 := by
      apply affine_coeff_eq hy01
      calc
        (1 - (qn : ℝ)) * y 0 + (qn : ℝ) * y 1 = y n := by rw [hyqn]
        _ = y 0 := by simp [y, Nat.mod_self, Nat.zero_mod]
        _ = (1 - ((0 : ℚ) : ℝ)) * y 0 + ((0 : ℚ) : ℝ) * y 1 := by norm_num
    have hresn : (n : ZMod 3) = 0 := by
      exact dyadic_zero_res (by simpa [hq0n] using hqn)
    have hdiv3 : 3 ∣ n := by
      exact (CharP.cast_eq_zero_iff (ZMod 3) 3 n).mp hresn
    have hn_ne6 : n ≠ 6 := by
      intro hn6
      subst n
      let q : Fin 8 → ℚ := fun k => Classical.choose (hcoeff k.1 (by omega))
      have hqspec : ∀ k : Fin 8,
          DyadicRep (q k) (k.1 : ZMod 3) ∧
            y k.1 = (1 - ((q k : ℚ) : ℝ)) * y 0 + ((q k : ℚ) : ℝ) * y 1 := by
        intro k
        exact Classical.choose_spec (hcoeff k.1 (by omega))
      have hq0 : q ⟨0, by decide⟩ = 0 := by
        apply affine_coeff_eq hy01
        calc
          (1 - ((q ⟨0, by decide⟩ : ℚ) : ℝ)) * y 0 +
              ((q ⟨0, by decide⟩ : ℚ) : ℝ) * y 1 = y 0 := by
            rw [← (hqspec ⟨0, by decide⟩).2]
          _ = (1 - ((0 : ℚ) : ℝ)) * y 0 + ((0 : ℚ) : ℝ) * y 1 := by norm_num
      have hq1 : q ⟨1, by decide⟩ = 1 := by
        apply affine_coeff_eq hy01
        calc
          (1 - ((q ⟨1, by decide⟩ : ℚ) : ℝ)) * y 0 +
              ((q ⟨1, by decide⟩ : ℚ) : ℝ) * y 1 = y 1 := by
            rw [← (hqspec ⟨1, by decide⟩).2]
          _ = (1 - ((1 : ℚ) : ℝ)) * y 0 + ((1 : ℚ) : ℝ) * y 1 := by norm_num
      have hq6 : q ⟨6, by decide⟩ = 0 := by
        apply affine_coeff_eq hy01
        calc
          (1 - ((q ⟨6, by decide⟩ : ℚ) : ℝ)) * y 0 +
              ((q ⟨6, by decide⟩ : ℚ) : ℝ) * y 1 = y 6 := by
            rw [← (hqspec ⟨6, by decide⟩).2]
          _ = y 0 := by simp [y]
          _ = (1 - ((0 : ℚ) : ℝ)) * y 0 + ((0 : ℚ) : ℝ) * y 1 := by norm_num
      have hq7 : q ⟨7, by decide⟩ = 1 := by
        apply affine_coeff_eq hy01
        calc
          (1 - ((q ⟨7, by decide⟩ : ℚ) : ℝ)) * y 0 +
              ((q ⟨7, by decide⟩ : ℚ) : ℝ) * y 1 = y 7 := by
            rw [← (hqspec ⟨7, by decide⟩).2]
          _ = y 1 := by simp [y]
          _ = (1 - ((1 : ℚ) : ℝ)) * y 0 + ((1 : ℚ) : ℝ) * y 1 := by norm_num
      have hqrel : ∀ i : Fin 6,
          q ⟨i.1 + 2, by omega⟩ =
              2 * q ⟨i.1 + 1, by omega⟩ - q ⟨i.1, by omega⟩ ∨
            q ⟨i.1 + 2, by omega⟩ =
              2 * q ⟨i.1, by omega⟩ - q ⟨i.1 + 1, by omega⟩ ∨
            q ⟨i.1 + 2, by omega⟩ =
              (q ⟨i.1, by omega⟩ + q ⟨i.1 + 1, by omega⟩) / 2 := by
        intro i
        rcases hrel i.1 (by omega) with h | h | h
        · left
          apply affine_coeff_eq hy01
          calc
            (1 - ((q ⟨i.1 + 2, by omega⟩ : ℚ) : ℝ)) * y 0 +
                ((q ⟨i.1 + 2, by omega⟩ : ℚ) : ℝ) * y 1 = y (i.1 + 2) := by
              rw [← (hqspec ⟨i.1 + 2, by omega⟩).2]
            _ = 2 * y (i.1 + 1) - y i.1 := h
            _ =
                (1 -
                    (((2 : ℚ) * q ⟨i.1 + 1, by omega⟩ -
                      q ⟨i.1, by omega⟩ : ℚ) : ℝ)) * y 0 +
                  (((2 : ℚ) * q ⟨i.1 + 1, by omega⟩ -
                      q ⟨i.1, by omega⟩ : ℚ) : ℝ) * y 1 := by
              rw [(hqspec ⟨i.1, by omega⟩).2, (hqspec ⟨i.1 + 1, by omega⟩).2]
              norm_num
              ring
        · right; left
          apply affine_coeff_eq hy01
          calc
            (1 - ((q ⟨i.1 + 2, by omega⟩ : ℚ) : ℝ)) * y 0 +
                ((q ⟨i.1 + 2, by omega⟩ : ℚ) : ℝ) * y 1 = y (i.1 + 2) := by
              rw [← (hqspec ⟨i.1 + 2, by omega⟩).2]
            _ = 2 * y i.1 - y (i.1 + 1) := h
            _ =
                (1 -
                    (((2 : ℚ) * q ⟨i.1, by omega⟩ -
                      q ⟨i.1 + 1, by omega⟩ : ℚ) : ℝ)) * y 0 +
                  (((2 : ℚ) * q ⟨i.1, by omega⟩ -
                      q ⟨i.1 + 1, by omega⟩ : ℚ) : ℝ) * y 1 := by
              rw [(hqspec ⟨i.1, by omega⟩).2, (hqspec ⟨i.1 + 1, by omega⟩).2]
              norm_num
              ring
        · right; right
          apply affine_coeff_eq hy01
          calc
            (1 - ((q ⟨i.1 + 2, by omega⟩ : ℚ) : ℝ)) * y 0 +
                ((q ⟨i.1 + 2, by omega⟩ : ℚ) : ℝ) * y 1 = y (i.1 + 2) := by
              rw [← (hqspec ⟨i.1 + 2, by omega⟩).2]
            _ = (y i.1 + y (i.1 + 1)) / 2 := h
            _ =
                (1 -
                    (((q ⟨i.1, by omega⟩ + q ⟨i.1 + 1, by omega⟩) / 2 : ℚ) : ℝ)) *
                    y 0 +
                  (((q ⟨i.1, by omega⟩ + q ⟨i.1 + 1, by omega⟩) / 2 : ℚ) : ℝ) *
                    y 1 := by
              rw [(hqspec ⟨i.1, by omega⟩).2, (hqspec ⟨i.1 + 1, by omega⟩).2]
              norm_num
              ring
      have hqdist : ∀ i j : Fin 6, i ≠ j →
          q ⟨i.1, by omega⟩ ≠ q ⟨j.1, by omega⟩ := by
        intro i j hij hqeq
        have hy_eq : y i.1 = y j.1 := by
          rw [(hqspec ⟨i.1, by omega⟩).2, (hqspec ⟨j.1, by omega⟩).2, hqeq]
        have hval : i.1 ≠ j.1 := by
          intro hsame
          apply hij
          ext
          exact hsame
        have hxne := hdistinct ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hval
        have hyne : y i.1 ≠ y j.1 := by
          simpa [y, Nat.mod_eq_of_lt (by omega : i.1 < 6),
            Nat.mod_eq_of_lt (by omega : j.1 < 6)] using hxne
        exact hyne hy_eq
      exact no_six_coeffs q hq0 hq1 hq6 hq7 hqrel hqdist
    have hge9 : n ≥ 9 := by
      rcases hdiv3 with ⟨d, rfl⟩
      have hdne2 : d ≠ 2 := by
        intro hd
        apply hn_ne6
        omega
      have hdge3 : d ≥ 3 := by omega
      omega
    exact ⟨hdiv3, hge9⟩
  · rintro ⟨hdiv3, hge9⟩
    rcases hdiv3 with ⟨k, rfl⟩
    have hkge3 : k ≥ 3 := by omega
    let m := k - 1
    have hm : m ≥ 2 := by
      dsimp [m]
      omega
    have hN : 3 * k = 3 * m + 3 := by
      dsimp [m]
      omega
    let x : ℕ → ℝ := fun t => ((b4valZ m (t % (3 * m + 3)) : ℤ) : ℝ)
    refine ⟨x, (hxprog x).mpr ?_⟩
    constructor
    · intro i j hij hxeq
      have hi : i.1 < 3 * m + 3 := by omega
      have hj : j.1 < 3 * m + 3 := by omega
      have hxi : x i.1 = (b4valZ m i.1 : ℝ) := by
        simp [x, Nat.mod_eq_of_lt hi]
      have hxj : x j.1 = (b4valZ m j.1 : ℝ) := by
        simp [x, Nat.mod_eq_of_lt hj]
      have hzij : b4valZ m i.1 = b4valZ m j.1 := by
        exact_mod_cast (by simpa [hxi, hxj] using hxeq)
      exact hij (b4valZ_inj m hm hi hj hzij)
    · intro i
      have hi : i.1 < 3 * m + 3 := by omega
      have hrel := b4valZ_ap_relation m hm hi
      apply (hap3 (x i.1) (x ((i.1 + 1) % (3 * k))) (x ((i.1 + 2) % (3 * k)))).mpr
      simpa [x, hN] using ordered_ap_of_relation
        ((b4valZ m (i.1 % (3 * m + 3)) : ℤ) : ℝ)
        ((b4valZ m ((i.1 + 1) % (3 * m + 3)) : ℤ) : ℝ)
        ((b4valZ m ((i.1 + 2) % (3 * m + 3)) : ℤ) : ℝ)
        hrel
