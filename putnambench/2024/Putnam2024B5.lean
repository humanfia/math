import Mathlib

open Polynomial
open Finset
open scoped BigOperators

noncomputable section

namespace Putnam2024B5

private def Rpoly (r : ℕ) : ℚ[X] :=
  ((r.factorial : ℚ)⁻¹) • ascPochhammer ℚ r

private lemma ascPochhammer_coeff_nonneg (r i : ℕ) :
    0 ≤ (ascPochhammer ℚ r).coeff i := by
  induction r generalizing i with
  | zero =>
      by_cases hi : i = 0
      · simp [hi]
      · simp [coeff_one, hi]
  | succ r ih =>
      rw [ascPochhammer_succ_right]
      rw [mul_add, coeff_add]
      have hX : 0 ≤ (ascPochhammer ℚ r * X).coeff i := by
        cases i with
        | zero => simp
        | succ i =>
            simpa [coeff_mul_X] using ih i
      have hC : 0 ≤ (ascPochhammer ℚ r * (r : ℚ[X])).coeff i := by
        simpa [mul_comm, mul_assoc] using mul_nonneg (by exact_mod_cast Nat.zero_le r) (ih i)
      exact add_nonneg hX hC

private lemma Rpoly_coeff_nonneg (r i : ℕ) :
    0 ≤ (Rpoly r).coeff i := by
  unfold Rpoly
  rw [coeff_smul]
  exact mul_nonneg (inv_nonneg.mpr (by exact_mod_cast Nat.zero_le r.factorial))
    (ascPochhammer_coeff_nonneg r i)

private lemma coeff_nonneg_add {P Q : ℚ[X]}
    (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ i, 0 ≤ Q.coeff i) :
    ∀ i, 0 ≤ (P + Q).coeff i := by
  intro i
  rw [coeff_add]
  exact add_nonneg (hP i) (hQ i)

private lemma coeff_nonneg_mul {P Q : ℚ[X]}
    (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ i, 0 ≤ Q.coeff i) :
    ∀ i, 0 ≤ (P * Q).coeff i := by
  intro i
  rw [coeff_mul]
  exact sum_nonneg fun j _ => mul_nonneg (hP j.1) (hQ j.2)

private lemma coeff_nonneg_C_mul {a : ℚ} {P : ℚ[X]}
    (ha : 0 ≤ a) (hP : ∀ i, 0 ≤ P.coeff i) :
    ∀ i, 0 ≤ (C a * P).coeff i := by
  intro i
  rw [coeff_C_mul]
  exact mul_nonneg ha (hP i)

private def sortedOfVector {α : Type*} [LinearOrder α] {q : ℕ}
    (v : List.Vector α q) : {f : Fin q → α // Monotone f} :=
  ⟨fun i => List.Vector.get v (Tuple.sort (List.Vector.get v) i), by
    simpa [Function.comp_def] using Tuple.monotone_sort (List.Vector.get v)⟩

private lemma sortedOfVector_perm {α : Type*} [LinearOrder α] {q : ℕ}
    (v : List.Vector α q) :
    List.Perm (List.ofFn ((sortedOfVector v).1)) v.val := by
  have h := Equiv.Perm.ofFn_comp_perm (Tuple.sort (List.Vector.get v)) (List.Vector.get v)
  have hv : List.ofFn (List.Vector.get v) = v.val := by
    exact (List.Vector.toList_ofFn (List.Vector.get v)).symm.trans
      (congrArg List.Vector.toList (List.Vector.ofFn_get v))
  simpa [sortedOfVector, Function.comp_def, hv] using h

private lemma sortedOfVector_eq_of_perm {α : Type*} [LinearOrder α] {q : ℕ}
    {v w : List.Vector α q} (h : List.Perm v.val w.val) :
    sortedOfVector v = sortedOfVector w := by
  apply Subtype.ext
  apply List.ofFn_injective
  apply List.Perm.eq_of_sortedLE
  · exact (sortedOfVector v).2.sortedLE_ofFn
  · exact (sortedOfVector w).2.sortedLE_ofFn
  · exact (sortedOfVector_perm v).trans (h.trans (sortedOfVector_perm w).symm)

private def sortedTupleEquivSym' (α : Type*) [LinearOrder α] (q : ℕ) :
    {f : Fin q → α // Monotone f} ≃ Sym.Sym' α q := by
  letI : Setoid (List.Vector α q) := List.Vector.Perm.isSetoid α q
  refine
    { toFun := fun f => Quotient.mk' (List.Vector.ofFn f.1)
      invFun := fun s => Quotient.lift sortedOfVector
        (fun v w h => sortedOfVector_eq_of_perm h) s
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    ext i
    have hget : List.Vector.get (List.Vector.ofFn f.1) = f.1 := by
      funext i
      simp
    have hsort : Tuple.sort (List.Vector.get (List.Vector.ofFn f.1)) = Equiv.refl _ := by
      rw [hget]
      exact Tuple.sort_eq_refl_iff_monotone.mpr f.2
    change (sortedOfVector (List.Vector.ofFn f.1)).1 i = f.1 i
    simp [sortedOfVector, hsort]
  · intro s
    refine Quotient.inductionOn s ?_
    intro v
    change Quotient.mk' (List.Vector.ofFn (sortedOfVector v).1) = Quotient.mk' v
    apply Quotient.sound
    change List.Perm (List.Vector.toList (List.Vector.ofFn (sortedOfVector v).1)) v.val
    rw [List.Vector.toList_ofFn]
    exact sortedOfVector_perm v

private def sortedTupleEquivSym (α : Type*) [LinearOrder α] (q : ℕ) :
    {f : Fin q → α // Monotone f} ≃ Sym α q :=
  (sortedTupleEquivSym' α q).trans (Sym.symEquivSym').symm

private def natSeqFinEquiv (q z : ℕ) [NeZero q] :
    {w : Fin q → ℕ // Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z} ≃
      {g : Fin q → Fin z // Monotone g} where
  toFun w :=
    ⟨fun i =>
      ⟨w.1 i - 1, by
        have hlow : 1 ≤ w.1 i := by
          exact le_trans w.2.2.1 (w.2.1 (bot_le : (0 : Fin q) ≤ i))
        have hhigh : w.1 i ≤ z := by
          have hi_last : i ≤ (-1 : Fin q) := by
            cases q with
            | zero => exact Fin.elim0 i
            | succ q =>
                rw [Fin.le_def, Fin.coe_neg_one]
                exact Nat.le_of_lt_succ i.isLt
          exact le_trans (w.2.1 hi_last) w.2.2.2
        omega⟩,
      by
        intro i j hij
        change w.1 i - 1 ≤ w.1 j - 1
        exact Nat.sub_le_sub_right (w.2.1 hij) 1⟩
  invFun g :=
    ⟨fun i => (g.1 i).val + 1,
      by
        constructor
        · intro i j hij
          change (g.1 i).val + 1 ≤ (g.1 j).val + 1
          exact Nat.succ_le_succ (g.2 hij)
        · constructor
          · simp
          · have hlt : (g.1 (-1 : Fin q)).val < z := (g.1 (-1 : Fin q)).isLt
            exact Nat.succ_le_iff.mpr hlt⟩
  left_inv w := by
    ext i
    have hlow : 1 ≤ w.1 i := by
      exact le_trans w.2.2.1 (w.2.1 (bot_le : (0 : Fin q) ≤ i))
    change (w.1 i - 1) + 1 = w.1 i
    omega
  right_inv g := by
    ext i
    change (g.1 i).val + 1 - 1 = (g.1 i).val
    simp

private lemma natSeq_card (q z : ℕ) [NeZero q] :
    Nat.card {w : Fin q → ℕ // Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z} =
      (z + q - 1).choose q := by
  calc
    Nat.card {w : Fin q → ℕ // Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z}
        = Nat.card {g : Fin q → Fin z // Monotone g} :=
          Nat.card_congr (natSeqFinEquiv q z)
    _ = Fintype.card {g : Fin q → Fin z // Monotone g} := by
          rw [Nat.card_eq_fintype_card]
    _ = Fintype.card (Sym (Fin z) q) := by
          exact Fintype.card_congr (sortedTupleEquivSym (Fin z) q)
    _ = (z + q - 1).choose q := by
          simpa using (Sym.card_sym_eq_choose (α := Fin z) q)

private def qualifyingSeqEquiv
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (q z : ℕ) [NeZero q] :
    {w : Fin q → ℕ // IsQualifyingSeq w z} ≃
      {w : Fin q → ℕ // Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z} where
  toFun w := ⟨w.1, (IsQualifyingSeq_def q w.1 z).mp w.2⟩
  invFun w := ⟨w.1, (IsQualifyingSeq_def q w.1 z).mpr w.2⟩
  left_inv w := by rfl
  right_inv w := by rfl

private lemma qualifyingSeq_card
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (q z : ℕ) [NeZero q] :
    Nat.card {w : Fin q → ℕ // IsQualifyingSeq w z} =
      (z + q - 1).choose q := by
  rw [Nat.card_congr (qualifyingSeqEquiv IsQualifyingSeq IsQualifyingSeq_def q z)]
  exact natSeq_card q z

private noncomputable def qualifyingSeqFintype
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (q z : ℕ) [NeZero q] :
    Fintype {w : Fin q → ℕ // IsQualifyingSeq w z} :=
  Fintype.ofEquiv (Sym (Fin z) q)
    (((qualifyingSeqEquiv IsQualifyingSeq IsQualifyingSeq_def q z).trans
      (natSeqFinEquiv q z)).trans (sortedTupleEquivSym (Fin z) q)).symm

private def triplesEquiv
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (k m n : ℕ) :
    {p : (Fin k → ℕ) × (Fin m → ℕ) × ℕ //
      IsQualifyingSeq p.1 p.2.2 ∧ IsQualifyingSeq p.2.1 p.2.2 ∧ p.2.2 ≤ n} ≃
      Σ z : Fin (n + 1),
        {x : Fin k → ℕ // IsQualifyingSeq x z.1} ×
          {y : Fin m → ℕ // IsQualifyingSeq y z.1} where
  toFun p :=
    ⟨⟨p.1.2.2, Nat.lt_succ_of_le p.2.2.2⟩,
      ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2.1, p.2.2.1⟩⟩⟩
  invFun p :=
    ⟨(p.2.1.1, p.2.2.1, p.1.1),
      ⟨p.2.1.2, p.2.2.2, Nat.le_of_lt_succ p.1.2⟩⟩
  left_inv p := by
    cases p with
    | mk p hp =>
        cases p with
        | mk x yz =>
            cases yz
            rfl
  right_inv p := by
    cases p with
    | mk z xy =>
        cases xy
        rfl

private lemma triples_ncard
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (k m : ℕ) [NeZero k] [NeZero m] (n : ℕ) :
    ({(x, y, z) : (Fin k → ℕ) × (Fin m → ℕ) × ℕ |
        IsQualifyingSeq x z ∧ IsQualifyingSeq y z ∧ z ≤ n}.ncard : ℕ) =
      ∑ z : Fin (n + 1), ((z.1 + k - 1).choose k) * ((z.1 + m - 1).choose m) := by
  letI : ∀ z : Fin (n + 1), Fintype {x : Fin k → ℕ // IsQualifyingSeq x z.1} :=
    fun z => qualifyingSeqFintype IsQualifyingSeq IsQualifyingSeq_def k z.1
  letI : ∀ z : Fin (n + 1), Fintype {y : Fin m → ℕ // IsQualifyingSeq y z.1} :=
    fun z => qualifyingSeqFintype IsQualifyingSeq IsQualifyingSeq_def m z.1
  calc
    ({(x, y, z) : (Fin k → ℕ) × (Fin m → ℕ) × ℕ |
        IsQualifyingSeq x z ∧ IsQualifyingSeq y z ∧ z ≤ n}.ncard : ℕ)
        = Nat.card {p : (Fin k → ℕ) × (Fin m → ℕ) × ℕ //
            IsQualifyingSeq p.1 p.2.2 ∧ IsQualifyingSeq p.2.1 p.2.2 ∧ p.2.2 ≤ n} := rfl
    _ = Nat.card (Σ z : Fin (n + 1),
        {x : Fin k → ℕ // IsQualifyingSeq x z.1} ×
          {y : Fin m → ℕ // IsQualifyingSeq y z.1}) :=
          Nat.card_congr (triplesEquiv IsQualifyingSeq k m n)
    _ = ∑ z : Fin (n + 1),
          Nat.card {x : Fin k → ℕ // IsQualifyingSeq x z.1} *
            Nat.card {y : Fin m → ℕ // IsQualifyingSeq y z.1} := by
          rw [Nat.card_eq_fintype_card]
          simp [Fintype.card_sigma, Fintype.card_prod, Nat.card_eq_fintype_card]
    _ = ∑ z : Fin (n + 1), ((z.1 + k - 1).choose k) * ((z.1 + m - 1).choose m) := by
          apply sum_congr rfl
          intro z _
          rw [qualifyingSeq_card IsQualifyingSeq IsQualifyingSeq_def k z.1,
            qualifyingSeq_card IsQualifyingSeq IsQualifyingSeq_def m z.1]

private lemma Rpoly_eval (r : ℕ) (x : ℚ) :
    (Rpoly r).eval x = Ring.multichoose x r := by
  unfold Rpoly
  rw [Polynomial.eval_smul]
  change (r.factorial : ℚ)⁻¹ * (ascPochhammer ℚ r).eval x = Ring.multichoose x r
  rw [← Polynomial.ascPochhammer_smeval_eq_eval]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (R := ℚ) x r
  change (r.factorial : ℚ) * Ring.multichoose x r =
    (ascPochhammer ℕ r).smeval x at h
  rw [← h]
  field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero]

private lemma Rpoly_eval_nat_succ (r n : ℕ) :
    (Rpoly (r + 1)).eval (n : ℚ) = ((n + r).choose (r + 1) : ℚ) := by
  rw [Rpoly_eval, Ring.multichoose_eq]
  have harg : ((n : ℚ) + (r + 1 : ℕ) - 1) = ((n + r : ℕ) : ℚ) := by
    norm_num [Nat.cast_add]
    ring
  rw [harg, Ring.choose_natCast]

private def seqSumQ (a b n : ℕ) : ℚ :=
  ∑ i ∈ range n, ((i + a).choose a : ℚ) * ((i + b).choose b : ℚ)

private lemma seqSumQ_zero_right (a n : ℕ) :
    seqSumQ a 0 n = ((n + a).choose (a + 1) : ℚ) := by
  cases n with
  | zero => simp [seqSumQ]
  | succ n =>
      unfold seqSumQ
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hnat := Nat.sum_range_add_choose n a
      exact_mod_cast (by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnat)

private lemma choose_succ_ratio_Q (i a : ℕ) :
    (((i + a + 1).choose (a + 1) : ℕ) : ℚ) =
      ((i + a + 1 : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ) *
        (((i + a).choose a : ℕ) : ℚ) := by
  have hnat := Nat.add_one_mul_choose_eq (i + a) a
  have h : (((i + a + 1) * (i + a).choose a : ℕ) : ℚ) =
      (((i + a + 1).choose (a + 1) * (a + 1) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  norm_num [Nat.cast_mul, Nat.cast_add] at h ⊢
  have hden : (↑a + 1 : ℚ) ≠ 0 := by positivity
  field_simp [hden]
  exact h.symm

private lemma seqSumQ_shift_term (a b i : ℕ) (hba : b ≤ a) :
    ((i + (a + 1)).choose (a + 1) : ℚ) * ((i + b).choose b : ℚ) =
      ((b + 1 : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ) *
          (((i + a).choose a : ℚ) * ((i + (b + 1)).choose (b + 1) : ℚ)) +
        (((a - b : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) *
          (((i + a).choose a : ℚ) * ((i + b).choose b : ℚ)) := by
  rw [show i + (a + 1) = i + a + 1 by omega]
  rw [show i + (b + 1) = i + b + 1 by omega]
  rw [choose_succ_ratio_Q i a, choose_succ_ratio_Q i b]
  rw [Nat.cast_sub hba]
  norm_num [Nat.cast_add, Nat.cast_mul]
  field_simp [show (↑a + 1 : ℚ) ≠ 0 by positivity,
    show (↑b + 1 : ℚ) ≠ 0 by positivity]
  ring

private lemma seqSumQ_shift_left (a b n : ℕ) (hba : b ≤ a) :
    seqSumQ (a + 1) b n =
      ((b + 1 : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ) * seqSumQ a (b + 1) n +
        (((a - b : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) * seqSumQ a b n := by
  unfold seqSumQ
  simp_rw [seqSumQ_shift_term a b _ hba]
  rw [sum_add_distrib]
  rw [← mul_sum, ← mul_sum]

private lemma seqSumQ_hockey (a b n : ℕ) :
    seqSumQ a (b + 1) n =
      ((n + a).choose (a + 1) : ℚ) * ((n + b).choose (b + 1) : ℚ) -
        seqSumQ (a + 1) b n + seqSumQ a b n := by
  induction n with
  | zero => simp [seqSumQ]
  | succ n ih =>
      rw [show seqSumQ a (b + 1) (n + 1) =
          seqSumQ a (b + 1) n +
            ((n + a).choose a : ℚ) * ((n + (b + 1)).choose (b + 1) : ℚ) by
            simp [seqSumQ, sum_range_succ]]
      rw [ih]
      rw [show seqSumQ (a + 1) b (n + 1) =
          seqSumQ (a + 1) b n +
            ((n + (a + 1)).choose (a + 1) : ℚ) * ((n + b).choose b : ℚ) by
            simp [seqSumQ, sum_range_succ]]
      rw [show seqSumQ a b (n + 1) =
          seqSumQ a b n + ((n + a).choose a : ℚ) * ((n + b).choose b : ℚ) by
            simp [seqSumQ, sum_range_succ]]
      rw [show n + 1 + a = n + a + 1 by omega]
      rw [show n + 1 + b = n + b + 1 by omega]
      rw [show n + (b + 1) = n + b + 1 by omega]
      rw [show n + (a + 1) = n + a + 1 by omega]
      rw [Nat.choose_succ_succ', Nat.choose_succ_succ']
      norm_num [Nat.cast_add]
      ring_nf

private lemma seqSumQ_rec (a b n : ℕ) (hb : b + 1 ≤ a) :
    seqSumQ a (b + 1) n =
      ((a + 1 : ℕ) : ℚ) / ((a + b + 2 : ℕ) : ℚ) *
          (((n + a).choose (a + 1) : ℚ) * ((n + b).choose (b + 1) : ℚ)) +
        ((b + 1 : ℕ) : ℚ) / ((a + b + 2 : ℕ) : ℚ) * seqSumQ a b n := by
  have hba : b ≤ a := by omega
  have h := seqSumQ_hockey a b n
  rw [seqSumQ_shift_left a b n hba] at h
  rw [Nat.cast_sub hba] at h
  norm_num [Nat.cast_add, Nat.cast_mul] at h ⊢
  field_simp [show (↑a + 1 : ℚ) ≠ 0 by positivity] at h
  field_simp [show (↑a + ↑b + 2 : ℚ) ≠ 0 by positivity]
  linear_combination h

private lemma seqSumQ_comm (a b n : ℕ) :
    seqSumQ a b n = seqSumQ b a n := by
  unfold seqSumQ
  apply sum_congr rfl
  intro i _
  ring

private lemma finChooseSum_eq_seqSumNat (k m n : ℕ) [NeZero k] [NeZero m] :
    (∑ z : Fin (n + 1), ((z.1 + k - 1).choose k) * ((z.1 + m - 1).choose m)) =
      ∑ i ∈ range n, ((i + k).choose k) * ((i + m).choose m) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun z => ((z + k - 1).choose k) * ((z + m - 1).choose m)) (n + 1)]
  rw [sum_range_succ']
  have hkzero : (k - 1).choose k = 0 := by
    exact Nat.choose_eq_zero_of_lt (Nat.sub_one_lt (NeZero.ne k))
  simp [hkzero]

private lemma cast_seqSumNat_eq_seqSumQ (k m n : ℕ) :
    (((∑ i ∈ range n, ((i + k).choose k) * ((i + m).choose m) : ℕ) : ℚ)) =
      seqSumQ k m n := by
  unfold seqSumQ
  norm_num [Nat.cast_sum, Nat.cast_mul]

private lemma f_eq_seqSumQ
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (k m : ℕ) [NeZero k] [NeZero m]
    (f : ℕ → ℕ)
    (f_def : ∀ n,
      f n = {(x, y, z) : (Fin k → ℕ) × (Fin m → ℕ) × ℕ |
        IsQualifyingSeq x z ∧ IsQualifyingSeq y z ∧ z ≤ n}.ncard)
    (n : ℕ) :
    (f n : ℚ) = seqSumQ k m n := by
  calc
    (f n : ℚ)
        = (({(x, y, z) : (Fin k → ℕ) × (Fin m → ℕ) × ℕ |
            IsQualifyingSeq x z ∧ IsQualifyingSeq y z ∧ z ≤ n}.ncard : ℕ) : ℚ) := by
            rw [f_def n]
    _ = ((∑ z : Fin (n + 1),
            ((z.1 + k - 1).choose k) * ((z.1 + m - 1).choose m) : ℕ) : ℚ) := by
            rw [triples_ncard IsQualifyingSeq IsQualifyingSeq_def k m n]
    _ = ((∑ i ∈ range n, ((i + k).choose k) * ((i + m).choose m) : ℕ) : ℚ) := by
            rw [finChooseSum_eq_seqSumNat k m n]
    _ = seqSumQ k m n := cast_seqSumNat_eq_seqSumQ k m n

private lemma seqSumQ_has_poly (a b : ℕ) (hba : b ≤ a) :
    ∃ P : ℚ[X], (∀ n, seqSumQ a b n = P.eval (n : ℚ)) ∧
      (∀ i, 0 ≤ P.coeff i) := by
  induction b generalizing a with
  | zero =>
      refine ⟨Rpoly (a + 1), ?_, fun i => Rpoly_coeff_nonneg (a + 1) i⟩
      intro n
      rw [seqSumQ_zero_right, Rpoly_eval_nat_succ]
  | succ b ih =>
      have hb_le_a : b ≤ a := by omega
      rcases ih a hb_le_a with ⟨P, hP_eval, hP_nonneg⟩
      let c : ℚ := ((a + 1 : ℕ) : ℚ) / ((a + b + 2 : ℕ) : ℚ)
      let d : ℚ := ((b + 1 : ℕ) : ℚ) / ((a + b + 2 : ℕ) : ℚ)
      refine ⟨C c * (Rpoly (a + 1) * Rpoly (b + 1)) + C d * P, ?_, ?_⟩
      · intro n
        rw [seqSumQ_rec a b n hba, hP_eval n]
        simp [c, d, Rpoly_eval_nat_succ]
      · apply coeff_nonneg_add
        · apply coeff_nonneg_C_mul
          · dsimp [c]
            positivity
          · apply coeff_nonneg_mul
            · exact fun i => Rpoly_coeff_nonneg (a + 1) i
            · exact fun i => Rpoly_coeff_nonneg (b + 1) i
        · apply coeff_nonneg_C_mul
          · dsimp [d]
            positivity
          · exact hP_nonneg

end Putnam2024B5

/--
Let $k$ and $m$ be positive integers. For a positive integer $n$, let $f(n)$ be the number of integer sequences $x_1, ..., x_k, y_1, ..., y_m, z$ satisfying $1 \leq x_1 \leq ... \leq x_k \leq z \leq n$
and $1 \leq y_1 \leq ... \leq y_m \leq z \leq n$. Show that $f(n)$ can be expressed as a polynomial in $n$ with nonnegative coefficients.
-/
theorem putnam_2024_b5
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (k m : ℕ) [NeZero k] [NeZero m]
    (f : ℕ → ℕ)
    (f_def : ∀ n,
      f n = {(x, y, z) : (Fin k → ℕ) × (Fin m → ℕ) × ℕ |
        IsQualifyingSeq x z ∧ IsQualifyingSeq y z ∧ z ≤ n}.ncard) :
    ∃ P : ℚ[X],
      (∀ n > 0, f n = P.eval (n : ℚ)) ∧
      (∀ i, 0 ≤ P.coeff i) :=
  by
  by_cases hmk : m ≤ k
  · rcases Putnam2024B5.seqSumQ_has_poly k m hmk with ⟨P, hP_eval, hP_nonneg⟩
    refine ⟨P, ?_, hP_nonneg⟩
    intro n _hn
    exact (Putnam2024B5.f_eq_seqSumQ IsQualifyingSeq IsQualifyingSeq_def k m f f_def n).trans
      (hP_eval n)
  · have hkm : k ≤ m := by omega
    rcases Putnam2024B5.seqSumQ_has_poly m k hkm with ⟨P, hP_eval, hP_nonneg⟩
    refine ⟨P, ?_, hP_nonneg⟩
    intro n _hn
    exact (Putnam2024B5.f_eq_seqSumQ IsQualifyingSeq IsQualifyingSeq_def k m f f_def n).trans
      ((Putnam2024B5.seqSumQ_comm k m n).trans (hP_eval n))
