import ChallengeDeps

open LeanEval.Combinatorics.AlternatingSignMatrix
open Matrix
open scoped BigOperators

namespace Submission.Helpers

def encodeEntry (x : ℤ) : Fin 3 :=
  if x = -1 then 0 else if x = 0 then 1 else 2

def decodeEntry (x : Fin 3) : ℤ :=
  if x = 0 then -1 else if x = 1 then 0 else 1

@[simp]
lemma decode_encode_entry {x : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    decodeEntry (encodeEntry x) = x := by
  rcases hx with rfl | rfl | rfl <;> simp [encodeEntry, decodeEntry]

@[simp]
lemma encode_decode_entry (x : Fin 3) : encodeEntry (decodeEntry x) = x := by
  fin_cases x <;> simp [encodeEntry, decodeEntry]

def encodeMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Fin n → Fin n → Fin 3 :=
  fun i j => encodeEntry (A i j)

def decodeMatrix {n : ℕ} (A : Fin n → Fin n → Fin 3) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => decodeEntry (A i j)

lemma decode_encode_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) :
    decodeMatrix (encodeMatrix A) = A := by
  funext i j
  exact decode_encode_entry (hA i j)

@[simp]
lemma encode_decode_matrix {n : ℕ} (A : Fin n → Fin n → Fin 3) :
    encodeMatrix (decodeMatrix A) = A := by
  funext i j
  exact encode_decode_entry (A i j)

def EncodedASMatrix (n : ℕ) :=
  { A : Fin n → Fin n → Fin 3 // IsAlternatingSignMatrix (decodeMatrix A) }

instance instDecidableEncodedASM {n : ℕ} (A : Fin n → Fin n → Fin 3) :
    Decidable (IsAlternatingSignMatrix (decodeMatrix A)) := by
  have h : ∀ B : Fin n → Fin n → ℤ, Decidable (IsAlternatingSignMatrix (n := n) B) := by
    intro B
    unfold IsAlternatingSignMatrix IsZeroOrOne rowPartialSum colPartialSum
    infer_instance
  exact h (decodeMatrix A)

instance instFintypeEncodedASMatrix (n : ℕ) : Fintype (EncodedASMatrix n) :=
  Fintype.subtype
    (Finset.univ.filter fun A : Fin n → Fin n → Fin 3 =>
      IsAlternatingSignMatrix (decodeMatrix A))
    (by simp)

def asmEquivEncoded (n : ℕ) : ASMatrix n ≃ EncodedASMatrix n where
  toFun A := ⟨encodeMatrix A.1, by
    rw [decode_encode_matrix A.1 A.property.1]
    exact A.property⟩
  invFun A := ⟨decodeMatrix A.1, A.property⟩
  left_inv A := by
    apply Subtype.ext
    exact decode_encode_matrix A.1 A.property.1
  right_inv A := by
    apply Subtype.ext
    exact encode_decode_matrix A.1

instance instFiniteASMatrix (n : ℕ) : Finite (ASMatrix n) :=
  Finite.of_injective (asmEquivEncoded n) (asmEquivEncoded n).injective

def asmCount (n : ℕ) : ℕ :=
  Fintype.card (EncodedASMatrix n)

lemma natCard_asMatrix_eq_asmCount (n : ℕ) : Nat.card (ASMatrix n) = asmCount n := by
  calc
    Nat.card (ASMatrix n) = Nat.card (EncodedASMatrix n) :=
      Nat.card_congr (asmEquivEncoded n)
    _ = Fintype.card (EncodedASMatrix n) := Nat.card_eq_fintype_card

def cumulativeColumns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Fin (n + 1) → Fin n → ℤ :=
  Fin.cases (fun _ => 0) (fun i j => colPartialSum A j i)

@[simp]
lemma cumulativeColumns_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    cumulativeColumns A 0 j = 0 :=
  rfl

@[simp]
lemma cumulativeColumns_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) : cumulativeColumns A i.succ j = colPartialSum A j i :=
  rfl

def patternMatrix {n : ℕ} (C : Fin (n + 1) → Fin n → ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => C i.succ j - C i.castSucc j

def IsInterlacingPattern {n : ℕ} (C : Fin (n + 1) → Fin n → ℤ) : Prop :=
  (∀ r j, C r j = 0 ∨ C r j = 1) ∧
  (∀ j, C 0 j = 0) ∧
  (∀ j, C (Fin.last n) j = 1) ∧
  (∀ i k, IsZeroOrOne (rowPartialSum (patternMatrix C) i k)) ∧
  (∀ i, ∑ j, patternMatrix C i j = 1)

def InterlacingPattern (n : ℕ) :=
  { C : Fin (n + 1) → Fin n → ℤ // IsInterlacingPattern C }

lemma cumulativeColumns_step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) :
    cumulativeColumns A i.succ j - cumulativeColumns A i.castSucc j = A i j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [cumulativeColumns_succ]
      change colPartialSum A j 0 - 0 = A 0 j
      simp only [sub_zero, colPartialSum]
      rw [show Finset.univ.filter (fun r : Fin (n + 1) => r ≤ 0) = {0} by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          apply Fin.ext
          exact Nat.eq_zero_of_le_zero h
        · intro h
          subst r
          exact le_rfl]
      simp
    ·
      rw [cumulativeColumns_succ, Fin.castSucc_succ, cumulativeColumns_succ]
      simp only [colPartialSum]
      rw [show Finset.univ.filter (fun r : Fin (n + 1) => r ≤ Fin.succ i) =
          insert (Fin.succ i)
            (Finset.univ.filter (fun r : Fin (n + 1) => r ≤ i.castSucc)) by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        simp only [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        omega]
      rw [Finset.sum_insert]
      · ring
      · simp

@[simp]
lemma patternMatrix_cumulativeColumns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    patternMatrix (cumulativeColumns A) = A := by
  funext i j
  exact cumulativeColumns_step A i j

lemma cumulativeColumns_isInterlacing {n : ℕ} (A : ASMatrix n) :
    IsInterlacingPattern (cumulativeColumns A.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r j
    refine Fin.cases ?_ (fun i => ?_) r
    · exact Or.inl rfl
    · exact A.property.2.2.1 j i
  · intro j
    rfl
  · intro j
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      rw [show Fin.last (n + 1) = (Fin.last n).succ by rfl]
      rw [cumulativeColumns_succ]
      unfold colPartialSum
      rw [show Finset.univ.filter (fun i : Fin (n + 1) => i ≤ Fin.last n) =
          Finset.univ by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (Fin.le_last i)]
      exact A.property.2.2.2.2 j
  · simpa only [patternMatrix_cumulativeColumns] using A.property.2.1
  · simpa only [patternMatrix_cumulativeColumns] using A.property.2.2.2.1

lemma colPartialSum_patternMatrix {n : ℕ} (C : Fin (n + 1) → Fin n → ℤ)
    (j k : Fin n) :
    colPartialSum (patternMatrix C) j k = C k.succ j - C 0 j := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    induction k using Fin.induction with
    | zero =>
      unfold colPartialSum
      rw [show Finset.univ.filter (fun r : Fin (n + 1) => r ≤ 0) = {0} by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          apply Fin.ext
          exact Nat.eq_zero_of_le_zero h
        · intro h
          subst r
          exact le_rfl]
      simp [patternMatrix]
    | succ i ih =>
      unfold colPartialSum at ih ⊢
      rw [show Finset.univ.filter (fun r : Fin (n + 1) => r ≤ Fin.succ i) =
          insert (Fin.succ i)
            (Finset.univ.filter (fun r : Fin (n + 1) => r ≤ i.castSucc)) by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        simp only [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        omega]
      rw [Finset.sum_insert]
      · rw [ih]
        simp only [patternMatrix, Fin.castSucc_succ]
        ring
      · simp

lemma sum_patternMatrix_col {n : ℕ} (C : Fin (n + 1) → Fin n → ℤ) (j : Fin n) :
    (∑ i, patternMatrix C i j) = C (Fin.last n) j - C 0 j := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [show Fin.last (n + 1) = (Fin.last n).succ by rfl]
    rw [← colPartialSum_patternMatrix C j (Fin.last n)]
    unfold colPartialSum
    rw [show Finset.univ.filter (fun i : Fin (n + 1) => i ≤ Fin.last n) =
        Finset.univ by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Fin.le_last i)]

lemma patternMatrix_isAlternating {n : ℕ} (C : InterlacingPattern n) :
    IsAlternatingSignMatrix (patternMatrix C.1) := by
  refine ⟨?_, C.property.2.2.2.1, ?_, C.property.2.2.2.2, ?_⟩
  · intro i j
    rcases C.property.1 i.succ j with hnext | hnext <;>
      rcases C.property.1 i.castSucc j with hprev | hprev <;>
      simp [patternMatrix, hnext, hprev]
  · intro j k
    rw [colPartialSum_patternMatrix, C.property.2.1 j, sub_zero]
    exact C.property.1 k.succ j
  · intro j
    rw [sum_patternMatrix_col, C.property.2.1 j, C.property.2.2.1 j]
    norm_num

lemma cumulativeColumns_patternMatrix {n : ℕ} (C : InterlacingPattern n) :
    cumulativeColumns (patternMatrix C.1) = C.1 := by
  funext r j
  refine Fin.cases ?_ (fun k => ?_) r
  · exact (C.property.2.1 j).symm
  · rw [cumulativeColumns_succ, colPartialSum_patternMatrix, C.property.2.1 j, sub_zero]

def asmEquivInterlacing (n : ℕ) : ASMatrix n ≃ InterlacingPattern n where
  toFun A := ⟨cumulativeColumns A.1, cumulativeColumns_isInterlacing A⟩
  invFun C := ⟨patternMatrix C.1, patternMatrix_isAlternating C⟩
  left_inv A := by
    apply Subtype.ext
    exact patternMatrix_cumulativeColumns A.1
  right_inv C := by
    apply Subtype.ext
    exact cumulativeColumns_patternMatrix C

instance instFiniteInterlacingPattern (n : ℕ) : Finite (InterlacingPattern n) :=
  Finite.of_injective (asmEquivInterlacing n).symm (asmEquivInterlacing n).symm.injective

noncomputable instance instFintypeInterlacingPattern (n : ℕ) :
    Fintype (InterlacingPattern n) :=
  Fintype.ofFinite (InterlacingPattern n)

lemma natCard_asMatrix_eq_interlacingCard (n : ℕ) :
    Nat.card (ASMatrix n) = Fintype.card (InterlacingPattern n) := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (asmEquivInterlacing n)

lemma factorial_step_ratio_prod (n : ℕ) :
    (∏ k ∈ Finset.range n,
        (Nat.factorial (n + k) : ℚ) / (Nat.factorial (n + k + 1) : ℚ)) =
      (Nat.factorial n : ℚ) / (Nat.factorial (2 * n) : ℚ) := by
  calc
    (∏ k ∈ Finset.range n,
        (Nat.factorial (n + k) : ℚ) / (Nat.factorial (n + k + 1) : ℚ)) =
        ∏ k ∈ Finset.range n, (1 : ℚ) / (n + k + 1 : ℕ) := by
          apply Finset.prod_congr rfl
          intro k hk
          rw [show n + k + 1 = (n + k).succ by omega, Nat.factorial_succ]
          push_cast
          field_simp [Nat.factorial_ne_zero]
    _ = (1 : ℚ) / ((n + 1).ascFactorial n : ℕ) := by
      rw [Finset.prod_div_distrib]
      simp only [Finset.prod_const_one, one_div]
      congr 1
      rw [← Nat.cast_prod]
      norm_cast
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.ascFactorial_eq_prod_range (n + 1) n).symm
    _ = (Nat.factorial n : ℚ) / (Nat.factorial (2 * n) : ℚ) := by
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      norm_num only [one_mul]
      norm_cast
      simpa [two_mul] using (Nat.factorial_mul_ascFactorial n n).symm

lemma robbinsProduct_succ (n : ℕ) :
    robbinsProduct (n + 1) =
      robbinsProduct n *
        ((Nat.factorial (3 * n + 1) : ℚ) * Nat.factorial n) /
        ((Nat.factorial (2 * n + 1) : ℚ) * Nat.factorial (2 * n)) := by
  unfold robbinsProduct
  rw [Finset.prod_range_succ]
  rw [show (∏ k ∈ Finset.range n,
      (Nat.factorial (3 * k + 1) : ℚ) / (Nat.factorial (n + 1 + k) : ℚ)) =
      (∏ k ∈ Finset.range n,
        (Nat.factorial (3 * k + 1) : ℚ) / (Nat.factorial (n + k) : ℚ)) *
      (∏ k ∈ Finset.range n,
        (Nat.factorial (n + k) : ℚ) / (Nat.factorial (n + k + 1) : ℚ)) by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    rw [show n + 1 + k = n + k + 1 by omega]
    field_simp [Nat.factorial_ne_zero]]
  rw [factorial_step_ratio_prod]
  rw [show n + 1 + n = 2 * n + 1 by omega]
  ring

noncomputable def interlacingCount (n : ℕ) : ℕ :=
  Fintype.card (InterlacingPattern n)

lemma interlacingCount_eq_asmCount (n : ℕ) : interlacingCount n = asmCount n := by
  calc
    interlacingCount n = Nat.card (ASMatrix n) :=
      (natCard_asMatrix_eq_interlacingCard n).symm
    _ = asmCount n := natCard_asMatrix_eq_asmCount n

@[simp]
lemma asmCount_zero : asmCount 0 = 1 := by
  decide

@[simp]
lemma interlacingCount_zero : interlacingCount 0 = 1 := by
  rw [interlacingCount_eq_asmCount, asmCount_zero]

def InterlacingCountRecurrence : Prop :=
  ∀ n : ℕ,
    interlacingCount (n + 1) * Nat.factorial (2 * n + 1) * Nat.factorial (2 * n) =
      interlacingCount n * Nat.factorial (3 * n + 1) * Nat.factorial n

lemma alternating_sign_matrix_count_of_recurrence (hrec : InterlacingCountRecurrence) (n : ℕ) :
    (Nat.card (ASMatrix n) : ℚ) = robbinsProduct n := by
  rw [natCard_asMatrix_eq_interlacingCard]
  change (interlacingCount n : ℚ) = robbinsProduct n
  induction n with
  | zero =>
    rw [interlacingCount_zero]
    norm_num [robbinsProduct]
  | succ n ih =>
    have hden :
        ((Nat.factorial (2 * n + 1) : ℚ) * Nat.factorial (2 * n)) ≠ 0 := by
      positivity
    have hstep :
        (interlacingCount (n + 1) : ℚ) =
          (interlacingCount n : ℚ) *
            ((Nat.factorial (3 * n + 1) : ℚ) * Nat.factorial n) /
            ((Nat.factorial (2 * n + 1) : ℚ) * Nat.factorial (2 * n)) := by
      apply (eq_div_iff hden).2
      norm_cast
      simpa [Nat.mul_assoc] using hrec n
    rw [hstep, ih, robbinsProduct_succ]

lemma one_hot_eq_zero {m : ℕ} (f : Fin m → ℤ)
    (hvals : ∀ j, f j = 0 ∨ f j = 1) (hsum : ∑ j, f j = 1)
    {k : Fin m} (hk : f k = 1) {j : Fin m} (hjk : j ≠ k) : f j = 0 := by
  have hnonneg : ∀ x ∈ (Finset.univ.erase k), 0 ≤ f x := by
    intro x hx
    rcases hvals x with hx0 | hx1 <;> omega
  have herase : ∑ x ∈ Finset.univ.erase k, f x = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
    rw [hk, hsum] at hsplit
    linarith
  exact ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 herase j (by simp [hjk]))

lemma firstStage_sum {n : ℕ} (C : InterlacingPattern (n + 1)) :
    ∑ j, C.1 1 j = 1 := by
  have h := C.property.2.2.2.2 (0 : Fin (n + 1))
  simp only [patternMatrix] at h
  calc
    (∑ j, C.1 1 j) = ∑ j, (C.1 1 j - C.1 0 j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [C.property.2.1 j]
      ring
    _ = 1 := h

def TopRefinedPattern (n : ℕ) (k : Fin (n + 1)) :=
  { C : InterlacingPattern (n + 1) // C.1 1 k = 1 }

noncomputable instance instFintypeTopRefinedPattern (n : ℕ) (k : Fin (n + 1)) :
    Fintype (TopRefinedPattern n k) :=
  Fintype.subtype
    (Finset.univ.filter fun C : InterlacingPattern (n + 1) => C.1 1 k = 1)
    (by simp)

noncomputable def topRefinedCount (n : ℕ) (k : Fin (n + 1)) : ℕ :=
  Fintype.card (TopRefinedPattern n k)

lemma firstStage_eq_zero_of_ne {n : ℕ} (C : InterlacingPattern (n + 1))
    {k j : Fin (n + 1)} (hk : C.1 1 k = 1) (hjk : j ≠ k) : C.1 1 j = 0 := by
  apply one_hot_eq_zero (fun j => C.1 1 j) (fun j => C.property.1 1 j)
    (firstStage_sum C) hk hjk

lemma rowPartialSum_zero {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (i : Fin (m + 1)) : rowPartialSum A i 0 = A i 0 := by
  unfold rowPartialSum
  rw [show Finset.univ.filter (fun j : Fin (m + 1) => j ≤ 0) = {0} by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero h
    · intro h
      subst j
      exact le_rfl]
  simp

lemma refined_firstColumn_eq_one {n : ℕ} (C : TopRefinedPattern n 0)
    (r : Fin (n + 1)) : C.1.1 r.succ 0 = 1 := by
  induction r using Fin.induction with
  | zero => exact C.property
  | succ i ih =>
    have hprefix := C.1.property.2.2.2.1 i.succ (0 : Fin (n + 1))
    rw [rowPartialSum_zero] at hprefix
    simp only [patternMatrix, Fin.castSucc_succ] at hprefix
    rcases hprefix with hzero | hone <;>
      rcases C.1.property.1 i.succ.succ 0 with hnext0 | hnext1 <;>
      omega

lemma rowPartialSum_tail {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i k : Fin n) (hzero : A i.succ 0 = 0) :
    rowPartialSum (fun r c => A r.succ c.succ) i k =
      rowPartialSum A i.succ k.succ := by
  unfold rowPartialSum
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  simp [hzero]

def dropTopLeftData {n : ℕ} (C : TopRefinedPattern n 0) :
    Fin (n + 1) → Fin n → ℤ :=
  fun r j => C.1.1 r.succ j.succ

@[simp]
lemma patternMatrix_dropTopLeftData {n : ℕ} (C : TopRefinedPattern n 0)
    (i j : Fin n) :
    patternMatrix (dropTopLeftData C) i j = patternMatrix C.1.1 i.succ j.succ := by
  simp [patternMatrix, dropTopLeftData, Fin.castSucc_succ]

def dropTopLeftPattern {n : ℕ} (C : TopRefinedPattern n 0) : InterlacingPattern n :=
  ⟨dropTopLeftData C, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r j
      exact C.1.property.1 r.succ j.succ
    · intro j
      apply firstStage_eq_zero_of_ne C.1 C.property
      exact Fin.succ_ne_zero j
    · intro j
      simpa [dropTopLeftData] using C.1.property.2.2.1 j.succ
    · intro i k
      change IsZeroOrOne
        (rowPartialSum (fun r c => patternMatrix C.1.1 r.succ c.succ) i k)
      rw [rowPartialSum_tail (patternMatrix C.1.1) i k]
      · exact C.1.property.2.2.2.1 i.succ k.succ
      · rw [show patternMatrix C.1.1 i.succ 0 =
            C.1.1 i.succ.succ 0 - C.1.1 i.castSucc.succ 0 by
          simp [patternMatrix, Fin.castSucc_succ]]
        rw [refined_firstColumn_eq_one C i.succ,
          refined_firstColumn_eq_one C i.castSucc]
        ring
    · intro i
      have h := C.1.property.2.2.2.2 i.succ
      rw [Fin.sum_univ_succ] at h
      have hzero : patternMatrix C.1.1 i.succ 0 = 0 := by
        rw [show patternMatrix C.1.1 i.succ 0 =
              C.1.1 i.succ.succ 0 - C.1.1 i.castSucc.succ 0 by
          simp [patternMatrix, Fin.castSucc_succ]]
        rw [refined_firstColumn_eq_one C i.succ,
          refined_firstColumn_eq_one C i.castSucc]
        ring
      rw [hzero, zero_add] at h
      simpa only [patternMatrix_dropTopLeftData] using h⟩

def liftTopLeftData {n : ℕ} (D : InterlacingPattern n) :
    Fin (n + 2) → Fin (n + 1) → ℤ :=
  Fin.cases (fun _ => 0) (fun r => Fin.cases 1 (fun j => D.1 r j))

@[simp]
lemma liftTopLeftData_zero {n : ℕ} (D : InterlacingPattern n) (j : Fin (n + 1)) :
    liftTopLeftData D 0 j = 0 :=
  rfl

@[simp]
lemma liftTopLeftData_succ_zero {n : ℕ} (D : InterlacingPattern n) (r : Fin (n + 1)) :
    liftTopLeftData D r.succ 0 = 1 :=
  rfl

@[simp]
lemma liftTopLeftData_succ_succ {n : ℕ} (D : InterlacingPattern n)
    (r : Fin (n + 1)) (j : Fin n) :
    liftTopLeftData D r.succ j.succ = D.1 r j :=
  rfl

@[simp]
lemma patternMatrix_liftTopLeftData_zero_zero {n : ℕ} (D : InterlacingPattern n) :
    patternMatrix (liftTopLeftData D) 0 0 = 1 := by
  change (1 : ℤ) - 0 = 1
  norm_num

@[simp]
lemma patternMatrix_liftTopLeftData_zero_succ {n : ℕ} (D : InterlacingPattern n)
    (j : Fin n) : patternMatrix (liftTopLeftData D) 0 j.succ = 0 := by
  change D.1 0 j - 0 = 0
  rw [D.property.2.1 j]
  norm_num

@[simp]
lemma patternMatrix_liftTopLeftData_succ_zero {n : ℕ} (D : InterlacingPattern n)
    (i : Fin n) : patternMatrix (liftTopLeftData D) i.succ 0 = 0 := by
  simp [patternMatrix, Fin.castSucc_succ]

@[simp]
lemma patternMatrix_liftTopLeftData_succ_succ {n : ℕ} (D : InterlacingPattern n)
    (i j : Fin n) :
    patternMatrix (liftTopLeftData D) i.succ j.succ = patternMatrix D.1 i j := by
  simp [patternMatrix, Fin.castSucc_succ]

lemma rowPartialSum_liftTopLeftData_zero {n : ℕ} (D : InterlacingPattern n)
    (k : Fin (n + 1)) :
    rowPartialSum (patternMatrix (liftTopLeftData D)) 0 k = 1 := by
  unfold rowPartialSum
  rw [Finset.sum_eq_single 0]
  · exact patternMatrix_liftTopLeftData_zero_zero D
  · intro j hj hj0
    obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero hj0
    exact patternMatrix_liftTopLeftData_zero_succ D j
  · simp

def liftTopLeftPattern {n : ℕ} (D : InterlacingPattern n) : TopRefinedPattern n 0 :=
  ⟨⟨liftTopLeftData D, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r j
      refine Fin.cases ?_ (fun r => ?_) r
      · exact Or.inl rfl
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact Or.inr rfl
        · exact D.property.1 r j
    · intro j
      exact liftTopLeftData_zero D j
    · intro j
      rw [show Fin.last (n + 1) = (Fin.last n).succ by rfl]
      refine Fin.cases ?_ (fun j => ?_) j
      · exact liftTopLeftData_succ_zero D (Fin.last n)
      · simpa only [liftTopLeftData_succ_succ] using D.property.2.2.1 j
    · intro i k
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Or.inr (rowPartialSum_liftTopLeftData_zero D k)
      · refine Fin.cases ?_ (fun k => ?_) k
        · rw [rowPartialSum_zero, patternMatrix_liftTopLeftData_succ_zero]
          exact Or.inl rfl
        · rw [← rowPartialSum_tail (patternMatrix (liftTopLeftData D)) i k]
          · simpa only [patternMatrix_liftTopLeftData_succ_succ] using
              D.property.2.2.2.1 i k
          · exact patternMatrix_liftTopLeftData_succ_zero D i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.sum_univ_succ]
        simp
      · rw [Fin.sum_univ_succ]
        simpa only [patternMatrix_liftTopLeftData_succ_zero, zero_add,
          patternMatrix_liftTopLeftData_succ_succ] using D.property.2.2.2.2 i⟩,
    by rfl⟩

@[simp]
lemma dropTopLeftPattern_liftTopLeftPattern {n : ℕ} (D : InterlacingPattern n) :
    dropTopLeftPattern (liftTopLeftPattern D) = D := by
  apply Subtype.ext
  funext r j
  rfl

@[simp]
lemma liftTopLeftPattern_dropTopLeftPattern {n : ℕ} (C : TopRefinedPattern n 0) :
    liftTopLeftPattern (dropTopLeftPattern C) = C := by
  apply Subtype.ext
  apply Subtype.ext
  funext r j
  change liftTopLeftData (dropTopLeftPattern C) r j = C.1.1 r j
  refine Fin.cases ?_ (fun r => ?_) r
  · simpa only [liftTopLeftData_zero] using (C.1.property.2.1 j).symm
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [liftTopLeftData_succ_zero] using
        (refined_firstColumn_eq_one C r).symm
    · rfl

def topLeftRefinedEquiv (n : ℕ) : TopRefinedPattern n 0 ≃ InterlacingPattern n where
  toFun := dropTopLeftPattern
  invFun := liftTopLeftPattern
  left_inv := liftTopLeftPattern_dropTopLeftPattern
  right_inv := dropTopLeftPattern_liftTopLeftPattern

lemma topRefinedCount_zero_eq_interlacingCount (n : ℕ) :
    topRefinedCount n 0 = interlacingCount n := by
  exact Fintype.card_congr (topLeftRefinedEquiv n)

end Submission.Helpers
