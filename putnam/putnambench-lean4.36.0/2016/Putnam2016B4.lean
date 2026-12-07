import Mathlib

open Real Set Nat

-- (fun n : ℕ => (2 * n)! / (4 ^ n * (n)!))

namespace Putnam2016B4

open scoped BigOperators

abbrev BitMat (m : ℕ) := Fin m × Fin m → Fin 2

def bitVal (b : Fin 2) : ℝ := (b : ℕ)

def bitMatrix {m : ℕ} (A : BitMat m) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => bitVal (A (i, j))

def skewBitMatrix {m : ℕ} (A : BitMat m) : Matrix (Fin m) (Fin m) ℝ :=
  bitMatrix A - (bitMatrix A).transpose

@[simp] private theorem bitMatrix_apply {m : ℕ} (A : BitMat m) (i j : Fin m) :
    bitMatrix A i j = bitVal (A (i, j)) := rfl

@[simp] private theorem skewBitMatrix_apply {m : ℕ} (A : BitMat m) (i j : Fin m) :
    skewBitMatrix A i j = bitVal (A (i, j)) - bitVal (A (j, i)) := rfl

@[simp] private theorem skewBitMatrix_apply_self {m : ℕ} (A : BitMat m) (i : Fin m) :
    skewBitMatrix A i i = 0 := by
  simp

noncomputable def avgSkewDet (m : ℕ) : ℝ :=
  𝔼 A : BitMat m, (skewBitMatrix A).det

private theorem fintype_expect_prod {α β M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] [Module ℚ≥0 M] (f : α × β → M) :
    (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  simpa using
    (Finset.expect_product (Finset.univ : Finset α) (Finset.univ : Finset β) f)

private noncomputable def restrictSetEquiv {ι α : Type*} (s : Set ι)
    [DecidablePred (· ∈ s)] :
    (ι → α) ≃ (s → α) × ({i : ι // i ∉ s} → α) where
  toFun f := (fun i => f i.1, fun i => f i.1)
  invFun p i := if h : i ∈ s then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv f := by
    ext i
    by_cases h : i ∈ s <;> simp [h]
  right_inv p := by
    ext i
    · simp [i.2]
    · simp [i.2]

private theorem expect_restrictSet_mul {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α]
    [Nonempty α] (s : Set ι) [DecidablePred (· ∈ s)]
    (F : (s → α) → ℝ) (G : ({i : ι // i ∉ s} → α) → ℝ) :
    (𝔼 f : ι → α, F (fun i : s => f i.1) * G (fun i : {i : ι // i ∉ s} => f i.1)) =
      (𝔼 x : s → α, F x) * (𝔼 y : {i : ι // i ∉ s} → α, G y) := by
  rw [Fintype.expect_equiv (restrictSetEquiv s)
    (fun f : ι → α => F (fun i : s => f i.1) * G (fun i : {i : ι // i ∉ s} => f i.1))
    (fun p : (s → α) × ({i : ι // i ∉ s} → α) => F p.1 * G p.2)]
  · rw [fintype_expect_prod]
    exact (Finset.expect_mul_expect (Finset.univ : Finset (s → α))
      (Finset.univ : Finset ({i : ι // i ∉ s} → α)) F G).symm
  · intro f
    simp [restrictSetEquiv]

private theorem expect_restrictSet {ι α M : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype α] [Nonempty α] [AddCommMonoid M] [Module ℚ≥0 M]
    (s : Set ι) [DecidablePred (· ∈ s)] (F : (s → α) → M) :
    (𝔼 f : ι → α, F (fun i : s => f i.1)) = 𝔼 x : s → α, F x := by
  rw [Fintype.expect_equiv (restrictSetEquiv s)
    (fun f : ι → α => F (fun i : s => f i.1))
    (fun p : (s → α) × ({i : ι // i ∉ s} → α) => F p.1)]
  · rw [fintype_expect_prod]
    simp
  · intro f
    simp [restrictSetEquiv]

set_option maxHeartbeats 800000 in
private theorem expect_comp_embedding {ι κ α M : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
    [Fintype κ] [Fintype α] [Nonempty α] [AddCommMonoid M] [Module ℚ≥0 M]
    (e : κ ↪ ι) (F : (κ → α) → M) :
    (𝔼 f : ι → α, F (fun k => f (e k))) = 𝔼 g : κ → α, F g := by
  classical
  letI : Fintype (Set.range (⇑e)) := Set.fintypeRange (⇑e)
  let er : κ ≃ Set.range e := Equiv.ofInjective e e.injective
  rw [expect_restrictSet (s := Set.range e)
    (F := fun r : Set.range e → α => F (fun k => r ⟨e k, ⟨k, rfl⟩⟩))]
  rw [Fintype.expect_equiv (Equiv.arrowCongr er (Equiv.refl α))
    (fun g : κ → α => F g)
    (fun r : Set.range e → α => F (fun k => r ⟨e k, ⟨k, rfl⟩⟩))]
  · apply Finset.expect_congr
    · ext x
      simp
    · intro x hx
      rfl
  · intro g
    congr
    ext k
    change g k = g (er.symm ⟨e k, ⟨k, rfl⟩⟩)
    congr 1
    change k = er.symm (er k)
    rw [er.symm_apply_apply]

private theorem bit_pair_same_expect :
    (𝔼 p : Fin 2 × Fin 2, (bitVal p.1 - bitVal p.2) * (bitVal p.2 - bitVal p.1)) =
      (-1 / 2 : ℝ) := by
  rw [fintype_expect_prod]
  norm_num [Fintype.expect_eq_sum_div_card, bitVal, Fin.sum_univ_two]

private theorem bit_pair_diff_expect :
    (𝔼 p : Fin 2 × Fin 2, (bitVal p.1 - bitVal p.2)) = (0 : ℝ) := by
  rw [fintype_expect_prod]
  norm_num [Fintype.expect_eq_sum_div_card, bitVal, Fin.sum_univ_two]

private def finTwoFunEquiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext <;> simp

private theorem bit_fun_pair_same_expect :
    (Finset.univ.expect fun g : Fin 2 → Fin 2 =>
        (bitVal (g 0) - bitVal (g 1)) * (bitVal (g 1) - bitVal (g 0))) =
      (-1 / 2 : ℝ) := by
  rw [Fintype.expect_equiv finTwoFunEquiv
    (fun g : Fin 2 → Fin 2 =>
      (bitVal (g 0) - bitVal (g 1)) * (bitVal (g 1) - bitVal (g 0)))
    (fun p : Fin 2 × Fin 2 =>
      (bitVal p.1 - bitVal p.2) * (bitVal p.2 - bitVal p.1))]
  · exact bit_pair_same_expect
  · intro g
    rfl

private theorem bit_fun_pair_diff_expect :
    (Finset.univ.expect fun g : Fin 2 → Fin 2 => bitVal (g 0) - bitVal (g 1)) =
      (0 : ℝ) := by
  rw [Fintype.expect_equiv finTwoFunEquiv
    (fun g : Fin 2 → Fin 2 => bitVal (g 0) - bitVal (g 1))
    (fun p : Fin 2 × Fin 2 => bitVal p.1 - bitVal p.2)]
  · exact bit_pair_diff_expect
  · intro g
    rfl

private def pairSet {m : ℕ} (j : Fin (m + 1)) :
    Set (Fin (m + 2) × Fin (m + 2)) :=
  {p | p = (0, Fin.succ j) ∨ p = (Fin.succ j, 0)}

private instance pairSet_decidableMem {m : ℕ} (j : Fin (m + 1)) (p : Fin (m + 2) × Fin (m + 2)) :
    Decidable (p ∈ pairSet j) :=
  inferInstanceAs (Decidable (p = (0, Fin.succ j) ∨ p = (Fin.succ j, 0)))

private noncomputable def pairSetEquiv {m : ℕ} (j : Fin (m + 1)) :
    Fin 2 ≃ pairSet j where
  toFun b :=
    if h : b = 0 then
      ⟨(0, Fin.succ j), Or.inl rfl⟩
    else
      ⟨(Fin.succ j, 0), Or.inr rfl⟩
  invFun p := if p.1 = (0, Fin.succ j) then 0 else 1
  left_inv b := by
    fin_cases b <;> simp
  right_inv p := by
    rcases p with ⟨p, hp⟩
    rcases hp with rfl | rfl
    · simp
    · simp [Fin.succ_ne_zero]

@[simp] private theorem pairSetEquiv_zero {m : ℕ} (j : Fin (m + 1)) :
    (pairSetEquiv j) 0 = ⟨(0, Fin.succ j), Or.inl rfl⟩ := by
  simp [pairSetEquiv]

@[simp] private theorem pairSetEquiv_one {m : ℕ} (j : Fin (m + 1)) :
    (pairSetEquiv j) 1 = ⟨(Fin.succ j, 0), Or.inr rfl⟩ := by
  simp [pairSetEquiv]

@[simp] private theorem pairSetEquiv_symm_zero {m : ℕ} (j : Fin (m + 1)) :
    (pairSetEquiv j).symm ⟨(0, Fin.succ j), Or.inl rfl⟩ = 0 := by
  simpa using (pairSetEquiv j).symm_apply_apply (0 : Fin 2)

@[simp] private theorem pairSetEquiv_symm_one {m : ℕ} (j : Fin (m + 1)) :
    (pairSetEquiv j).symm ⟨(Fin.succ j, 0), Or.inr rfl⟩ = 1 := by
  simpa using (pairSetEquiv j).symm_apply_apply (1 : Fin 2)

private noncomputable def pairDiff {m : ℕ} (j : Fin (m + 1)) (f : pairSet j → Fin 2) : ℝ :=
  bitVal (f ((pairSetEquiv j) 0)) - bitVal (f ((pairSetEquiv j) 1))

private noncomputable def pairReverseDiff {m : ℕ} (j : Fin (m + 1)) (f : pairSet j → Fin 2) : ℝ :=
  bitVal (f ((pairSetEquiv j) 1)) - bitVal (f ((pairSetEquiv j) 0))

private theorem pairSet_same_expect {m : ℕ} (j : Fin (m + 1)) [Fintype (pairSet j)] :
    (Finset.univ.expect fun f : pairSet j → Fin 2 => pairDiff j f * pairReverseDiff j f) =
      (-1 / 2 : ℝ) := by
  rw [← Fintype.expect_equiv (Equiv.arrowCongr (pairSetEquiv j) (Equiv.refl (Fin 2)))
    (fun g : Fin 2 → Fin 2 =>
      (bitVal (g 0) - bitVal (g 1)) * (bitVal (g 1) - bitVal (g 0)))
    (fun f : pairSet j → Fin 2 => pairDiff j f * pairReverseDiff j f)]
  · exact bit_fun_pair_same_expect
  · intro g
    simp [Equiv.arrowCongr, pairDiff, pairReverseDiff]

private theorem pairSet_diff_expect {m : ℕ} (j : Fin (m + 1)) [Fintype (pairSet j)] :
    (Finset.univ.expect fun f : pairSet j → Fin 2 => pairDiff j f) =
      (0 : ℝ) := by
  rw [← Fintype.expect_equiv (Equiv.arrowCongr (pairSetEquiv j) (Equiv.refl (Fin 2)))
    (fun g : Fin 2 → Fin 2 => bitVal (g 0) - bitVal (g 1))
    (fun f : pairSet j → Fin 2 => pairDiff j f)]
  · exact bit_fun_pair_diff_expect
  · intro g
    simp [Equiv.arrowCongr, pairDiff]

private theorem expect_pairDiff_mul {m : ℕ} (j : Fin (m + 1))
    (G : ({p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} → Fin 2) → ℝ) :
    (Finset.univ.expect fun A : BitMat (m + 2) =>
      pairDiff j (fun p : pairSet j => A p.1) *
        G (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1)) = 0 := by
  classical
  rw [expect_restrictSet_mul (s := pairSet j)
    (F := pairDiff j) (G := G)]
  rw [pairSet_diff_expect]
  simp

private theorem expect_pairProd_mul {m : ℕ} (j : Fin (m + 1))
    (G : ({p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} → Fin 2) → ℝ) :
    (Finset.univ.expect fun A : BitMat (m + 2) =>
      (pairDiff j (fun p : pairSet j => A p.1) *
          pairReverseDiff j (fun p : pairSet j => A p.1)) *
        G (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1)) =
      (-1 / 2 : ℝ) *
        (Finset.univ.expect fun R : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} → Fin 2 =>
          G R) := by
  classical
  rw [expect_restrictSet_mul (s := pairSet j)
    (F := fun f : pairSet j → Fin 2 => pairDiff j f * pairReverseDiff j f) (G := G)]
  rw [pairSet_same_expect]

private def removeTwoMap {m : ℕ} (j : Fin (m + 1)) (i : Fin m) : Fin (m + 2) :=
  Fin.succ (j.succAbove i)

private theorem removeTwoMap_injective {m : ℕ} (j : Fin (m + 1)) :
    Function.Injective (removeTwoMap j) := by
  intro a b h
  exact Fin.succAbove_right_injective (Fin.succ_injective _ h)

private theorem removeTwoMap_ne_zero {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    removeTwoMap j i ≠ 0 := by
  simp [removeTwoMap]

private theorem removeTwoMap_ne_succ {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    removeTwoMap j i ≠ Fin.succ j := by
  intro h
  exact Fin.succAbove_ne j i (Fin.succ_injective _ h)

private def removeTwoBitMat {m : ℕ} (A : BitMat (m + 2)) (j : Fin (m + 1)) :
    BitMat m :=
  fun p => A (removeTwoMap j p.1, removeTwoMap j p.2)

private def removeTwoCoordEmbedding {m : ℕ} (j : Fin (m + 1)) :
    (Fin m × Fin m) ↪ {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} where
  toFun p := by
    refine ⟨(removeTwoMap j p.1, removeTwoMap j p.2), ?_⟩
    intro hp
    rcases hp with h | h
    · exact removeTwoMap_ne_zero j p.1 (Prod.ext_iff.mp h).1
    · exact removeTwoMap_ne_succ j p.1 (Prod.ext_iff.mp h).1
  inj' p q h := by
    apply Prod.ext
    · exact removeTwoMap_injective j (congr_arg (fun x => x.1.1) h)
    · exact removeTwoMap_injective j (congr_arg (fun x => x.1.2) h)

private def removeTwoRestBitMat {m : ℕ} (j : Fin (m + 1))
    (R : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} → Fin 2) : BitMat m :=
  fun p => R (removeTwoCoordEmbedding j p)

private theorem expect_removeTwo_rest_det {m : ℕ} (j : Fin (m + 1)) :
    (Finset.univ.expect fun R : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} → Fin 2 =>
      (skewBitMatrix (removeTwoRestBitMat j R)).det) = avgSkewDet m := by
  simpa [avgSkewDet, removeTwoRestBitMat, removeTwoCoordEmbedding] using!
    (expect_comp_embedding (removeTwoCoordEmbedding j)
      (F := fun B : BitMat m => (skewBitMatrix B).det))

private def firstRowTerm {m : ℕ} (A : BitMat (m + 2)) (j : Fin (m + 1)) : ℝ :=
  (-1 : ℝ) ^ ((Fin.succ j : Fin (m + 2)) : ℕ) *
    skewBitMatrix A 0 (Fin.succ j) *
      ((skewBitMatrix A).submatrix Fin.succ (Fin.succ j).succAbove).det

private theorem det_expand_first_row {m : ℕ} (A : BitMat (m + 2)) :
    (skewBitMatrix A).det = ∑ j : Fin (m + 1), firstRowTerm A j := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_succ]
  simp [firstRowTerm]

private theorem diagonal_second_minor_eq {m : ℕ} (A : BitMat (m + 2)) (j : Fin (m + 1)) :
    (((skewBitMatrix A).submatrix Fin.succ (Fin.succ j).succAbove).submatrix
        j.succAbove Fin.succ) =
      skewBitMatrix (removeTwoBitMat A j) := by
  ext a b
  simp [removeTwoBitMat, removeTwoMap]

private def diagonalContribution {m : ℕ} (A : BitMat (m + 2)) (j : Fin (m + 1)) : ℝ :=
  (-1 : ℝ) ^ ((Fin.succ j : Fin (m + 2)) : ℕ) *
    skewBitMatrix A 0 (Fin.succ j) *
      ((-1 : ℝ) ^ (j : ℕ) *
        skewBitMatrix A (Fin.succ j) 0 *
          (skewBitMatrix (removeTwoBitMat A j)).det)

private theorem diagonalContribution_eq {m : ℕ} (A : BitMat (m + 2)) (j : Fin (m + 1)) :
    diagonalContribution A j =
      -((pairDiff j (fun p : pairSet j => A p.1) *
          pairReverseDiff j (fun p : pairSet j => A p.1)) *
        (skewBitMatrix (removeTwoBitMat A j)).det) := by
  have hpow2 : (-1 : ℝ) ^ ((j : ℕ) * 2) = 1 := by
    rw [mul_comm]
    simp [two_mul]
  simp [diagonalContribution, pairDiff, pairReverseDiff]
  ring_nf
  rw [hpow2]
  ring

private theorem expect_diagonalContribution {m : ℕ} (j : Fin (m + 1)) :
    (Finset.univ.expect fun A : BitMat (m + 2) => diagonalContribution A j) =
      (1 / 2 : ℝ) * avgSkewDet m := by
  rw [Finset.expect_congr rfl (fun A _ => diagonalContribution_eq A j)]
  rw [Finset.expect_neg_distrib]
  rw [show
      (Finset.univ.expect fun A : BitMat (m + 2) =>
        ((pairDiff j fun p : pairSet j => A p.1) *
            pairReverseDiff j fun p : pairSet j => A p.1) *
          (skewBitMatrix (removeTwoBitMat A j)).det) =
      (Finset.univ.expect fun A : BitMat (m + 2) =>
        ((pairDiff j fun p : pairSet j => A p.1) *
            pairReverseDiff j fun p : pairSet j => A p.1) *
          (skewBitMatrix
            (removeTwoRestBitMat j
              (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1))).det) by
        apply Finset.expect_congr rfl
        intro A hA
        congr 1]
  rw [expect_pairProd_mul (j := j)
    (G := fun R => (skewBitMatrix (removeTwoRestBitMat j R)).det)]
  rw [expect_removeTwo_rest_det]
  ring

private noncomputable def fillPair {m : ℕ} (j : Fin (m + 1))
    (R : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} → Fin 2) :
    BitMat (m + 2) := by
  classical
  exact fun p => if h : p ∈ pairSet j then 0 else R ⟨p, h⟩

private theorem not_mem_pairSet_of_fst_ne_zero_ne_succ {m : ℕ} (j : Fin (m + 1))
    {p : Fin (m + 2) × Fin (m + 2)} (h0 : p.1 ≠ 0) (hj : p.1 ≠ Fin.succ j) :
    p ∉ pairSet j := by
  intro hp
  rcases hp with rfl | rfl
  · exact h0 rfl
  · exact hj rfl

private theorem not_mem_pairSet_of_snd_ne_zero_ne_succ {m : ℕ} (j : Fin (m + 1))
    {p : Fin (m + 2) × Fin (m + 2)} (h0 : p.2 ≠ 0) (hj : p.2 ≠ Fin.succ j) :
    p ∉ pairSet j := by
  intro hp
  rcases hp with rfl | rfl
  · exact hj rfl
  · exact h0 rfl

private theorem not_mem_pairSet_succ_succAbove {m : ℕ} (j k : Fin (m + 1)) (hk : k ≠ 0) :
    ((Fin.succ j, (Fin.succ j).succAbove k) :
      Fin (m + 2) × Fin (m + 2)) ∉ pairSet j := by
  refine not_mem_pairSet_of_snd_ne_zero_ne_succ j ?_ ?_
  · exact Fin.succAbove_ne_zero (Fin.succ j) hk
  · exact Fin.succAbove_ne (Fin.succ j) k

private theorem not_mem_pairSet_succAbove_succ {m : ℕ} (j k : Fin (m + 1)) (hk : k ≠ 0) :
    (((Fin.succ j).succAbove k, Fin.succ j) :
      Fin (m + 2) × Fin (m + 2)) ∉ pairSet j := by
  refine not_mem_pairSet_of_fst_ne_zero_ne_succ j ?_ ?_
  · exact Fin.succAbove_ne_zero (Fin.succ j) hk
  · exact Fin.succAbove_ne (Fin.succ j) k

@[simp] private theorem fillPair_removeTwo_left {m : ℕ} (j : Fin (m + 1))
    (R : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} → Fin 2)
    (a : Fin m) (b : Fin (m + 2)) :
    fillPair j R (removeTwoMap j a, b) =
      R ⟨(removeTwoMap j a, b),
        not_mem_pairSet_of_fst_ne_zero_ne_succ (p := (removeTwoMap j a, b)) j
          (removeTwoMap_ne_zero j a) (removeTwoMap_ne_succ j a)⟩ := by
  simp [fillPair,
    not_mem_pairSet_of_fst_ne_zero_ne_succ (p := (removeTwoMap j a, b)) j
      (removeTwoMap_ne_zero j a) (removeTwoMap_ne_succ j a)]

@[simp] private theorem fillPair_removeTwo_right {m : ℕ} (j : Fin (m + 1))
    (R : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} → Fin 2)
    (a : Fin m) (b : Fin (m + 2)) :
    fillPair j R (b, removeTwoMap j a) =
      R ⟨(b, removeTwoMap j a),
        not_mem_pairSet_of_snd_ne_zero_ne_succ (p := (b, removeTwoMap j a)) j
          (removeTwoMap_ne_zero j a) (removeTwoMap_ne_succ j a)⟩ := by
  simp [fillPair,
    not_mem_pairSet_of_snd_ne_zero_ne_succ (p := (b, removeTwoMap j a)) j
      (removeTwoMap_ne_zero j a) (removeTwoMap_ne_succ j a)]

private noncomputable def minorTerm {m : ℕ} (A : BitMat (m + 2))
    (j k : Fin (m + 1)) : ℝ :=
  (-1 : ℝ) ^ ((Fin.succ j : Fin (m + 2)) : ℕ) *
    skewBitMatrix A 0 (Fin.succ j) *
      ((-1 : ℝ) ^ ((j : ℕ) + (k : ℕ)) *
        ((skewBitMatrix A).submatrix Fin.succ (Fin.succ j).succAbove) j k *
          (((skewBitMatrix A).submatrix Fin.succ (Fin.succ j).succAbove).submatrix
            j.succAbove k.succAbove).det)

private theorem firstRowTerm_eq_sum_minorTerm {m : ℕ} (A : BitMat (m + 2))
    (j : Fin (m + 1)) :
    firstRowTerm A j = ∑ k : Fin (m + 1), minorTerm A j k := by
  unfold firstRowTerm minorTerm
  rw [Matrix.det_succ_row
    (((skewBitMatrix A).submatrix Fin.succ (Fin.succ j).succAbove)) j]
  rw [Finset.mul_sum]

private theorem minorTerm_zero_eq_diagonalContribution {m : ℕ} (A : BitMat (m + 2))
    (j : Fin (m + 1)) :
  minorTerm A j 0 = diagonalContribution A j := by
  unfold minorTerm diagonalContribution
  simp only [Fin.val_zero, add_zero, Fin.succAbove_zero]
  rw [diagonal_second_minor_eq]
  simp

private noncomputable def offDiagonalRestTerm {m : ℕ} (j k : Fin (m + 1))
    (R : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} → Fin 2) : ℝ :=
  (-1 : ℝ) ^ ((Fin.succ j : Fin (m + 2)) : ℕ) *
    ((-1 : ℝ) ^ ((j : ℕ) + (k : ℕ)) *
      ((skewBitMatrix (fillPair j R)).submatrix Fin.succ (Fin.succ j).succAbove) j k *
        (((skewBitMatrix (fillPair j R)).submatrix Fin.succ (Fin.succ j).succAbove).submatrix
          j.succAbove k.succAbove).det)

private theorem minor_submatrix_fillPair_eq {m : ℕ} (A : BitMat (m + 2))
    (j k : Fin (m + 1)) :
    (((skewBitMatrix A).submatrix Fin.succ (Fin.succ j).succAbove).submatrix
        j.succAbove k.succAbove) =
      (((skewBitMatrix
          (fillPair j
            (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1))).submatrix
          Fin.succ (Fin.succ j).succAbove).submatrix j.succAbove k.succAbove) := by
  ext a b
  have hleft :
      fillPair j
          (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1)
          ((j.succAbove a).succ, j.succ.succAbove (k.succAbove b)) =
        A ((j.succAbove a).succ, j.succ.succAbove (k.succAbove b)) := by
    change fillPair j
        (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1)
        (removeTwoMap j a, j.succ.succAbove (k.succAbove b)) =
      A (removeTwoMap j a, j.succ.succAbove (k.succAbove b))
    rw [fillPair_removeTwo_left]
  have hright :
      fillPair j
          (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1)
          (j.succ.succAbove (k.succAbove b), (j.succAbove a).succ) =
        A (j.succ.succAbove (k.succAbove b), (j.succAbove a).succ) := by
    change fillPair j
        (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1)
        (j.succ.succAbove (k.succAbove b), removeTwoMap j a) =
      A (j.succ.succAbove (k.succAbove b), removeTwoMap j a)
    rw [fillPair_removeTwo_right]
  simp [skewBitMatrix, bitMatrix, hleft, hright]

private theorem minor_entry_fillPair_eq {m : ℕ} (A : BitMat (m + 2))
    (j k : Fin (m + 1)) (hk : k ≠ 0) :
    ((skewBitMatrix A).submatrix Fin.succ (Fin.succ j).succAbove) j k =
      ((skewBitMatrix
          (fillPair j
          (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1))).submatrix
        Fin.succ (Fin.succ j).succAbove) j k := by
  have h₁ :
      fillPair j
          (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1)
          (Fin.succ j, (Fin.succ j).succAbove k) =
        A (Fin.succ j, (Fin.succ j).succAbove k) := by
    simp [fillPair, not_mem_pairSet_succ_succAbove j k hk]
  have h₂ :
      fillPair j
          (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1)
          ((Fin.succ j).succAbove k, Fin.succ j) =
        A ((Fin.succ j).succAbove k, Fin.succ j) := by
    simp [fillPair, not_mem_pairSet_succAbove_succ j k hk]
  simp [skewBitMatrix, bitMatrix, h₁, h₂]

private theorem minorTerm_eq_pairDiff_mul_rest {m : ℕ} (A : BitMat (m + 2))
    (j k : Fin (m + 1)) (hk : k ≠ 0) :
    minorTerm A j k =
      pairDiff j (fun p : pairSet j => A p.1) *
        offDiagonalRestTerm j k
          (fun p : {p : Fin (m + 2) × Fin (m + 2) // p ∉ pairSet j} => A p.1) := by
  rw [minorTerm, offDiagonalRestTerm]
  rw [minor_entry_fillPair_eq A j k hk, minor_submatrix_fillPair_eq A j k]
  simp [pairDiff]
  ring

private theorem expect_minorTerm_ne_zero {m : ℕ} (j k : Fin (m + 1)) (hk : k ≠ 0) :
    (Finset.univ.expect fun A : BitMat (m + 2) => minorTerm A j k) = 0 := by
  rw [Finset.expect_congr rfl (fun A _ => minorTerm_eq_pairDiff_mul_rest A j k hk)]
  exact expect_pairDiff_mul j (G := offDiagonalRestTerm j k)

private theorem expect_firstRowTerm {m : ℕ} (j : Fin (m + 1)) :
    (Finset.univ.expect fun A : BitMat (m + 2) => firstRowTerm A j) =
      (1 / 2 : ℝ) * avgSkewDet m := by
  rw [Finset.expect_congr rfl (fun A _ => firstRowTerm_eq_sum_minorTerm A j)]
  rw [Finset.expect_sum_comm]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · rw [Finset.expect_congr rfl (fun A _ => minorTerm_zero_eq_diagonalContribution A j),
      expect_diagonalContribution]
  · intro k hk hne
    exact expect_minorTerm_ne_zero j k hne
  · simp

theorem avgSkewDet_add_two (m : ℕ) :
    avgSkewDet (m + 2) = ((m + 1 : ℝ) / 2) * avgSkewDet m := by
  unfold avgSkewDet
  rw [Finset.expect_congr rfl (fun A _ => det_expand_first_row A)]
  rw [Finset.expect_sum_comm]
  simp_rw [expect_firstRowTerm]
  rw [Finset.sum_const]
  change (Finset.univ : Finset (Fin (m + 1))).card • ((1 / 2 : ℝ) * avgSkewDet m) =
    ((m + 1 : ℝ) / 2) * avgSkewDet m
  simp [Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem avgSkewDet_zero : avgSkewDet 0 = 1 := by
  simp [avgSkewDet]

theorem avgSkewDet_even_closed (n : ℕ) :
    avgSkewDet (2 * n) = (Nat.factorial (2 * n) : ℝ) / (4 ^ n * Nat.factorial n) := by
  induction n with
  | zero =>
      simp [avgSkewDet_zero]
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]
      rw [avgSkewDet_add_two (2 * n), ih]
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega]
      rw [Nat.factorial_succ]
      rw [show Nat.factorial (2 * n + 1) = (2 * n + 1) * Nat.factorial (2 * n) by
        rw [Nat.factorial_succ]]
      rw [show Nat.factorial (n + 1) = (n + 1) * Nat.factorial n by
        rw [Nat.factorial_succ]]
      norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n)),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
      ring_nf

def bitMatSet (m : ℕ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  {A | ∀ i j : Fin m, A i j = 0 ∨ A i j = 1}

noncomputable def bitMatEquivSet (m : ℕ) : BitMat m ≃ bitMatSet m where
  toFun B := by
    refine ⟨bitMatrix B, ?_⟩
    intro i j
    by_cases h : B (i, j) = 0
    · left
      simp [bitMatrix, bitVal, h]
    · right
      have h1 : B (i, j) = 1 := Fin.eq_one_of_ne_zero _ h
      simp [bitMatrix, bitVal, h1]
  invFun A p := if A.1 p.1 p.2 = 0 then 0 else 1
  left_inv B := by
    ext p
    by_cases h : B p = 0
    · simp [bitMatrix, bitVal, h]
    · have h1 : B p = 1 := Fin.eq_one_of_ne_zero _ h
      simp [bitMatrix, bitVal, h1]
  right_inv A := by
    ext i j
    rcases A.2 i j with h0 | h1
    · simp [bitMatrix, bitVal, h0]
    · have hne : A.1 i j ≠ 0 := by
        rw [h1]
        norm_num
      simp [bitMatrix, bitVal, h1]

end Putnam2016B4

noncomputable abbrev putnam_2016_b4_solution : ℕ → ℝ :=
  fun n : ℕ => (Nat.factorial (2 * n) : ℝ) / (4 ^ n * Nat.factorial n)

/--
Let $A$ be a $2n \times 2n$ matrix, with entries chosen independently at random. Every entry is chosen to be $0$ or $1$, each with probability $1/2$. Find the expected value of $\det(A-A^t)$ (as a function of $n$), where $A^t$ is the transpose of $A$.
-/
theorem putnam_2016_b4
  (n : ℕ) (npos : n ≥ 1)
  (mats01 : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ))
  (hmats01 : mats01 = {A | ∀ i j : Fin (2 * n), A i j = 0 ∨ A i j = 1}) :
  (∑' A : mats01, (A.1 - (Matrix.transpose A)).det) / mats01.ncard = putnam_2016_b4_solution n :=
by
  classical
  have _ : n ≥ 1 := npos
  subst mats01
  let S : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) := Putnam2016B4.bitMatSet (2 * n)
  change (∑' A : S, (A.1 - (Matrix.transpose A)).det) / (S.ncard : ℝ) =
    (Nat.factorial (2 * n) : ℝ) / (4 ^ n * Nat.factorial n)
  let e := Putnam2016B4.bitMatEquivSet (2 * n)
  letI : Fintype S := Fintype.ofEquiv (Putnam2016B4.BitMat (2 * n)) e
  rw [tsum_fintype]
  have hncard : S.ncard = Fintype.card S := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hncard]
  trans Putnam2016B4.avgSkewDet (2 * n)
  · trans (Finset.univ.expect fun A : S => (A.1 - (Matrix.transpose A.1)).det)
    · exact (Fintype.expect_eq_sum_div_card
        (fun A : S => (A.1 - (Matrix.transpose A.1)).det)).symm
    · rw [← Fintype.expect_equiv e
      (fun B : Putnam2016B4.BitMat (2 * n) => (Putnam2016B4.skewBitMatrix B).det)
      (fun A : S => (A.1 - (Matrix.transpose A.1)).det)]
      · rfl
      · intro B
        simp [e, Putnam2016B4.bitMatEquivSet, Putnam2016B4.skewBitMatrix]
  · exact Putnam2016B4.avgSkewDet_even_closed n
