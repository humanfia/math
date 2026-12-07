import Submission.Enumeration

open scoped BigOperators

namespace Submission.Helpers

noncomputable def extendedSum (a b : ℤ) (f : ℤ → ℤ) : ℤ :=
  if a ≤ b then ∑ x ∈ Finset.Icc a b, f x else -∑ x ∈ Finset.Ioo b a, f x

lemma extendedSum_of_le {a b : ℤ} (h : a ≤ b) (f : ℤ → ℤ) :
    extendedSum a b f = ∑ x ∈ Finset.Icc a b, f x := by
  simp [extendedSum, h]

lemma extendedSum_of_gt {a b : ℤ} (h : b < a) (f : ℤ → ℤ) :
    extendedSum a b f = -∑ x ∈ Finset.Ioo b a, f x := by
  simp [extendedSum, show ¬a ≤ b by omega]

@[simp]
lemma extendedSum_self (a : ℤ) (f : ℤ → ℤ) : extendedSum a a f = f a := by
  rw [extendedSum_of_le le_rfl]
  simp

lemma extendedSum_add (a b : ℤ) (f g : ℤ → ℤ) :
    extendedSum a b (fun x => f x + g x) = extendedSum a b f + extendedSum a b g := by
  by_cases h : a ≤ b
  · simp only [extendedSum_of_le h, Finset.sum_add_distrib]
  · have h' : b < a := lt_of_not_ge h
    simp only [extendedSum_of_gt h', Finset.sum_add_distrib, neg_add_rev]
    abel

lemma extendedSum_neg (a b : ℤ) (f : ℤ → ℤ) :
    extendedSum a b (fun x => -f x) = -extendedSum a b f := by
  by_cases h : a ≤ b
  · simp [extendedSum_of_le h]
  · have h' : b < a := lt_of_not_ge h
    simp [extendedSum_of_gt h']

lemma extendedSum_sub (a b : ℤ) (f g : ℤ → ℤ) :
    extendedSum a b (fun x => f x - g x) = extendedSum a b f - extendedSum a b g := by
  simpa [sub_eq_add_neg, extendedSum_neg] using extendedSum_add a b f (fun x => -g x)

lemma extendedSum_one (a b : ℤ) : extendedSum a b (fun _ => 1) = b - a + 1 := by
  by_cases h : a ≤ b
  · rw [extendedSum_of_le h]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  · have h' : b < a := lt_of_not_ge h
    rw [extendedSum_of_gt h']
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Ioo]
    by_cases hadj : a = b + 1
    · subst a
      norm_num
    · rw [Int.toNat_of_nonneg (by omega)]
      omega

lemma extendedSum_reverse (a b : ℤ) (f : ℤ → ℤ) :
    extendedSum a b f = -extendedSum (b + 1) (a - 1) f := by
  by_cases h : a ≤ b
  · rw [extendedSum_of_le h, extendedSum_of_gt (by omega)]
    simp only [neg_neg]
    apply Finset.sum_congr
    · ext x
      simp
    · intro x hx
      rfl
  · have h' : b < a := lt_of_not_ge h
    by_cases hgap : b + 1 ≤ a - 1
    · rw [extendedSum_of_gt h', extendedSum_of_le hgap]
      congr 1
      apply Finset.sum_congr
      · ext x
        simp
      · intro x hx
        rfl
    · have hadj : a = b + 1 := by omega
      subst a
      have hempty : Finset.Ioo b (b + 1) = ∅ := by
        ext x
        simp
      rw [extendedSum_of_gt (by omega), extendedSum_of_gt (by omega)]
      simp [hempty]

lemma extendedSum_shift (a b c : ℤ) (f : ℤ → ℤ) :
    extendedSum (a + c) (b + c) f = extendedSum a b (fun x => f (x + c)) := by
  by_cases h : a ≤ b
  · rw [extendedSum_of_le (by omega), extendedSum_of_le h]
    exact Finset.sum_equiv (Equiv.addRight (-c))
      (fun x => by simp) (fun x hx => by
        congr 1
        change x = (x + -c) + c
        ring)
  · have h' : b < a := lt_of_not_ge h
    rw [extendedSum_of_gt (by omega), extendedSum_of_gt h']
    congr 1
    exact Finset.sum_equiv (Equiv.addRight (-c))
      (fun x => by simp) (fun x hx => by
        congr 1
        change x = (x + -c) + c
        ring)

noncomputable def orientedSum (a b : ℤ) (f : ℤ → ℤ) : ℤ :=
  if a ≤ b then ∑ x ∈ Finset.Ico a b, f x else -∑ x ∈ Finset.Ico b a, f x

lemma sum_Ico_split {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℤ → ℤ) :
    (∑ x ∈ Finset.Ico a c, f x) =
      (∑ x ∈ Finset.Ico a b, f x) + ∑ x ∈ Finset.Ico b c, f x := by
  rw [← Finset.sum_union]
  · rw [Finset.Ico_union_Ico_eq_Ico hab hbc]
  · exact Finset.Ico_disjoint_Ico_consecutive a b c

lemma orientedSum_concat (a b c : ℤ) (f : ℤ → ℤ) :
    orientedSum a c f = orientedSum a b f + orientedSum b c f := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · simp only [orientedSum, if_pos hab, if_pos hbc, if_pos (hab.trans hbc)]
      exact sum_Ico_split hab hbc f
    · have hcb : c ≤ b := by omega
      by_cases hac : a ≤ c
      · have hsplit := sum_Ico_split hac hcb f
        simp only [orientedSum, if_pos hab, if_pos hac, if_neg hbc]
        omega
      · have hca : c ≤ a := by omega
        have hsplit := sum_Ico_split hca hab f
        simp only [orientedSum, if_pos hab, if_neg hac, if_neg hbc]
        omega
  · have hba : b ≤ a := by omega
    by_cases hac : a ≤ c
    · have hsplit := sum_Ico_split hba hac f
      simp only [orientedSum, if_neg hab, if_pos hac, if_pos (hba.trans hac)]
      omega
    · have hca : c ≤ a := by omega
      by_cases hbc : b ≤ c
      · have hsplit := sum_Ico_split hbc hca f
        simp only [orientedSum, if_neg hab, if_neg hac, if_pos hbc]
        omega
      · have hcb : c ≤ b := by omega
        have hsplit := sum_Ico_split hcb hba f
        simp only [orientedSum, if_neg hab, if_neg hac, if_neg hbc]
        omega

lemma extendedSum_eq_orientedSum (a b : ℤ) (f : ℤ → ℤ) :
    extendedSum a b f = orientedSum a (b + 1) f := by
  by_cases h : a ≤ b
  · rw [extendedSum_of_le h]
    rw [orientedSum, if_pos (by omega)]
    apply Finset.sum_congr
    · ext x
      simp
    · intro x hx
      rfl
  · have h' : b < a := lt_of_not_ge h
    by_cases hadj : a = b + 1
    · subst a
      rw [extendedSum_of_gt (by omega)]
      rw [orientedSum, if_pos le_rfl]
      have hempty : Finset.Ioo b (b + 1) = ∅ := by
        ext x
        simp
      simp [hempty]
    · rw [extendedSum_of_gt h']
      rw [orientedSum, if_neg (by omega)]
      congr 1
      apply Finset.sum_congr
      · ext x
        simp
      · intro x hx
        rfl

lemma extendedSum_concat (a b c : ℤ) (f : ℤ → ℤ) :
    extendedSum a c f = extendedSum a b f + extendedSum (b + 1) c f := by
  rw [extendedSum_eq_orientedSum, extendedSum_eq_orientedSum,
    extendedSum_eq_orientedSum, orientedSum_concat]

noncomputable def generalizedInterlacingSum :
    (n : ℕ) → (Fin (n + 1) → ℤ) → ((Fin n → ℤ) → ℤ) → ℤ
  | 0, _, f => f Fin.elim0
  | n + 1, k, f =>
      let initial : Fin (n + 1) → ℤ := Fin.init k
      let pivot : ℤ := initial (Fin.last n)
      let endpoint : ℤ := k (Fin.last (n + 1))
      generalizedInterlacingSum n initial (fun row =>
        extendedSum (pivot + 1) endpoint (fun x => f (Fin.snoc row x))) +
      generalizedInterlacingSum n (Function.update initial (Fin.last n) (pivot - 1))
        (fun row => f (Fin.snoc row pivot))

noncomputable def generalizedTriangleCount : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, bottom =>
      generalizedInterlacingSum n bottom (generalizedTriangleCount n)

@[simp]
lemma generalizedInterlacingSum_zero (k : Fin 1 → ℤ) (f : (Fin 0 → ℤ) → ℤ) :
    generalizedInterlacingSum 0 k f = f Fin.elim0 :=
  rfl

@[simp]
lemma generalizedTriangleCount_zero (bottom : Fin 0 → ℤ) :
    generalizedTriangleCount 0 bottom = 1 :=
  rfl

@[simp]
lemma generalizedTriangleCount_one (bottom : Fin 1 → ℤ) :
    generalizedTriangleCount 1 bottom = 1 :=
  rfl

lemma generalizedTriangleCount_two (bottom : Fin 2 → ℤ) :
    generalizedTriangleCount 2 bottom = bottom 1 - bottom 0 + 1 := by
  simp only [generalizedTriangleCount, generalizedInterlacingSum]
  change extendedSum (bottom 0 + 1) (bottom 1) (fun _ => 1) + 1 = _
  rw [extendedSum_one]
  ring

def addConst {n : ℕ} (v : Fin n → ℤ) (c : ℤ) : Fin n → ℤ :=
  fun i => v i + c

@[simp]
lemma addConst_apply {n : ℕ} (v : Fin n → ℤ) (c : ℤ) (i : Fin n) :
    addConst v c i = v i + c := rfl

lemma generalizedInterlacingSum_addConst (n : ℕ) (bottom : Fin (n + 1) → ℤ)
    (c : ℤ) (f : (Fin n → ℤ) → ℤ) :
    generalizedInterlacingSum n (addConst bottom c) f =
      generalizedInterlacingSum n bottom (fun row => f (addConst row c)) := by
  induction n with
  | zero =>
      simp only [generalizedInterlacingSum]
      congr 1
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      simp only [generalizedInterlacingSum]
      have hinit : Fin.init (addConst bottom c) = addConst (Fin.init bottom) c := by
        rfl
      have hupdate :
          Function.update (addConst (Fin.init bottom) c) (Fin.last n)
              (addConst (Fin.init bottom) c (Fin.last n) - 1) =
            addConst
              (Function.update (Fin.init bottom) (Fin.last n)
                (Fin.init bottom (Fin.last n) - 1)) c := by
        funext i
        by_cases hi : i = Fin.last n
        · subst i
          simp [addConst]
          ring
        · simp [Function.update, hi, addConst]
      rw [hinit, hupdate]
      rw [ih, ih]
      congr 1
      · apply congrArg (generalizedInterlacingSum n (Fin.init bottom))
        funext row
        rw [show addConst (Fin.init bottom) c (Fin.last n) + 1 =
            (Fin.init bottom (Fin.last n) + 1) + c by simp [addConst]; ring]
        change extendedSum ((Fin.init bottom (Fin.last n) + 1) + c)
            (bottom (Fin.last (n + 1)) + c) (fun x => f (Fin.snoc (addConst row c) x)) = _
        rw [extendedSum_shift]
        apply congrArg (extendedSum (Fin.init bottom (Fin.last n) + 1)
          (bottom (Fin.last (n + 1))))
        funext x
        apply congrArg f
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [addConst]
      · apply congrArg (generalizedInterlacingSum n
          (Function.update (Fin.init bottom) (Fin.last n)
            (Fin.init bottom (Fin.last n) - 1)))
        funext row
        apply congrArg f
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [addConst]

lemma generalizedTriangleCount_addConst (n : ℕ) (bottom : Fin n → ℤ) (c : ℤ) :
    generalizedTriangleCount n (addConst bottom c) = generalizedTriangleCount n bottom := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [generalizedTriangleCount]
      rw [generalizedInterlacingSum_addConst]
      apply congrArg (generalizedInterlacingSum n bottom)
      funext row
      exact ih row

def rotateBottom {n : ℕ} (bottom : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
  Fin.snoc (fun i : Fin n => bottom i.succ) (bottom 0 - (n + 1 : ℕ))

@[simp]
lemma rotateBottom_castSucc {n : ℕ} (bottom : Fin (n + 1) → ℤ) (i : Fin n) :
    rotateBottom bottom i.castSucc = bottom i.succ := by
  simp [rotateBottom]

@[simp]
lemma rotateBottom_last {n : ℕ} (bottom : Fin (n + 1) → ℤ) :
    rotateBottom bottom (Fin.last n) = bottom 0 - (n + 1 : ℕ) := by
  simp [rotateBottom]

lemma generalizedTriangleCount_two_cyclic (bottom : Fin 2 → ℤ) :
    generalizedTriangleCount 2 bottom = -generalizedTriangleCount 2 (rotateBottom bottom) := by
  rw [generalizedTriangleCount_two, generalizedTriangleCount_two]
  change bottom 1 - bottom 0 + 1 = -((bottom 0 - 2) - bottom 1 + 1)
  ring

lemma fin_tail_init {n : ℕ} (v : Fin (n + 2) → ℤ) :
    Fin.tail (Fin.init v) = Fin.init (Fin.tail v) := by
  rfl

lemma fin_snoc_cons {n : ℕ} (x y : ℤ) (row : Fin n → ℤ) :
    (Fin.snoc (Fin.cons x row) y : Fin (n + 2) → ℤ) =
      (Fin.cons x (Fin.snoc row y) : Fin (n + 2) → ℤ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp
    · calc
        (Fin.snoc (Fin.cons x row : Fin (n + 1) → ℤ) y : Fin (n + 2) → ℤ)
              k.castSucc.succ =
            (Fin.cons x row : Fin (n + 1) → ℤ) k.succ := by
              rw [show k.castSucc.succ = k.succ.castSucc by rfl,
                Fin.snoc_castSucc]
        _ = row k := rfl
        _ = (Fin.snoc row y : Fin (n + 1) → ℤ) k.castSucc := by simp
        _ = (Fin.cons x (Fin.snoc row y) : Fin (n + 2) → ℤ) k.castSucc.succ := rfl

lemma fin_tail_update_last {n : ℕ} (v : Fin (n + 2) → ℤ) (x : ℤ) :
    Fin.tail (Function.update v (Fin.last (n + 1)) x) =
      Function.update (Fin.tail v) (Fin.last n) x := by
  funext i
  by_cases hi : i = Fin.last n
  · subst i
    simp [Fin.tail]
  · simp [Fin.tail, Function.update, hi]

lemma fin_init_update_zero {n : ℕ} (v : Fin (n + 2) → ℤ) (x : ℤ) :
    Fin.init (Function.update v 0 x) = Function.update (Fin.init v) 0 x := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [Fin.init]
  · simp [Fin.init, Function.update, hi]

lemma fin_last_castSucc_succ (n : ℕ) :
    (Fin.last (n + 2)).castSucc = (Fin.last (n + 1)).castSucc.succ := by
  rfl

lemma extendedSum_comm (a b c d : ℤ) (f : ℤ → ℤ → ℤ) :
    extendedSum a b (fun x => extendedSum c d (fun y => f x y)) =
      extendedSum c d (fun y => extendedSum a b (fun x => f x y)) := by
  by_cases hab : a ≤ b
  · by_cases hcd : c ≤ d
    · simp only [extendedSum_of_le hab, extendedSum_of_le hcd]
      exact Finset.sum_comm
    · have hdc : d < c := lt_of_not_ge hcd
      simp only [extendedSum_of_le hab, extendedSum_of_gt hdc, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
  · have hba : b < a := lt_of_not_ge hab
    by_cases hcd : c ≤ d
    · simp only [extendedSum_of_gt hba, extendedSum_of_le hcd, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    · have hdc : d < c := lt_of_not_ge hcd
      simp only [extendedSum_of_gt hba, extendedSum_of_gt hdc, Finset.sum_neg_distrib,
        neg_neg]
      rw [Finset.sum_comm]

lemma generalizedInterlacingSum_one_formula
    (bottom : Fin 2 → ℤ) (f : (Fin 1 → ℤ) → ℤ) :
    generalizedInterlacingSum 1 bottom f =
      extendedSum (bottom 0) (bottom 1) (fun x => f (fun _ => x)) := by
  simp only [generalizedInterlacingSum]
  change extendedSum (bottom 0 + 1) (bottom 1) (fun x => f (fun _ => x)) +
      f (fun _ => bottom 0) = _
  rw [← extendedSum_self (bottom 0) (fun x => f (fun _ => x))]
  simpa [add_comm] using (extendedSum_concat (bottom 0) (bottom 0) (bottom 1)
    (fun x => f (fun _ => x))).symm

lemma generalizedInterlacingSum_two_formula
    (bottom : Fin 3 → ℤ) (f : (Fin 2 → ℤ) → ℤ) :
    generalizedInterlacingSum 2 bottom f =
      extendedSum (bottom 0) (bottom 1) (fun x =>
        extendedSum (bottom 1) (bottom 2) (fun y =>
          f (Fin.cons x (fun _ : Fin 1 => y) : Fin 2 → ℤ))) -
        f (Fin.cons (bottom 1) (fun _ : Fin 1 => bottom 1) : Fin 2 → ℤ) := by
  rw [generalizedInterlacingSum]
  rw [generalizedInterlacingSum_one_formula, generalizedInterlacingSum_one_formula]
  have hsnoc (x y : ℤ) : Fin.snoc (fun _ : Fin 1 => x) y =
      (Fin.cons x (fun _ : Fin 1 => y) : Fin 2 → ℤ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have hj : j = 0 := Fin.eq_zero j
      subst j
      rfl
  simp_rw [hsnoc]
  norm_num
  let g : ℤ → ℤ → ℤ := fun x y => f (Fin.cons x (fun _ => y))
  change extendedSum (bottom 0) (bottom 1)
        (fun x => extendedSum (bottom 1 + 1) (bottom 2) (g x)) +
      extendedSum (bottom 0) (bottom 1 - 1) (fun x => g x (bottom 1)) =
    extendedSum (bottom 0) (bottom 1)
        (fun x => extendedSum (bottom 1) (bottom 2) (g x)) -
      g (bottom 1) (bottom 1)
  have hsplit (x : ℤ) : extendedSum (bottom 1) (bottom 2) (g x) =
      g x (bottom 1) + extendedSum (bottom 1 + 1) (bottom 2) (g x) := by
    simpa using extendedSum_concat (bottom 1) (bottom 1) (bottom 2) (g x)
  simp_rw [hsplit, extendedSum_add]
  have hedge : extendedSum (bottom 0) (bottom 1) (fun x => g x (bottom 1)) =
      extendedSum (bottom 0) (bottom 1 - 1) (fun x => g x (bottom 1)) +
        g (bottom 1) (bottom 1) := by
    simpa using extendedSum_concat (bottom 0) (bottom 1 - 1) (bottom 1)
      (fun x => g x (bottom 1))
  rw [hedge]
  ring

lemma generalizedInterlacingSum_left_recursion
    (n : ℕ) (bottom : Fin (n + 2) → ℤ)
    (f : (Fin (n + 1) → ℤ) → ℤ) :
    generalizedInterlacingSum (n + 1) bottom f =
      generalizedInterlacingSum n (Fin.tail bottom) (fun row =>
        extendedSum (bottom 0) (bottom 1 - 1) (fun x => f (Fin.cons x row))) +
      generalizedInterlacingSum n
        (Function.update (Fin.tail bottom) 0 (bottom 1 + 1))
        (fun row => f (Fin.cons (bottom 1) row)) := by
  induction n with
  | zero =>
      have hsnoc (x : ℤ) : Fin.snoc Fin.elim0 x = fun _ : Fin 1 => x := by
        funext i
        exact Fin.eq_zero i ▸ rfl
      have hcons (x : ℤ) : Fin.cons x Fin.elim0 = fun _ : Fin 1 => x := by
        funext i
        exact Fin.eq_zero i ▸ rfl
      simp only [generalizedInterlacingSum]
      simp_rw [hsnoc, hcons]
      norm_num
      change extendedSum (bottom 0 + 1) (bottom 1) (fun x => f (fun _ => x)) +
          f (fun _ => bottom 0) =
        extendedSum (bottom 0) (bottom 1 - 1) (fun x => f (fun _ => x)) +
          f (fun _ => bottom 1)
      let g : ℤ → ℤ := fun x => f (fun _ => x)
      calc
        extendedSum (bottom 0 + 1) (bottom 1) g + g (bottom 0) =
            extendedSum (bottom 0) (bottom 1) g := by
              simpa [add_comm] using
                (extendedSum_concat (bottom 0) (bottom 0) (bottom 1) g).symm
        _ = extendedSum (bottom 0) (bottom 1 - 1) g + g (bottom 1) := by
              simpa using extendedSum_concat (bottom 0) (bottom 1 - 1) (bottom 1) g
  | succ n ih =>
      cases n with
      | zero =>
          rw [generalizedInterlacingSum_two_formula]
          conv_rhs =>
            lhs
            rw [generalizedInterlacingSum_one_formula]
          conv_rhs =>
            rhs
            rw [generalizedInterlacingSum_one_formula]
          norm_num [Fin.tail, Function.update]
          let g : ℤ → ℤ → ℤ := fun x y => f (Fin.cons x (fun _ : Fin 1 => y))
          change extendedSum (bottom 0) (bottom 1) (fun x =>
                extendedSum (bottom 1) (bottom 2) (g x)) - g (bottom 1) (bottom 1) =
            extendedSum (bottom 1) (bottom 2) (fun y =>
                extendedSum (bottom 0) (bottom 1 - 1) (fun x => g x y)) +
              extendedSum (bottom 1 + 1) (bottom 2) (g (bottom 1))
          have hcomm := extendedSum_comm (bottom 1) (bottom 2)
            (bottom 0) (bottom 1 - 1) (fun y x => g x y)
          rw [hcomm]
          have houter := extendedSum_concat (bottom 0) (bottom 1 - 1) (bottom 1)
            (fun x => extendedSum (bottom 1) (bottom 2) (g x))
          rw [houter, show bottom 1 - 1 + 1 = bottom 1 by ring, extendedSum_self]
          have hinner := extendedSum_concat (bottom 1) (bottom 1) (bottom 2)
            (g (bottom 1))
          rw [hinner, extendedSum_self]
          ring
      | succ n =>
          conv_lhs =>
            rw [generalizedInterlacingSum]
          rw [ih, ih]
          conv_rhs =>
            lhs
            rw [generalizedInterlacingSum]
          conv_rhs =>
            rhs
            rw [generalizedInterlacingSum]
          simp only [fin_tail_init, fin_tail_update_last, fin_init_update_zero,
            fin_snoc_cons]
          simp [Fin.init, Fin.tail, Function.update]
          rw [fin_last_castSucc_succ n]
          have hone : (1 : Fin (n + 3)) ≠ Fin.last (n + 2) := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_one, Fin.val_last] at hv
            omega
          simp only [if_neg hone]
          have hfirst :
              generalizedInterlacingSum (n + 1) (Fin.init (Fin.tail bottom))
                  (fun row => extendedSum (bottom 0) (bottom 1 - 1) (fun x =>
                    extendedSum (bottom (Fin.last (n + 1)).castSucc.succ + 1)
                      (bottom (Fin.last (n + 3))) (fun y =>
                        f (Fin.cons x (Fin.snoc row y))))) =
                generalizedInterlacingSum (n + 1) (Fin.init (Fin.tail bottom))
                  (fun row => extendedSum
                    (bottom (Fin.last (n + 1)).castSucc.succ + 1)
                    (bottom (Fin.last (n + 3))) (fun y =>
                      extendedSum (bottom 0) (bottom 1 - 1) (fun x =>
                        f (Fin.cons x (Fin.snoc row y))))) := by
            apply congrArg (generalizedInterlacingSum (n + 1)
              (Fin.init (Fin.tail bottom)))
            funext row
            exact extendedSum_comm (bottom 0) (bottom 1 - 1)
              (bottom (Fin.last (n + 1)).castSucc.succ + 1)
              (bottom (Fin.last (n + 3)))
              (fun x y => f (Fin.cons x (Fin.snoc row y)))
          rw [hfirst]
          rw [Function.update_comm
            (show Fin.last (n + 1) ≠ (0 : Fin (n + 2)) by simp)]
          ring

lemma generalizedInterlacingSum_add (n : ℕ) (bottom : Fin (n + 1) → ℤ)
    (f g : (Fin n → ℤ) → ℤ) :
    generalizedInterlacingSum n bottom (fun row => f row + g row) =
      generalizedInterlacingSum n bottom f + generalizedInterlacingSum n bottom g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [generalizedInterlacingSum]
      simp_rw [extendedSum_add]
      rw [ih, ih]
      ring

lemma generalizedInterlacingSum_zero_fun (n : ℕ) (bottom : Fin (n + 1) → ℤ) :
    generalizedInterlacingSum n bottom (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [generalizedInterlacingSum]
      have hsum (a b : ℤ) : extendedSum a b (fun _ => 0) = 0 := by
        by_cases h : a ≤ b
        · simp [extendedSum_of_le h]
        · simp [extendedSum_of_gt (lt_of_not_ge h)]
      simp_rw [hsum]
      rw [ih, ih]
      ring

lemma extendedSum_smul (s a b : ℤ) (f : ℤ → ℤ) :
    extendedSum a b (fun x => s * f x) = s * extendedSum a b f := by
  by_cases h : a ≤ b
  · simp only [extendedSum_of_le h, Finset.mul_sum]
  · have h' : b < a := lt_of_not_ge h
    simp only [extendedSum_of_gt h']
    rw [← Finset.mul_sum]
    rw [mul_neg]

lemma generalizedInterlacingSum_smul (n : ℕ) (bottom : Fin (n + 1) → ℤ)
    (s : ℤ) (f : (Fin n → ℤ) → ℤ) :
    generalizedInterlacingSum n bottom (fun row => s * f row) =
      s * generalizedInterlacingSum n bottom f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [generalizedInterlacingSum]
      simp_rw [extendedSum_smul]
      rw [ih, ih]
      ring

lemma generalizedInterlacingSum_congr (n : ℕ) (bottom : Fin (n + 1) → ℤ)
    {f g : (Fin n → ℤ) → ℤ} (h : ∀ row, f row = g row) :
    generalizedInterlacingSum n bottom f = generalizedInterlacingSum n bottom g := by
  congr 1
  funext row
  exact h row

lemma extendedSum_lower_step (a b : ℤ) (f : ℤ → ℤ) :
    extendedSum a b f = f a + extendedSum (a + 1) b f := by
  simpa using extendedSum_concat a a b f

lemma extendedSum_upper_step (a b : ℤ) (f : ℤ → ℤ) :
    extendedSum a (b + 1) f = extendedSum a b f + f (b + 1) := by
  simpa using extendedSum_concat a b (b + 1) f

lemma generalizedTriangleCount_cons_step (n : ℕ) (tail : Fin (n + 1) → ℤ) (x : ℤ) :
    generalizedTriangleCount (n + 2) (Fin.cons x tail) =
      generalizedTriangleCount (n + 2) (Fin.cons (x + 1) tail) +
        generalizedInterlacingSum n tail
          (fun row => generalizedTriangleCount (n + 1) (Fin.cons x row)) := by
  change generalizedInterlacingSum (n + 1) (Fin.cons x tail)
      (generalizedTriangleCount (n + 1)) =
    generalizedInterlacingSum (n + 1) (Fin.cons (x + 1) tail)
        (generalizedTriangleCount (n + 1)) +
      generalizedInterlacingSum n tail
        (fun row => generalizedTriangleCount (n + 1) (Fin.cons x row))
  rw [generalizedInterlacingSum_left_recursion,
    generalizedInterlacingSum_left_recursion]
  have hcons_one (y : ℤ) : (Fin.cons y tail : Fin (n + 2) → ℤ) 1 = tail 0 := rfl
  simp only [Fin.tail_cons, Fin.cons_zero, hcons_one]
  have hsplit :
      generalizedInterlacingSum n tail (fun row =>
          extendedSum x (tail 0 - 1) (fun y =>
            generalizedTriangleCount (n + 1) (Fin.cons y row))) =
        generalizedInterlacingSum n tail
            (fun row => generalizedTriangleCount (n + 1) (Fin.cons x row)) +
          generalizedInterlacingSum n tail (fun row =>
            extendedSum (x + 1) (tail 0 - 1) (fun y =>
              generalizedTriangleCount (n + 1) (Fin.cons y row))) := by
    rw [← generalizedInterlacingSum_add]
    apply generalizedInterlacingSum_congr
    intro row
    exact extendedSum_lower_step x (tail 0 - 1)
      (fun y => generalizedTriangleCount (n + 1) (Fin.cons y row))
  rw [hsplit]
  abel

lemma generalizedTriangleCount_snoc_step (n : ℕ) (initial : Fin (n + 1) → ℤ) (x : ℤ) :
    generalizedTriangleCount (n + 2) (Fin.snoc initial (x + 1)) =
      generalizedTriangleCount (n + 2) (Fin.snoc initial x) +
        generalizedInterlacingSum n initial
          (fun row => generalizedTriangleCount (n + 1) (Fin.snoc row (x + 1))) := by
  change generalizedInterlacingSum (n + 1) (Fin.snoc initial (x + 1))
      (generalizedTriangleCount (n + 1)) =
    generalizedInterlacingSum (n + 1) (Fin.snoc initial x)
        (generalizedTriangleCount (n + 1)) +
      generalizedInterlacingSum n initial
        (fun row => generalizedTriangleCount (n + 1) (Fin.snoc row (x + 1)))
  simp only [generalizedInterlacingSum]
  simp only [Fin.init_snoc, Fin.snoc_last]
  have hsplit :
      generalizedInterlacingSum n initial (fun row =>
          extendedSum (initial (Fin.last n) + 1) (x + 1) (fun y =>
            generalizedTriangleCount (n + 1) (Fin.snoc row y))) =
        generalizedInterlacingSum n initial (fun row =>
            extendedSum (initial (Fin.last n) + 1) x (fun y =>
              generalizedTriangleCount (n + 1) (Fin.snoc row y))) +
          generalizedInterlacingSum n initial
            (fun row => generalizedTriangleCount (n + 1) (Fin.snoc row (x + 1))) := by
    rw [← generalizedInterlacingSum_add]
    apply generalizedInterlacingSum_congr
    intro row
    exact extendedSum_upper_step (initial (Fin.last n) + 1) x
      (fun y => generalizedTriangleCount (n + 1) (Fin.snoc row y))
  rw [hsplit]
  abel

lemma rotateBottom_cons {n : ℕ} (x : ℤ) (row : Fin n → ℤ) :
    rotateBottom (Fin.cons x row) = Fin.snoc row (x - (n + 1 : ℕ)) := by
  rfl

lemma generalizedTriangleCount_cyclic_defect_step
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (tail : Fin (n + 1) → ℤ) (x : ℤ) :
    generalizedTriangleCount (n + 2) (Fin.cons x tail) +
        s * generalizedTriangleCount (n + 2)
          (Fin.snoc tail (x - (n + 2 : ℕ))) =
      generalizedTriangleCount (n + 2) (Fin.cons (x + 1) tail) +
        s * generalizedTriangleCount (n + 2)
          (Fin.snoc tail ((x + 1) - (n + 2 : ℕ))) := by
  rw [generalizedTriangleCount_cons_step]
  have hshift : (x + 1) - (n + 2 : ℕ) = (x - (n + 2 : ℕ)) + 1 := by
    push_cast
    omega
  rw [hshift, generalizedTriangleCount_snoc_step]
  have hrotateShift :
      x - (n + 1 : ℕ) = (x - (n + 2 : ℕ)) + 1 := by
    norm_num [Nat.cast_add, Nat.cast_one]
    ring
  have hpoint :
      generalizedInterlacingSum n tail
          (fun row => generalizedTriangleCount (n + 1) (Fin.cons x row)) =
        s * generalizedInterlacingSum n tail
          (fun row => generalizedTriangleCount (n + 1)
            (Fin.snoc row ((x - (n + 2 : ℕ)) + 1))) := by
    rw [← generalizedInterlacingSum_smul]
    apply generalizedInterlacingSum_congr
    intro row
    rw [hcyclic, rotateBottom_cons, hrotateShift]
  rw [hpoint]
  rw [mul_add]
  abel

lemma generalizedTriangleCount_cyclic_defect_eq
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (tail : Fin (n + 1) → ℤ) (x y : ℤ) :
    generalizedTriangleCount (n + 2) (Fin.cons x tail) +
        s * generalizedTriangleCount (n + 2)
          (Fin.snoc tail (x - (n + 2 : ℕ))) =
      generalizedTriangleCount (n + 2) (Fin.cons y tail) +
        s * generalizedTriangleCount (n + 2)
          (Fin.snoc tail (y - (n + 2 : ℕ))) := by
  let D : ℤ → ℤ := fun z =>
    generalizedTriangleCount (n + 2) (Fin.cons z tail) +
      s * generalizedTriangleCount (n + 2)
        (Fin.snoc tail (z - (n + 2 : ℕ)))
  change D x = D y
  refine Int.inductionOn' y x rfl ?_ ?_
  · intro k hx ih
    exact ih.trans (generalizedTriangleCount_cyclic_defect_step n s hcyclic tail k)
  · intro k hk ih
    have hstep := generalizedTriangleCount_cyclic_defect_step n s hcyclic tail (k - 1)
    change D (k - 1) = D ((k - 1) + 1) at hstep
    rw [show k - 1 + 1 = k by ring] at hstep
    exact ih.trans hstep.symm

def reverseNeg {n : ℕ} (v : Fin n → ℤ) : Fin n → ℤ :=
  fun i => -v i.rev

@[simp]
lemma reverseNeg_apply {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    reverseNeg v i = -v i.rev := rfl

@[simp]
lemma reverseNeg_reverseNeg {n : ℕ} (v : Fin n → ℤ) :
    reverseNeg (reverseNeg v) = v := by
  funext i
  simp [reverseNeg]

lemma reverseNeg_cons {n : ℕ} (x : ℤ) (v : Fin n → ℤ) :
    reverseNeg (Fin.cons x v) = Fin.snoc (reverseNeg v) (-x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [reverseNeg]
  · simp [reverseNeg, Fin.cons_rev]

lemma reverseNeg_snoc {n : ℕ} (v : Fin n → ℤ) (x : ℤ) :
    reverseNeg (Fin.snoc v x) = Fin.cons (-x) (reverseNeg v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [reverseNeg]
  · simp [reverseNeg, Fin.snoc_rev]

lemma reverseNeg_init {n : ℕ} (v : Fin (n + 2) → ℤ) :
    reverseNeg (Fin.init v) = Fin.tail (reverseNeg v) := by
  funext i
  simp only [reverseNeg_apply, Fin.init, Fin.tail]
  rw [Fin.rev_succ]

lemma reverseNeg_tail {n : ℕ} (v : Fin (n + 2) → ℤ) :
    reverseNeg (Fin.tail v) = Fin.init (reverseNeg v) := by
  funext i
  simp only [reverseNeg_apply, Fin.init, Fin.tail]
  rw [Fin.rev_castSucc]

lemma reverseNeg_update_zero {n : ℕ} (v : Fin (n + 1) → ℤ) (x : ℤ) :
    reverseNeg (Function.update v 0 x) =
      Function.update (reverseNeg v) (Fin.last n) (-x) := by
  funext i
  by_cases hi : i = Fin.last n
  · subst i
    simp [reverseNeg, Function.update]
  · have hrev : i.rev ≠ 0 := by
      intro h
      have := congrArg Fin.rev h
      exact hi (by simpa using this)
    simp [reverseNeg, Function.update, hi, hrev]

lemma extendedSum_neg_substitution (a b : ℤ) (f : ℤ → ℤ) :
    extendedSum (-b) (-a) f = extendedSum a b (fun x => f (-x)) := by
  by_cases h : a ≤ b
  · rw [extendedSum_of_le (by omega), extendedSum_of_le h]
    exact Finset.sum_equiv (Equiv.neg ℤ)
      (fun x => by
        simp only [Finset.mem_Icc]
        change (-b ≤ x ∧ x ≤ -a) ↔ (a ≤ -x ∧ -x ≤ b)
        omega)
      (fun x hx => by
        change f x = f (- -x)
        simp)
  · have h' : b < a := lt_of_not_ge h
    rw [extendedSum_of_gt (by omega), extendedSum_of_gt h']
    congr 1
    exact Finset.sum_equiv (Equiv.neg ℤ)
      (fun x => by
        simp only [Finset.mem_Ioo]
        change (-a < x ∧ x < -b) ↔ (b < -x ∧ -x < a)
        omega)
      (fun x hx => by
        change f x = f (- -x)
        simp)

lemma generalizedInterlacingSum_reverseNeg
    (n : ℕ) (bottom : Fin (n + 1) → ℤ) (f : (Fin n → ℤ) → ℤ) :
    generalizedInterlacingSum n (reverseNeg bottom) f =
      generalizedInterlacingSum n bottom (fun row => f (reverseNeg row)) := by
  induction n with
  | zero =>
      simp only [generalizedInterlacingSum]
      congr 1
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      conv_lhs =>
        rw [generalizedInterlacingSum]
      conv_rhs =>
        rw [generalizedInterlacingSum_left_recursion]
      rw [← reverseNeg_tail]
      rw [ih]
      have hbottom :
          Function.update (reverseNeg (Fin.tail bottom)) (Fin.last n)
              (reverseNeg (Fin.tail bottom) (Fin.last n) - 1) =
            reverseNeg
              (Function.update (Fin.tail bottom) 0 (bottom 1 + 1)) := by
        rw [reverseNeg_update_zero]
        apply congrArg (Function.update (reverseNeg (Fin.tail bottom)) (Fin.last n))
        simp [reverseNeg, Fin.tail]
        ring
      rw [hbottom, ih]
      simp only [reverseNeg_apply]
      have hlast : (Fin.last n).rev = (0 : Fin (n + 1)) := Fin.rev_last n
      rw [hlast]
      simp only [Fin.tail]
      have hsucc : (Fin.succ 0 : Fin (n + 2)) = 1 := rfl
      rw [hsucc, Fin.rev_last]
      rw [show -(bottom 1) + 1 = -(bottom 1 - 1) by ring]
      simp_rw [extendedSum_neg_substitution]
      simp_rw [reverseNeg_cons]

lemma generalizedTriangleCount_reverseNeg (n : ℕ) (bottom : Fin n → ℤ) :
    generalizedTriangleCount n (reverseNeg bottom) = generalizedTriangleCount n bottom := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [generalizedTriangleCount]
      rw [generalizedInterlacingSum_reverseNeg]
      apply generalizedInterlacingSum_congr
      intro row
      exact ih row

@[simp]
lemma extendedSum_adjacent (a : ℤ) (f : ℤ → ℤ) :
    extendedSum (a + 1) a f = 0 := by
  rw [extendedSum_of_gt (by omega)]
  have hempty : Finset.Ioo a (a + 1) = ∅ := by
    ext x
    simp
  simp [hempty]

@[simp]
lemma extendedSum_pred (a : ℤ) (f : ℤ → ℤ) :
    extendedSum a (a - 1) f = 0 := by
  simpa [show a - 1 + 1 = a by ring] using extendedSum_adjacent (a - 1) f

lemma generalizedInterlacingSum_cons_step
    (n : ℕ) (tail : Fin (n + 1) → ℤ) (x : ℤ)
    (f : (Fin (n + 1) → ℤ) → ℤ) :
    generalizedInterlacingSum (n + 1) (Fin.cons x tail) f =
      generalizedInterlacingSum (n + 1) (Fin.cons (x + 1) tail) f +
        generalizedInterlacingSum n tail (fun row => f (Fin.cons x row)) := by
  rw [generalizedInterlacingSum_left_recursion,
    generalizedInterlacingSum_left_recursion]
  have hcons_one (y : ℤ) : (Fin.cons y tail : Fin (n + 2) → ℤ) 1 = tail 0 := rfl
  simp only [Fin.tail_cons, Fin.cons_zero, hcons_one]
  have hsplit :
      generalizedInterlacingSum n tail (fun row =>
          extendedSum x (tail 0 - 1) (fun y => f (Fin.cons y row))) =
        generalizedInterlacingSum n tail (fun row => f (Fin.cons x row)) +
          generalizedInterlacingSum n tail (fun row =>
            extendedSum (x + 1) (tail 0 - 1) (fun y => f (Fin.cons y row))) := by
    rw [← generalizedInterlacingSum_add]
    apply generalizedInterlacingSum_congr
    intro row
    exact extendedSum_lower_step x (tail 0 - 1) (fun y => f (Fin.cons y row))
  rw [hsplit]
  abel

lemma generalizedInterlacingSum_snoc_step
    (n : ℕ) (initial : Fin (n + 1) → ℤ) (x : ℤ)
    (f : (Fin (n + 1) → ℤ) → ℤ) :
    generalizedInterlacingSum (n + 1) (Fin.snoc initial (x + 1)) f =
      generalizedInterlacingSum (n + 1) (Fin.snoc initial x) f +
        generalizedInterlacingSum n initial (fun row => f (Fin.snoc row (x + 1))) := by
  simp only [generalizedInterlacingSum]
  simp only [Fin.init_snoc, Fin.snoc_last]
  have hsplit :
      generalizedInterlacingSum n initial (fun row =>
          extendedSum (initial (Fin.last n) + 1) (x + 1)
            (fun y => f (Fin.snoc row y))) =
        generalizedInterlacingSum n initial (fun row =>
            extendedSum (initial (Fin.last n) + 1) x
              (fun y => f (Fin.snoc row y))) +
          generalizedInterlacingSum n initial
            (fun row => f (Fin.snoc row (x + 1))) := by
    rw [← generalizedInterlacingSum_add]
    apply generalizedInterlacingSum_congr
    intro row
    exact extendedSum_upper_step (initial (Fin.last n) + 1) x
      (fun y => f (Fin.snoc row y))
  rw [hsplit]
  abel

lemma fin_update_zero_eq_cons_tail {n : ℕ} (v : Fin (n + 1) → ℤ) (x : ℤ) :
    Function.update v 0 x = Fin.cons x (Fin.tail v) := by
  conv_lhs => rw [← Fin.cons_self_tail v]
  exact Fin.update_cons_zero (v 0) (Fin.tail v) x

lemma fin_update_last_eq_snoc_init {n : ℕ} (v : Fin (n + 1) → ℤ) (x : ℤ) :
    Function.update v (Fin.last n) x = Fin.snoc (Fin.init v) x := by
  conv_lhs => rw [← Fin.snoc_init_self v]
  exact Fin.update_snoc_last (v (Fin.last n)) (Fin.init v) x

lemma generalizedInterlacingSum_left_matching
    (n : ℕ) (bottom : Fin (n + 3) → ℤ)
    (f : (Fin (n + 2) → ℤ) → ℤ) :
    generalizedInterlacingSum (n + 2) bottom f =
      generalizedInterlacingSum (n + 1) (Fin.tail bottom) (fun row =>
        extendedSum (bottom 0) (bottom 1) (fun x => f (Fin.cons x row))) -
      generalizedInterlacingSum n (Fin.tail (Fin.tail bottom))
        (fun row => f (Fin.cons (bottom 1) (Fin.cons (bottom 1) row))) := by
  rw [generalizedInterlacingSum_left_recursion]
  have hsplit :
      generalizedInterlacingSum (n + 1) (Fin.tail bottom) (fun row =>
          extendedSum (bottom 0) (bottom 1) (fun x => f (Fin.cons x row))) =
        generalizedInterlacingSum (n + 1) (Fin.tail bottom) (fun row =>
          extendedSum (bottom 0) (bottom 1 - 1) (fun x => f (Fin.cons x row))) +
        generalizedInterlacingSum (n + 1) (Fin.tail bottom)
          (fun row => f (Fin.cons (bottom 1) row)) := by
    rw [← generalizedInterlacingSum_add]
    apply generalizedInterlacingSum_congr
    intro row
    simpa using extendedSum_upper_step (bottom 0) (bottom 1 - 1)
      (fun x => f (Fin.cons x row))
  have hstep :
      generalizedInterlacingSum (n + 1) (Fin.tail bottom)
          (fun row => f (Fin.cons (bottom 1) row)) =
        generalizedInterlacingSum (n + 1)
            (Function.update (Fin.tail bottom) 0 (bottom 1 + 1))
            (fun row => f (Fin.cons (bottom 1) row)) +
          generalizedInterlacingSum n (Fin.tail (Fin.tail bottom))
            (fun row => f (Fin.cons (bottom 1) (Fin.cons (bottom 1) row))) := by
    have h := generalizedInterlacingSum_cons_step n (Fin.tail (Fin.tail bottom))
      (bottom 1) (fun row => f (Fin.cons (bottom 1) row))
    have htail : Fin.cons (bottom 1) (Fin.tail (Fin.tail bottom)) =
        Fin.tail bottom := by
      have htail := Fin.cons_self_tail (Fin.tail bottom)
      change Fin.cons (bottom 1) (Fin.tail (Fin.tail bottom)) =
        Fin.tail bottom at htail
      exact htail
    rw [htail] at h
    simpa [fin_update_zero_eq_cons_tail] using h
  rw [hsplit, hstep]
  abel

lemma generalizedInterlacingSum_right_matching
    (n : ℕ) (bottom : Fin (n + 3) → ℤ)
    (f : (Fin (n + 2) → ℤ) → ℤ) :
    generalizedInterlacingSum (n + 2) bottom f =
      generalizedInterlacingSum (n + 1) (Fin.init bottom) (fun row =>
        extendedSum (bottom (Fin.last (n + 1)).castSucc)
          (bottom (Fin.last (n + 2))) (fun x => f (Fin.snoc row x))) -
      generalizedInterlacingSum n (Fin.init (Fin.init bottom))
        (fun row => f (Fin.snoc (Fin.snoc row
          (bottom (Fin.last (n + 1)).castSucc))
          (bottom (Fin.last (n + 1)).castSucc))) := by
  change
    (generalizedInterlacingSum (n + 1) (Fin.init bottom) (fun row =>
        extendedSum (bottom (Fin.last (n + 1)).castSucc + 1)
          (bottom (Fin.last (n + 2))) (fun x => f (Fin.snoc row x))) +
      generalizedInterlacingSum (n + 1)
        (Function.update (Fin.init bottom) (Fin.last (n + 1))
          (bottom (Fin.last (n + 1)).castSucc - 1))
        (fun row => f (Fin.snoc row (bottom (Fin.last (n + 1)).castSucc)))) = _
  have hsplit :
      generalizedInterlacingSum (n + 1) (Fin.init bottom) (fun row =>
          extendedSum (bottom (Fin.last (n + 1)).castSucc)
            (bottom (Fin.last (n + 2))) (fun x => f (Fin.snoc row x))) =
        generalizedInterlacingSum (n + 1) (Fin.init bottom) (fun row =>
          extendedSum (bottom (Fin.last (n + 1)).castSucc + 1)
            (bottom (Fin.last (n + 2))) (fun x => f (Fin.snoc row x))) +
        generalizedInterlacingSum (n + 1) (Fin.init bottom)
          (fun row => f (Fin.snoc row (bottom (Fin.last (n + 1)).castSucc))) := by
    rw [← generalizedInterlacingSum_add]
    apply generalizedInterlacingSum_congr
    intro row
    simpa [add_comm] using extendedSum_lower_step (bottom (Fin.last (n + 1)).castSucc)
      (bottom (Fin.last (n + 2))) (fun x => f (Fin.snoc row x))
  have hstep :
      generalizedInterlacingSum (n + 1) (Fin.init bottom)
          (fun row => f (Fin.snoc row (bottom (Fin.last (n + 1)).castSucc))) =
        generalizedInterlacingSum (n + 1)
            (Function.update (Fin.init bottom) (Fin.last (n + 1))
              (bottom (Fin.last (n + 1)).castSucc - 1))
            (fun row => f (Fin.snoc row (bottom (Fin.last (n + 1)).castSucc))) +
          generalizedInterlacingSum n (Fin.init (Fin.init bottom))
            (fun row => f (Fin.snoc (Fin.snoc row
              (bottom (Fin.last (n + 1)).castSucc))
              (bottom (Fin.last (n + 1)).castSucc))) := by
    have h := generalizedInterlacingSum_snoc_step n (Fin.init (Fin.init bottom))
      (bottom (Fin.last (n + 1)).castSucc - 1)
      (fun row => f (Fin.snoc row (bottom (Fin.last (n + 1)).castSucc)))
    rw [show bottom (Fin.last (n + 1)).castSucc - 1 + 1 =
        bottom (Fin.last (n + 1)).castSucc by ring] at h
    have hinit : Fin.snoc (Fin.init (Fin.init bottom))
        (bottom (Fin.last (n + 1)).castSucc) = Fin.init bottom := by
      have hinit := Fin.snoc_init_self (Fin.init bottom)
      change Fin.snoc (Fin.init (Fin.init bottom))
        (bottom (Fin.last (n + 1)).castSucc) = Fin.init bottom at hinit
      exact hinit
    rw [hinit] at h
    simpa [fin_update_last_eq_snoc_init] using h
  rw [hsplit, hstep]
  abel

lemma rotateBottom_cons_cons_twice (n : ℕ) (a : ℤ) (row : Fin n → ℤ) :
    rotateBottom (rotateBottom (Fin.cons a (Fin.cons a row))) =
      Fin.snoc (Fin.snoc row (a - (n + 2 : ℕ))) (a - (n + 2 : ℕ)) := by
  rw [rotateBottom_cons, fin_snoc_cons, rotateBottom_cons]

lemma generalizedTriangleCount_descending_pair_two_step
    (n : ℕ) (s : ℤ) (hs : s * s = 1)
    (hcyclic : ∀ bottom : Fin (n + 2) → ℤ,
      generalizedTriangleCount (n + 2) bottom =
        s * generalizedTriangleCount (n + 2) (rotateBottom bottom))
    (a : ℤ) (middle : Fin (n + 1) → ℤ) :
    generalizedTriangleCount (n + 3) (Fin.cons (a + 1) (Fin.cons a middle)) =
      generalizedTriangleCount (n + 3)
        (Fin.snoc (Fin.snoc middle (a - (n + 2 : ℕ))) (a - (n + 3 : ℕ))) := by
  let left : Fin (n + 3) → ℤ := Fin.cons (a + 1) (Fin.cons a middle)
  let right : Fin (n + 3) → ℤ :=
    Fin.snoc (Fin.snoc middle (a - (n + 2 : ℕ))) (a - (n + 3 : ℕ))
  have hpoint (row : Fin n → ℤ) :
      generalizedTriangleCount (n + 2) (Fin.cons a (Fin.cons a row)) =
        generalizedTriangleCount (n + 2)
          (Fin.snoc (Fin.snoc row (a - (n + 2 : ℕ))) (a - (n + 2 : ℕ))) := by
    calc
      generalizedTriangleCount (n + 2) (Fin.cons a (Fin.cons a row)) =
          s * generalizedTriangleCount (n + 2)
            (rotateBottom (Fin.cons a (Fin.cons a row))) :=
        hcyclic _
      _ = s * (s * generalizedTriangleCount (n + 2)
            (rotateBottom (rotateBottom (Fin.cons a (Fin.cons a row))))) := by
        rw [hcyclic]
      _ = generalizedTriangleCount (n + 2)
          (Fin.snoc (Fin.snoc row (a - (n + 2 : ℕ))) (a - (n + 2 : ℕ))) := by
        rw [rotateBottom_cons_cons_twice]
        rw [← mul_assoc, hs, one_mul]
  change generalizedInterlacingSum (n + 2) left (generalizedTriangleCount (n + 2)) =
    generalizedInterlacingSum (n + 2) right (generalizedTriangleCount (n + 2))
  rw [generalizedInterlacingSum_left_matching,
    generalizedInterlacingSum_right_matching]
  have hleft0 : left 0 = a + 1 := rfl
  have hleft1 : left 1 = a := rfl
  have hleftTail : Fin.tail (Fin.tail left) = middle := by rfl
  have hrightInit : Fin.init (Fin.init right) = middle := by simp [right]
  have hrightPenult : right (Fin.last (n + 1)).castSucc = a - (n + 2 : ℕ) := by
    simp [right]
  have hrightLast : right (Fin.last (n + 2)) = a - (n + 3 : ℕ) := by
    simp [right]
  rw [hleft0, hleft1, hleftTail, hrightInit, hrightPenult, hrightLast]
  simp_rw [show a - (n + 3 : ℕ) = (a - (n + 2 : ℕ)) - 1 by
    push_cast
    ring]
  simp_rw [extendedSum_adjacent, extendedSum_pred]
  rw [generalizedInterlacingSum_zero_fun, generalizedInterlacingSum_zero_fun]
  simp only [zero_sub]
  congr 1
  apply generalizedInterlacingSum_congr
  exact hpoint

def descendingFrom (n : ℕ) (a : ℤ) : Fin n → ℤ :=
  fun i => a - i.1

@[simp]
lemma descendingFrom_zero (n : ℕ) (a : ℤ) : descendingFrom (n + 1) a 0 = a := by
  simp [descendingFrom]

@[simp]
lemma descendingFrom_one (n : ℕ) (a : ℤ) : descendingFrom (n + 2) a 1 = a - 1 := by
  simp [descendingFrom]

lemma descendingFrom_tail_tail (n : ℕ) (a : ℤ) :
    Fin.tail (Fin.tail (descendingFrom (n + 2) a)) = descendingFrom n (a - 2) := by
  funext i
  simp [descendingFrom, Fin.tail]
  ring

lemma generalizedInterlacingSum_descending_one
    (a : ℤ) (f : (Fin 1 → ℤ) → ℤ) :
    generalizedInterlacingSum 1 (descendingFrom 2 a) f = 0 := by
  rw [generalizedInterlacingSum_one_formula]
  simp only [descendingFrom_zero, descendingFrom_one, extendedSum_pred]

lemma generalizedInterlacingSum_descending_step
    (n : ℕ)
    (h : ∀ (a : ℤ) (f : (Fin n → ℤ) → ℤ),
      generalizedInterlacingSum n (descendingFrom (n + 1) a) f = 0)
    (a : ℤ) (f : (Fin (n + 2) → ℤ) → ℤ) :
    generalizedInterlacingSum (n + 2) (descendingFrom (n + 3) a) f = 0 := by
  rw [generalizedInterlacingSum_left_matching]
  have htail : Fin.tail (Fin.tail (descendingFrom (n + 3) a)) =
      descendingFrom (n + 1) (a - 2) := by
    simpa [Nat.add_assoc] using descendingFrom_tail_tail (n + 1) a
  rw [htail]
  have hfirst :
      generalizedInterlacingSum (n + 1) (Fin.tail (descendingFrom (n + 3) a))
          (fun row => extendedSum ((descendingFrom (n + 3) a) 0)
            ((descendingFrom (n + 3) a) 1) (fun x => f (Fin.cons x row))) = 0 := by
    simp only [descendingFrom_zero, descendingFrom_one, extendedSum_pred]
    rw [generalizedInterlacingSum_zero_fun]
  rw [hfirst, zero_sub, h]
  simp

lemma generalizedInterlacingSum_descending_odd
    (q : ℕ) (a : ℤ) (f : (Fin (2 * q + 1) → ℤ) → ℤ) :
    generalizedInterlacingSum (2 * q + 1) (descendingFrom (2 * q + 2) a) f = 0 := by
  induction q generalizing a with
  | zero =>
      exact generalizedInterlacingSum_descending_one a f
  | succ q ih =>
      simpa only [Nat.mul_succ, Nat.add_assoc] using
        generalizedInterlacingSum_descending_step (2 * q + 1) ih a f

lemma generalizedTriangleCount_descending_even (q : ℕ) (a : ℤ) :
    generalizedTriangleCount (2 * q + 2) (descendingFrom (2 * q + 2) a) = 0 := by
  change generalizedInterlacingSum (2 * q + 1) (descendingFrom (2 * q + 2) a)
    (generalizedTriangleCount (2 * q + 1)) = 0
  exact generalizedInterlacingSum_descending_odd q a _

end Submission.Helpers
