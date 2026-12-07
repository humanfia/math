import Submission.ExteriorPfaffian

namespace Submission.ExteriorCombinatorics

theorem add_pow_of_sq_zero_left {R : Type*} [Semiring R]
    {a b : R} (hab : Commute a b) (ha : a ^ 2 = 0) (n : ℕ) :
    (a + b) ^ n = b ^ n + n • (a * b ^ (n - 1)) := by
  have hba (k : ℕ) : b ^ k * a = a * b ^ k :=
    (hab.pow_right k).eq.symm
  have hzero (k : ℕ) : (a * b ^ k) * a = 0 := by
    calc
      (a * b ^ k) * a = a * (b ^ k * a) := by rw [mul_assoc]
      _ = a * (a * b ^ k) := by rw [hba]
      _ = (a * a) * b ^ k := by rw [mul_assoc]
      _ = 0 := by simpa [pow_two] using congrArg (· * b ^ k) ha
  have hnsmul_mul (k : ℕ) (x y : R) : (k • x) * y = k • (x * y) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [succ_nsmul, add_mul, ih]
  have hkill (k : ℕ) : (k • (a * b ^ (k - 1))) * a = 0 := by
    rw [hnsmul_mul, hzero, nsmul_zero]
  have hnext (k : ℕ) :
      (k • (a * b ^ (k - 1))) * b = k • (a * b ^ k) := by
    cases k with
    | zero => simp
    | succ k =>
        rw [hnsmul_mul]
        simp only [Nat.succ_sub_one, mul_assoc, pow_succ]
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (a + b) ^ (n + 1) = (a + b) ^ n * (a + b) := by
          rw [pow_succ]
        _ = (b ^ n + n • (a * b ^ (n - 1))) * (a + b) := by
          rw [ih]
        _ = b ^ n * a + b ^ n * b +
            (n • (a * b ^ (n - 1))) * a +
            (n • (a * b ^ (n - 1))) * b := by
          simp only [add_mul, mul_add]
          ac_rfl
        _ = a * b ^ n + b ^ (n + 1) + 0 + n • (a * b ^ n) := by
          rw [hba, pow_succ, hkill, hnext]
        _ = b ^ (n + 1) + (n + 1) • (a * b ^ n) := by
          rw [add_nsmul, one_nsmul]
          ac_rfl

theorem commute_list_sum {R : Type*} [Semiring R]
    {a : R} {l : List R} (h : ∀ b ∈ l, Commute a b) :
    Commute a l.sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
      rw [List.sum_cons]
      exact (h b (by simp)).add_right
        (ih fun c hc => h c (by simp [hc]))

/-- The elementary symmetric sum of degree `n`, with the order inherited
from the list.  It is useful in noncommutative rings when the listed terms
are nevertheless pairwise commuting. -/
def elementary {R : Type*} [Semiring R] : ℕ → List R → R
  | 0, _ => 1
  | _ + 1, [] => 0
  | n + 1, a :: l => elementary (n + 1) l + a * elementary n l

@[simp]
theorem elementary_zero {R : Type*} [Semiring R] (l : List R) :
    elementary 0 l = 1 := by
  cases l <;> rfl

@[simp]
theorem elementary_succ_nil {R : Type*} [Semiring R] (n : ℕ) :
    elementary (n + 1) ([] : List R) = 0 := rfl

@[simp]
theorem elementary_succ_cons {R : Type*} [Semiring R]
    (n : ℕ) (a : R) (l : List R) :
    elementary (n + 1) (a :: l) =
      elementary (n + 1) l + a * elementary n l := rfl

/-- For pairwise commuting square-zero elements, the power of their sum is
the factorial multiple of the corresponding elementary symmetric sum. -/
theorem list_sum_pow_eq_factorial_nsmul_elementary {R : Type*} [Semiring R]
    (l : List R) (hsq : ∀ a ∈ l, a ^ 2 = 0)
    (hcomm : l.Pairwise fun a b => Commute a b) (n : ℕ) :
    l.sum ^ n = n.factorial • elementary n l := by
  induction l generalizing n with
  | nil =>
      cases n <;> simp [elementary]
  | cons a l ih =>
      have ha : a ^ 2 = 0 := hsq a (by simp)
      have hsqTail : ∀ b ∈ l, b ^ 2 = 0 := by
        intro b hb
        exact hsq b (by simp [hb])
      have hpair : l.Pairwise fun b c => Commute b c := hcomm.tail
      have hhead : ∀ b ∈ l, Commute a b :=
        (List.pairwise_cons.mp hcomm).1
      have hab : Commute a l.sum := commute_list_sum hhead
      cases n with
      | zero => simp [elementary]
      | succ n =>
          rw [List.sum_cons, add_pow_of_sq_zero_left hab ha,
            ih hsqTail hpair (n + 1)]
          simp only [Nat.succ_sub_one]
          rw [ih hsqTail hpair n, elementary_succ_cons,
            Nat.factorial_succ, nsmul_add]
          congr 1
          simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_succ]
          have hfactor :
              a * ((n.factorial : R) * elementary n l) =
                (n.factorial : R) * (a * elementary n l) := by
            rw [← mul_assoc, ← Nat.cast_comm n.factorial a, mul_assoc]
          simp only [hfactor, mul_assoc]

/-- The elementary symmetric sum is the sum of the ordered products of all
fixed-length sublists.  Unlike the usual commutative-ring formulation, this
statement also records the inherited order and therefore works in an arbitrary
semiring. -/
theorem elementary_eq_sum_sublistsLen_prod {R : Type*} [Semiring R] :
    ∀ (n : ℕ) (l : List R),
      elementary n l = ((l.sublistsLen n).map List.prod).sum := by
  intro n l
  induction l generalizing n with
  | nil =>
      cases n <;> simp [elementary, List.sublistsLen_zero,
        List.sublistsLen_succ_nil]
  | cons a l ih =>
      cases n with
      | zero =>
          simp [elementary, List.sublistsLen_zero]
      | succ n =>
          rw [elementary_succ_cons, List.sublistsLen_succ_cons,
            List.map_append, List.sum_append, ih, List.map_map, ih]
          congr 1
          rw [← List.sum_map_mul_left]
          rfl

/-- A square-zero, pairwise-commuting list expands as the factorial multiple
of the sum over its fixed-length sublists. -/
theorem list_sum_pow_eq_factorial_nsmul_sum_sublistsLen_prod
    {R : Type*} [Semiring R]
    (l : List R) (hsq : ∀ a ∈ l, a ^ 2 = 0)
    (hcomm : l.Pairwise fun a b => Commute a b) (n : ℕ) :
    l.sum ^ n =
      n.factorial • ((l.sublistsLen n).map List.prod).sum := by
  rw [list_sum_pow_eq_factorial_nsmul_elementary l hsq hcomm n,
    elementary_eq_sum_sublistsLen_prod]

def listSubsetProduct {α R : Type*} [DecidableEq α] [Monoid R]
    (f : α → R) (l : List α) (A : Finset α) : R :=
  ((l.filter (· ∈ A)).map f).prod

theorem listSubsetProduct_cons_of_not_mem {α R : Type*}
    [DecidableEq α] [Monoid R] (f : α → R) (a : α)
    (l : List α) (A : Finset α) (ha : a ∉ A) :
    listSubsetProduct f (a :: l) A = listSubsetProduct f l A := by
  simp [listSubsetProduct, ha]

theorem listSubsetProduct_cons_insert {α R : Type*}
    [DecidableEq α] [Monoid R] (f : α → R) (a : α)
    (l : List α) (A : Finset α) (hal : a ∉ l) :
    listSubsetProduct f (a :: l) (insert a A) =
      f a * listSubsetProduct f l A := by
  unfold listSubsetProduct
  rw [List.filter_cons_of_pos (by simp)]
  rw [List.map_cons, List.prod_cons]
  congr 1
  apply congrArg List.prod
  apply congrArg (List.map f)
  apply List.filter_congr
  intro x hx
  have hxa : x ≠ a := by
    intro h
    subst x
    exact hal hx
  simp [hxa]

/-- Reindex the fixed-length sublist expansion by finite subsets of the label
list.  The product retains the order in which the labels occur in the list,
so no commutativity assumption is needed. -/
theorem elementary_map_eq_sum_powersetCard {α R : Type*}
    [DecidableEq α] [Semiring R] (f : α → R) :
    ∀ (n : ℕ) (l : List α), l.Nodup →
      elementary n (l.map f) =
        ∑ A ∈ l.toFinset.powersetCard n, listSubsetProduct f l A := by
  intro n l hl
  induction l generalizing n with
  | nil =>
      cases n <;> simp [listSubsetProduct]
  | cons a l ih =>
      have hal : a ∉ l := (List.nodup_cons.mp hl).1
      have hlnodup : l.Nodup := (List.nodup_cons.mp hl).2
      have hat : a ∉ l.toFinset := by simpa using hal
      cases n with
      | zero =>
          simp [listSubsetProduct]
      | succ n =>
          simp only [List.map_cons]
          rw [elementary_succ_cons, ih (n + 1) hlnodup, ih n hlnodup]
          rw [List.toFinset_cons, Finset.powersetCard_succ_insert hat]
          have hdisjoint :
              Disjoint (l.toFinset.powersetCard (n + 1))
                ((l.toFinset.powersetCard n).image (insert a)) := by
            rw [Finset.disjoint_left]
            intro A hA hAimage
            obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hAimage
            exact hat ((Finset.mem_powersetCard.mp hA).1
              (Finset.mem_insert_self a B))
          rw [Finset.sum_union hdisjoint]
          congr 1
          · apply Finset.sum_congr rfl
            intro A hA
            have haA : a ∉ A := by
              exact fun haA =>
                hat ((Finset.mem_powersetCard.mp hA).1 haA)
            rw [listSubsetProduct_cons_of_not_mem f a l A haA]
          · rw [Finset.sum_image]
            · rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro A hA
              rw [listSubsetProduct_cons_insert f a l A hal]
            · intro A hA B hB hAB
              apply Finset.ext
              intro x
              by_cases hxa : x = a
              · subst x
                have haA : a ∉ A :=
                  fun ha => hat ((Finset.mem_powersetCard.mp hA).1 ha)
                have haB : a ∉ B :=
                  fun hb => hat ((Finset.mem_powersetCard.mp hB).1 hb)
                simp [haA, haB]
              · have hx := Finset.ext_iff.mp hAB x
                simpa [hxa] using hx

noncomputable def vectorWedge {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) : ExteriorAlgebra ℝ V :=
  ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y

theorem vectorWedge_sq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) : vectorWedge x y ^ 2 = 0 := by
  have hswap : ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x =
      -(ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) := by
    rw [eq_neg_iff_add_eq_zero]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  rw [pow_two, vectorWedge]
  calc
    (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) *
        (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) =
      ExteriorAlgebra.ι ℝ x *
        (ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) *
          ExteriorAlgebra.ι ℝ y := by ac_rfl
    _ = ExteriorAlgebra.ι ℝ x *
        (-(ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y)) *
          ExteriorAlgebra.ι ℝ y := by rw [hswap]
    _ = -((ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ x) *
        (ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ y)) := by
      simp only [mul_neg, neg_mul]
      ac_rfl
    _ = 0 := by simp

theorem vectorWedge_comm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y z w : V) : Commute (vectorWedge x y) (vectorWedge z w) := by
  have hswap (a b : V) :
      ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b =
        -(ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ a) := by
    rw [eq_neg_iff_add_eq_zero]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  show vectorWedge x y * vectorWedge z w =
    vectorWedge z w * vectorWedge x y
  simp only [vectorWedge]
  calc
    (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) *
        (ExteriorAlgebra.ι ℝ z * ExteriorAlgebra.ι ℝ w) =
      ExteriorAlgebra.ι ℝ x *
        (ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ z) *
          ExteriorAlgebra.ι ℝ w := by ac_rfl
    _ = ExteriorAlgebra.ι ℝ x *
        (-(ExteriorAlgebra.ι ℝ z * ExteriorAlgebra.ι ℝ y)) *
          ExteriorAlgebra.ι ℝ w := by rw [hswap]
    _ = -((ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ z) *
        ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ w) := by
      simp only [mul_neg, neg_mul]
      ac_rfl
    _ = -((-(ExteriorAlgebra.ι ℝ z * ExteriorAlgebra.ι ℝ x)) *
        ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ w) := by
      rw [hswap x z]
    _ = ExteriorAlgebra.ι ℝ z * ExteriorAlgebra.ι ℝ x *
        ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ w := by
      simp only [neg_mul, neg_neg]
    _ = ExteriorAlgebra.ι ℝ z *
        (ExteriorAlgebra.ι ℝ x *
          (ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ w)) := by ac_rfl
    _ = ExteriorAlgebra.ι ℝ z *
        (ExteriorAlgebra.ι ℝ x *
          (-(ExteriorAlgebra.ι ℝ w * ExteriorAlgebra.ι ℝ y))) := by
      rw [hswap y w]
    _ = ExteriorAlgebra.ι ℝ z *
        (-((ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ w) *
          ExteriorAlgebra.ι ℝ y)) := by
      simp only [mul_neg]
      ac_rfl
    _ = ExteriorAlgebra.ι ℝ z *
        (-((-(ExteriorAlgebra.ι ℝ w * ExteriorAlgebra.ι ℝ x)) *
          ExteriorAlgebra.ι ℝ y)) := by
      rw [hswap x w]
    _ = (ExteriorAlgebra.ι ℝ z * ExteriorAlgebra.ι ℝ w) *
        (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) := by
      simp only [neg_mul, neg_neg]
      ac_rfl

theorem smul_vectorWedge_sq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : ℝ) (x y : V) : (r • vectorWedge x y) ^ 2 = 0 := by
  rw [pow_two, smul_mul_assoc, mul_smul_comm, smul_smul,
    show vectorWedge x y * vectorWedge x y = 0 by
      simpa [pow_two] using vectorWedge_sq x y,
    smul_zero]

theorem smul_vectorWedge_comm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r s : ℝ) (x y z w : V) :
    Commute (r • vectorWedge x y) (s • vectorWedge z w) := by
  show (r • vectorWedge x y) * (s • vectorWedge z w) =
    (s • vectorWedge z w) * (r • vectorWedge x y)
  rw [smul_mul_smul_comm, smul_mul_smul_comm,
    (vectorWedge_comm x y z w).eq, mul_comm r s]

end Submission.ExteriorCombinatorics
