import Submission.Obl.Quartic__forrelation_integer_program.Layers

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_integer_program

abbrev Bits (d : ℕ) := Fin d → Bool

/-- The unnormalized binary character kernel. -/
def kernel (d : ℕ) (x y : Bits d) : ℤ :=
  ∏ b, if x b && y b then -1 else 1

@[simp] theorem kernel_cons {d : ℕ} (b c : Bool) (x y : Bits d) :
    kernel (d + 1) (Fin.cons b x) (Fin.cons c y) =
      (if b && c then (-1 : ℤ) else 1) * kernel d x y := by
  simp [kernel, Fin.prod_univ_succ]

@[simp] theorem kernel_zero (d : ℕ) (y : Bits d) :
    kernel d (fun _ => false) y = 1 := by simp [kernel]

/-- Lift a layer to each of two halves independently. -/
def Layer.lift {n d : ℕ} (G : Layer n (Bits d)) : Layer n (Bits (d + 1)) where
  op x := G.op (Fin.tail x)
  left x := Fin.cons (x 0) (G.left (Fin.tail x))
  right x := Fin.cons (x 0) (G.right (Fin.tail x))
  control x := G.control (Fin.tail x)

@[simp] theorem Layer.lift_eval {n d : ℕ} (G : Layer n (Bits d))
    (a : Fin n → Bool) (v : Bits (d + 1) → ℤ) (b : Bool) (x : Bits d) :
    G.lift.eval a v (Fin.cons b x) =
      G.eval a (fun y => v (Fin.cons b y)) x := by
  simp [Layer.eval, Layer.lift]

theorem run_lift {n d : ℕ} (gs : List (Layer n (Bits d)))
    (a : Fin n → Bool) (v : Bits (d + 1) → ℤ) (b : Bool) (x : Bits d) :
    run (gs.map Layer.lift) a v (Fin.cons b x) =
      run gs a (fun y => v (Fin.cons b y)) x := by
  induction gs generalizing v with
  | nil => rfl
  | cons G gs ih =>
      simp only [List.map_cons, run_cons, ih]
      congr 1

/-- The first butterfly combines corresponding entries of the two halves. -/
def headLayer {n : ℕ} (d : ℕ) (dummy : Fin n) : Layer n (Bits (d + 1)) where
  op x := if x 0 then 1 else 0
  left x := Fin.cons false (Fin.tail x)
  right x := Fin.cons true (Fin.tail x)
  control _ := dummy

@[simp] theorem headLayer_eval {n d : ℕ} (dummy : Fin n)
    (a : Fin n → Bool) (v : Bits (d + 1) → ℤ) (b : Bool) (x : Bits d) :
    (headLayer d dummy).eval a v (Fin.cons b x) =
      if b then v (Fin.cons false x) - v (Fin.cons true x)
      else v (Fin.cons false x) + v (Fin.cons true x) := by
  cases b <;> simp [headLayer, Layer.eval]

/-- Exactly one full-vector butterfly layer per binary coordinate. -/
def walshLayers {n : ℕ} (dummy : Fin n) : (d : ℕ) → List (Layer n (Bits d))
  | 0 => []
  | d + 1 => headLayer d dummy :: (walshLayers dummy d).map Layer.lift

@[simp] theorem walshLayers_length {n : ℕ} (dummy : Fin n) (d : ℕ) :
    (walshLayers dummy d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [walshLayers, ih]

/-- Splitting a sum over binary tuples into its first bit and its tail. -/
theorem sum_bits_cons {R : Type*} [AddCommMonoid R] {d : ℕ}
    (f : Bits (d + 1) → R) :
    (∑ p, f p) = (∑ p : Bits d, f (Fin.cons false p)) +
      ∑ p : Bits d, f (Fin.cons true p) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => Bool)).sum_comp f,
    Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  exact add_comm _ _

/-- The butterfly network computes precisely the product-sign kernel. -/
theorem walshLayers_eval {n : ℕ} (dummy : Fin n) (d : ℕ)
    (a : Fin n → Bool) (v : Bits d → ℤ) (x : Bits d) :
    run (walshLayers dummy d) a v x = ∑ y, kernel d x y * v y := by
  induction d with
  | zero =>
      have hx : x = (fun i : Fin 0 => false) := Subsingleton.elim _ _
      subst x
      simp only [walshLayers, run_nil, kernel, Fin.prod_univ_zero, one_mul,
        Fintype.sum_unique]
      congr 1
      exact Subsingleton.elim _ _
  | succ d ih =>
      obtain ⟨b, x, rfl⟩ := Fin.exists_cons x
      simp only [walshLayers, run_cons, run_lift, ih, headLayer_eval]
      rw [sum_bits_cons]
      simp only [kernel_cons]
      cases b <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true,
        if_false, if_true, one_mul, neg_one_mul]
      · simp only [mul_add, Finset.sum_add_distrib]
      · simp only [mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
        ring

/-- Binary coordinates of bounded natural numbers.
Adapted from: here:o002, QuantumWalsh.lean in frozen split s006
(x0019, 040465c), own-workspace code. -/
def finBits (d : ℕ) (p : Fin (2 ^ d)) : Bits d := fun b => p.val.testBit b.val

theorem finBits_injective (d : ℕ) : Function.Injective (finBits d) := by
  intro p q h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < d
  · exact congrFun h ⟨b, hb⟩
  · have hd : d ≤ b := by omega
    have hp : p.val < 2 ^ b := lt_of_lt_of_le p.isLt
      (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd)
    have hq : q.val < 2 ^ b := lt_of_lt_of_le q.isLt
      (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd)
    rw [Nat.testBit_lt_two_pow hp, Nat.testBit_lt_two_pow hq]

noncomputable def finBitsEquiv (d : ℕ) : Fin (2 ^ d) ≃ Bits d :=
  Equiv.ofBijective (finBits d)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨finBits_injective d, by simp⟩)

private theorem four_pow_eq_two_pow (t : ℕ) : 4 ^ t = 2 ^ (2 * t) := by
  rw [pow_mul]
  norm_num

noncomputable def forrelationBits (t : ℕ) : Fin (4 ^ t) ≃ Bits (2 * t) :=
  (finCongr (four_pow_eq_two_pow t)).trans (finBitsEquiv (2 * t))

@[simp] theorem forrelationBits_apply (t : ℕ) (p : Fin (4 ^ t)) (b : Fin (2 * t)) :
    forrelationBits t p b = p.val.testBit b.val := rfl

end Submission.Obl.Quartic__forrelation_integer_program
