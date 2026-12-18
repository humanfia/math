import Submission.Obl.Clifford__trialGrowth.Clip
import Submission.Obl.Clifford__trialGrowth.Series

/-! # Encoding cosine series

A shifted univariate Chebyshev series has an ordinary polynomial after
multiplication by the central power of the unit-circle variable. Use
the same operations over bivariate polynomials, integers and ℂ.
-/
open Finset Set
open Submission.Lib.CliffordAngular.Spectral (cheb)
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Series
open Tensor Pack

section
variable {R S : Type*} [CommRing R] [CommRing S]

def outer (m : ℕ) (X : R) (i : ℕ) : List R → R
  | [] => 0
  | a :: l => (X^(m+(i+1))+X^(m-(i+1)))*a + outer m X (i+1) l

def sym (m : ℕ) (X : R) (l : List R) := X^m*l.headD 0 + outer m X 0 l.tail

theorem outer_map (f : R →+* S) (m : ℕ) (X : R) (i : ℕ) (l : List R) :
    f (outer m X i l) = outer m (f X) i (l.map f) := by
  induction l generalizing i with
  | nil => simp [outer]
  | cons a l ih => simp only [outer,List.map_cons,map_add,map_mul,map_pow,ih]

theorem sym_map (f : R →+* S) (m : ℕ) (X : R) (l : List R) :
    f (sym m X l) = sym m (f X) (l.map f) := by
  cases l <;> simp [sym,outer_map]

end

def slide (n : ℕ) (z : ℤ) : ℤ :=
  if z < 0 then -((z.natAbs <<< n : ℕ):ℤ) else ((z.natAbs <<< n : ℕ):ℤ)

theorem slide_eq (n : ℕ) (z : ℤ) : slide n z = (2:ℤ)^n*z := by
  simp only [slide,Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Int.natCast_natAbs,Nat.cast_ofNat]
  split
  · rw [abs_of_neg (by assumption)]; ring
  · rw [abs_of_nonneg (by omega)]; ring

/-- The computational version uses only arithmetic on integers and
binary shifts. -/
def side (b m i : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: l =>
    slide (b*(m+(i+1))) a + slide (b*(m-(i+1))) a + side b m (i+1) l

def place (b m : ℕ) (l : List ℤ) := slide (b*m) (l.headD 0) + side b m 0 l.tail

theorem side_eq (b m i : ℕ) (l : List ℤ) :
    side b m i l = outer m ((2:ℤ)^b) i l := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => simp only [side,outer,ih,slide_eq,pow_mul,add_mul]

theorem place_eq (b m : ℕ) (l : List ℤ) :
    place b m l = sym m ((2:ℤ)^b) l := by
  simp only [place,sym,side_eq,slide_eq,pow_mul]

noncomputable section

def wave (t : ℝ) := Complex.exp (Real.arccos (2*t-1) * Complex.I)

theorem norm_wave (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem mode (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (2:ℂ)*cheb j (2*t-1) = wave t ^ j + (wave t ^ j)⁻¹ := by
  have he : cheb j (2*t-1) =
      Real.cos ((j:ℝ)*Real.arccos (2*t-1)) := by
    have h := Polynomial.Chebyshev.T_real_cos (Real.arccos (2*t-1)) j
    rw [Real.cos_arccos (by linarith [ht.1]) (by linarith [ht.2]),Int.cast_natCast] at h
    exact h
  rw [he,Complex.ofReal_cos,Complex.ofReal_mul,Complex.ofReal_natCast,wave,
    ← Complex.exp_nat_mul,← Complex.exp_neg,← mul_assoc,← neg_mul,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.sin_neg,Complex.cos_neg]
  ring

theorem wave_basis {i m : ℕ} (hi : i ≤ m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    wave t^(m+i)+wave t^(m-i) = wave t^m * (2*cheb i (2*t-1)) := by
  have hx : wave t ^ i ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hh : wave t^(m-i) = wave t^m / wave t^i := by
    rw [eq_div_iff hx,← pow_add,Nat.sub_add_cancel hi]
  rw [mode _ _ ht,hh,pow_add,div_eq_mul_inv]
  ring

def castScale (c : ℂ) : ℝ →+ ℂ where
  toFun x := c * x
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

theorem outer_eq (m i : ℕ) (c : ℂ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    {l : List ℝ} (hl : i + l.length ≤ m) :
    outer m (wave t) i (l.map (castScale c)) = wave t^m * c * rest i l t := by
  induction l generalizing i with
  | nil => simp [rest,outer]
  | cons a l ih =>
    simp only [List.length_cons] at hl
    rw [List.map_cons,outer,rest,wave_basis (by omega : i+1 ≤ m) t ht,ih _ (by omega)]
    change _ * (c * (a:ℂ)) + _ = _
    push_cast
    ring

theorem sym_eq (m : ℕ) (c : ℂ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    {l : List ℝ} (hl : l.length ≤ m+1) :
    sym m (wave t) (l.map (castScale c)) = wave t^m * c * run l t := by
  unfold sym run
  rw [← List.map_tail, outer_eq m 0 c t ht (by simp;omega), head_map]
  change _ * (c * (l.headD 0:ℂ)) + _ = _
  push_cast
  ring


open AddMonoidAlgebra

variable {m n a b i j : ℕ}

theorem zero_data (m n a : ℕ) : Data 0 m n a := by
  constructor
  · simp
  intro i
  simp

theorem diff_bound (i n l : ℕ) (h : i+l ≤ n) :
    (4*((i:ℤ)+1)).natAbs ≤ 4*(n+1) := by
  rw [Int.natAbs_mul,Int.natAbs_add_of_nonneg (by positivity) (by positivity)]
  simp only [Int.natAbs_natCast]
  norm_num
  omega

variable {r s : ℕ} {L : List Poly}

theorem head_data (h : ∀ p ∈ L, Data p r s a) : Data (L.headD 0) r s a := by
  cases L with
  | nil => exact zero_data ..
  | cons p l => exact h p List.mem_cons_self

theorem tail_data (h : ∀ p ∈ L, Data p r s a) : ∀ p ∈ L.tail, Data p r s a :=
  fun _ hp => h _ (List.mem_of_mem_tail hp)

theorem back_data (hL : i+L.length ≤ n+1) (h : ∀ p ∈ L, Data p r s a) :
    ∀ p ∈ back i L, Data p r s (L.length*(4*(n+2)*a)) := by
  induction L generalizing i with
  | nil => simp [back]
  | cons p l ih =>
    rw [List.length_cons] at hL
    have hr := ih (i := i+1) (by omega) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h₀ := head_data (tail_data hr)
    have h₁ := (h p List.mem_cons_self).smul (4*((i:ℤ)+1))
    have hn := Nat.mul_le_mul_right a (diff_bound _ _ _ hL)
    simp only [back,List.length_cons,List.mem_cons]
    rw [Nat.succ_mul l.length]
    rintro q (rfl | hq)
    · exact (h₁.add h₀).widen le_rfl le_rfl (by rw [add_comm]; exact Nat.add_le_add_left hn _)
    exact (hr _ hq).widen le_rfl le_rfl (by omega)

theorem diff_data (hL : L.length ≤ n+1) (h : ∀ p ∈ L, Data p r s a) :
    ∀ p ∈ diff L, Data p r s ((n+1)*(4*(n+2)*a)) := by
  have hl : L.tail.length ≤ n+1 := by simp; omega
  exact fun _ hp => (back_data (i := 0) (zero_add _ |>.trans_le hl)
    (tail_data h) _ hp).widen le_rfl le_rfl (Nat.mul_le_mul_right _ hl)

def axis (e : Index) := AddMonoidAlgebra.single e (1:ℤ)

theorem axis_data (e : Index) (hi : i ≤ 2*m) :
    Data ((axis e)^i) (2*m*e.1) (2*m*e.2) 1 := by
  rw [axis,single_pow,one_pow]
  have h : i • e ∈ box (2*m*e.1) (2*m*e.2) := by
    rw [mem_box]
    simpa [smul_eq_mul] using And.intro (Nat.mul_le_mul_right e.1 hi)
      (Nat.mul_le_mul_right e.2 hi)
  exact Data.single h _

def size (m : ℕ) (e : Index) (a : ℕ) :=
  (2*m*e.1+1)*(2*m*e.2+1)*(1*a)

theorem outer_data (e : Index) (hL : i+L.length ≤ m)
    (h : ∀ p ∈ L, Data p r s a) :
    Data (outer m (axis e) i L) (2*m*e.1+r) (2*m*e.2+s)
      (L.length*(size m e a + size m e a)) := by
  induction L generalizing i with
  | nil => exact zero_data ..
  | cons p l ih =>
    rw [List.length_cons] at hL
    have ht := ih (i := i+1) (by omega) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p List.mem_cons_self
    rw [outer,add_mul,List.length_cons,Nat.succ_mul l.length,add_comm (l.length*_)]
    exact (((axis_data e (show m+(i+1) ≤ 2*m by omega)).mul hp).add
      ((axis_data e (show m-(i+1) ≤ 2*m by omega)).mul hp)).add ht

theorem sym_data (e : Index) (hL : L.length ≤ m+1)
    (h : ∀ p ∈ L, Data p r s a) :
    Data (sym m (axis e) L) (2*m*e.1+r) (2*m*e.2+s)
      ((2*m+1)*size m e a) := by
  have hh := (axis_data e (show m ≤ 2*m by omega)).mul (head_data h)
  have ht : 0+L.tail.length ≤ m := by simp;omega
  have hl := outer_data e ht (tail_data h)
  refine (hh.add hl).widen le_rfl le_rfl ?_
  change size m e a + _ ≤ _
  nlinarith only [Nat.mul_le_mul_right (size m e a) ht]

end
end Submission.Obl.Clifford__trialGrowth.Series

