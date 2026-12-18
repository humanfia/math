import Submission.Obl.Clifford__trialGrowth.Pack

/-! # A Kronecker substitution certificate for bivariate polynomials

The evaluation homomorphism uses the radix as the first variable and
its W-th power as the second variable. The width W exceeds the first
degree of every intermediate polynomial whose digits are used.
-/

open Finset AddMonoidAlgebra
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Tensor
open Pack

abbrev Index := ℕ × ℕ
abbrev Poly := AddMonoidAlgebra ℤ Index

def box (m n : ℕ) := range (m+1) ×ˢ range (n+1)

theorem mem_box (m n : ℕ) (i : Index) : i ∈ box m n ↔ i.1 ≤ m ∧ i.2 ≤ n := by
  simp [box]

theorem card_box (m n : ℕ) : (box m n).card = (m+1)*(n+1) := by simp [box]

structure Data (p : Poly) (m n : ℕ) (A : ℕ) : Prop where
  support : p.coeff.support ⊆ box m n
  bound : ∀ i : Index, |p.coeff i| ≤ (A : ℤ)

section
variable {R : Type*} [CommRing R]

def mono (x y : R) : Multiplicative Index →* R where
  toFun i := x^i.toAdd.1 * y^i.toAdd.2
  map_one' := by change x^0 * y^0 = _; simp
  map_mul' i j := by
    change x^(i.toAdd.1+j.toAdd.1) * y^(i.toAdd.2+j.toAdd.2) = _
    rw [pow_add,pow_add]
    ring

def eval (x y : R) : Poly →ₐ[ℤ] R := AddMonoidAlgebra.lift _ _ _ (mono x y)

theorem eval_single (x y : R) (i : Index) (a : ℤ) :
    eval x y (AddMonoidAlgebra.single i a) = (a:R) * (x^i.1*y^i.2) := by
  rw [eval, lift_single,zsmul_eq_mul]
  rfl

theorem eval_box {p : Poly} {s : Finset Index} (hp : p.coeff.support ⊆ s) (x y : R) :
    eval x y p = ∑ i ∈ s, (p.coeff i:R) * (x^i.1*y^i.2) := by
  rw [eval, lift_apply,Finsupp.sum_of_support_subset _ hp _ (by simp)]
  exact sum_congr rfl fun i _ => zsmul_eq_mul _ _

end

variable {p q : Poly} {m n A B w b k : ℕ}

def enc (b w : ℕ) := eval ((2:ℤ)^b) (((2:ℤ)^b)^w)

def loc (w : ℕ) (i : Index) := i.1+w*i.2
def split (w j : ℕ) : Index := (j%w,j/w)

theorem loc_split {w : ℕ} (j : ℕ) : loc w (split w j) = j := Nat.mod_add_div _ _

theorem split_loc {w : ℕ} {i : Index} (hi : i.1 < w) : split w (loc w i) = i := by
  simp only [loc,split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (show 0 < w by omega), Nat.div_eq_of_lt hi,zero_add]

theorem split_range (hw : 0 < w) (j : ℕ) :
    split w j ∈ box (w-1) n ↔ j ∈ range ((n+1)*w) := by
  rw [mem_box, mem_range, ← Nat.div_lt_iff_lt_mul hw]
  unfold split
  simp only
  have hh := Nat.mod_lt j hw
  omega

theorem loc_lt (hw : 0 < w) {i : Index} (hi : i ∈ box (w-1) n) :
    loc w i < (n+1)*w := by
  have he := (mem_box _ _ _).mp hi
  rw [← mem_range,← split_range hw,split_loc (by omega : i.1 < w)]
  exact hi

theorem enc_value (hw : 0 < w) (hp : p.coeff.support ⊆ box (w-1) n) (b : ℕ) :
    enc b w p = value b ((n+1)*w) (fun j => p.coeff (split w j)) := by
  rw [enc,eval_box hp]
  unfold value
  refine sum_nbij' (loc w) (split w) (fun _ h => mem_range.mpr (loc_lt hw h))
    (fun j h => (split_range hw j).mpr h) ?_ (fun j _ => loc_split j) ?_
  · intro i hi
    have h := (mem_box _ _ _).mp hi
    exact split_loc (by omega)
  intro i hi
  have h := (mem_box _ _ _).mp hi
  simp only [split_loc (by omega : i.1 < w)]
  simp only [loc,pow_add,pow_mul,Int.cast_id]

theorem Data.widen (hp : Data p m n A) {u v C : ℕ} (hu : m ≤ u) (hv : n ≤ v) (hc : A ≤ C) :
    Data p u v C :=
  ⟨fun i hi => by
    obtain ⟨h₁,h₂⟩ := (mem_box _ _ _).mp (hp.support hi)
    exact (mem_box _ _ _).mpr ⟨h₁.trans hu,h₂.trans hv⟩,
    fun i => (hp.bound i).trans (by exact_mod_cast hc)⟩

theorem Data.refine (hp : Data p m n A) (hm : m < w) (hk : k ≤ b)
    (hA : A < 2^b)
    (h : check b ((n+1)*w) k (enc (b+2) w p)) :
    Data p m n (2^k) := by
  have hw : 0 < w := by omega
  have hp' := hp.widen (show m ≤ w-1 by omega) le_rfl le_rfl
  rw [enc_value hw hp'.support] at h
  refine ⟨hp.support,fun i => ?_⟩
  by_cases hi : p.coeff i = 0
  · simp [hi]
  have hx := hp'.support (Finsupp.mem_support_iff.mpr hi)
  have he := (mem_box _ _ _).mp hx
  have hy (j : ℕ) (_ : j < (n+1)*w) : |p.coeff (split w j)| < (2:ℤ)^b :=
    (hp.bound _).trans_lt (by exact_mod_cast hA)
  have hz := checked hk hy h (loc_lt hw hx)
  rw [split_loc (by omega : i.1 < w)] at hz
  exact_mod_cast hz


theorem Data.sub (hp : Data p m n A) (hq : Data q m n B) :
    Data (p-q) m n (A+B) := by
  constructor
  · rw [coeff_sub]
    exact Finsupp.support_sub.trans (union_subset hp.support hq.support)
  intro i
  rw [coeff_sub,Finsupp.sub_apply,Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (hp.bound i) (hq.bound i))

theorem Data.add (hp : Data p m n A) (hq : Data q m n B) :
    Data (p+q) m n (A+B) := by
  constructor
  · rw [coeff_add]
    exact Finsupp.support_add.trans (union_subset hp.support hq.support)
  intro i
  rw [coeff_add,Finsupp.add_apply,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hp.bound i) (hq.bound i))

theorem Data.smul (hp : Data p m n A) (c : ℤ) : Data (c • p) m n (c.natAbs*A) := by
  constructor
  · intro i hi
    rw [Finsupp.mem_support_iff,coeff_smul_apply,smul_eq_mul] at hi
    exact hp.support (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi))
  intro i
  rw [coeff_smul_apply,smul_eq_mul,abs_mul,Nat.cast_mul,Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left (hp.bound i) (abs_nonneg _)

theorem Data.single {i : Index} (h : i ∈ box m n) (c : ℤ) :
    Data (AddMonoidAlgebra.single i c) m n c.natAbs := by
  constructor
  · intro j hj
    rw [Finsupp.mem_support_iff,coeff_single,Finsupp.single_apply] at hj
    split at hj
    · subst j; exact h
    contradiction
  intro j
  rw [coeff_single,Finsupp.single_apply,Int.natCast_natAbs]
  split <;> simp

theorem Data.mul {r s : ℕ} (hp : Data p m n A) (hq : Data q r s B) :
    Data (p*q) (m+r) (n+s) ((m+1)*(n+1)*(A*B)) := by
  constructor
  · intro i hi
    rw [Finsupp.mem_support_iff,coeff_mul] at hi
    obtain ⟨j,hj,he⟩ := exists_ne_zero_of_sum_ne_zero hi
    obtain ⟨l,hl,he'⟩ := exists_ne_zero_of_sum_ne_zero he
    dsimp only at he'
    split at he'
    · subst i
      obtain ⟨h₁,h₂⟩ := (mem_box _ _ _).mp (hp.support hj)
      obtain ⟨h₃,h₄⟩ := (mem_box _ _ _).mp (hq.support hl)
      exact (mem_box _ _ _).mpr ⟨Nat.add_le_add h₁ h₃,Nat.add_le_add h₂ h₄⟩
    contradiction
  intro i
  rw [coeff_mul, Finsupp.sum_of_support_subset _ hp.support _ (by simp)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : ((m+1)*(n+1)*(A*B) : ℕ) = (box m n).card*(A*B) := by rw [card_box]
  rw [he,Nat.cast_mul,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro j _
  rw [Finsupp.sum]
  by_cases hx : ∃ l ∈ q.coeff.support, j+l=i
  · obtain ⟨l,hl,hle⟩ := hx
    rw [sum_eq_single_of_mem l hl,ite_eq_left hle,abs_mul,Nat.cast_mul]
    · exact mul_le_mul (hp.bound j) (hq.bound l) (abs_nonneg _) (by positivity)
    intro l' _ hne
    rw [ite_eq_right (fun h => hne (add_left_cancel (h.trans hle.symm)))]
  · rw [sum_eq_zero]
    · rw [abs_zero]; positivity
    exact fun l hl => ite_eq_right (fun he => hx ⟨l,hl,he⟩)

theorem Data.norm_le (hp : Data p m n A) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖eval x y p‖ ≤ (((m+1)*(n+1)*A : ℕ) : ℝ) := by
  rw [eval_box hp.support]
  refine (norm_sum_le _ _).trans ?_
  rw [← card_box,Nat.cast_mul,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i _
  rw [norm_mul,norm_mul,norm_pow,norm_pow,hx,hy,one_pow,one_pow,mul_one,mul_one,
    Complex.norm_intCast]
  exact_mod_cast hp.bound i


theorem enc_single (b w : ℕ) (i : Index) (a : ℤ) :
    enc b w (AddMonoidAlgebra.single i a) = a * ((2:ℤ)^b)^loc w i := by
  simp only [enc,eval_single,loc,Int.cast_id,pow_add,pow_mul]

theorem product_error {C : ℕ} {s : Index} (hp : Data p m n A) (hq : Data q m n B)
    {r : Poly} (hr : Data r m n C)
    (D : ℤ) (hw : m+m < w) (hk : k ≤ b)
    (ht : (m+1)*(n+1)*(A*B) + (m+1)*(n+1)*(D.natAbs*C) < 2^b)
    (hs : s ∈ box m n)
    (small : check b ((n+n+1)*w) k
      (enc (b+2) w p * enc (b+2) w q - D*((2:ℤ)^(b+2))^(loc w s)*enc (b+2) w r))
    {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖eval x y p * eval x y q - (D:ℂ)*(x^s.1*y^s.2)*eval x y r‖ ≤
      (((m+m+1)*(n+n+1)*2^k : ℕ) : ℝ) := by
  have hh := (hp.mul hq).sub ((Data.single hs D).mul hr)
  have he := hh.refine hw hk ht (by rw [map_sub,map_mul,map_mul,enc_single]; exact small)
  simpa only [map_sub,map_mul,eval_single] using he.norm_le hx hy


end Submission.Obl.Clifford__trialGrowth.Tensor
