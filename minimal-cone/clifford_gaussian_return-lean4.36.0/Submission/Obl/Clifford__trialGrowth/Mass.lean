import Submission.Obl.Clifford__trialGrowth.Tensor

/-! # Exact sum of absolute coefficients

This uses the suggestion from x0106's 21:31 UTC post on root to
combine high sign bits and reduction modulo the radix minus one.
The code below works with the signed integer evaluation in Pack.
-/

open Finset
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Pack

def positive (b n : ℕ) (x : ℤ) : ℕ :=
  let R := rep (b+2) n
  let M := bit (b+1)
  let v := (x + ((M*R:ℕ):ℤ)).toNat
  let lo := v &&& ((M-1)*R)
  let f := (v-lo) >>> (b+1)
  lo &&& ((M-1)*f)

def magnitude (b n : ℕ) (x : ℤ) :=
  ((2*((positive b n x):ℤ)-x) % (((bit (b+2) : ℕ):ℤ)-1)).toNat

variable {b n : ℕ} {f g : ℕ → ℕ} {a : ℕ → ℤ}

theorem and_pack (hf : ∀ i < n, f i < 2^b) (hg : ∀ i < n, g i < 2^b) :
    pack b n f &&& pack b n g = pack b n (fun i => f i &&& g i) := by
  have h : pack b n f &&& pack b n g < (2^b)^n := lt_of_le_of_lt Nat.and_le_left
    (pack_lt _ _ _ hf)
  rw [← Nat.mod_eq_of_lt h,mod_eq_pack]
  unfold pack
  refine sum_congr rfl fun i hi => ?_
  simp only [digit_and,← show ∀ h : ℕ → ℕ, pack b n h =
    ∑ j ∈ range n, h j * (2^b)^j from fun _ => rfl,
    digit_pack hf (mem_range.mp hi),digit_pack hg (mem_range.mp hi)]

theorem pack_scale (b n d : ℕ) (f : ℕ → ℕ) :
    pack b n (fun i => d*f i) = d * pack b n f := by
  simp only [pack,mul_sum,mul_assoc]

theorem pack_plus (b n : ℕ) (f g : ℕ → ℕ) :
    pack b n (fun i => f i+g i) = pack b n f + pack b n g := by
  simp only [pack,add_mul,sum_add_distrib]

theorem low_mask (hf : ∀ i < n, f i < 2^(b+2)) :
    pack (b+2) n f &&& ((2^(b+1)-1)*rep (b+2) n) =
      pack (b+2) n (fun i => f i % 2^(b+1)) := by
  have h : 2^(b+1)-1 < 2^(b+2) := by
    rw [show b+2 = b+1+1 by omega,pow_succ 2 (b+1)]
    have : 0 < 2^(b+1) := by positivity
    omega
  rw [← pack_const (by omega), and_pack hf (fun _ _ => h)]
  simp only [Nat.and_two_pow_sub_one_eq_mod]

theorem bits (b n : ℕ) (f : ℕ → ℕ) :
    (pack (b+2) n f - pack (b+2) n (fun i => f i % 2^(b+1))) >>> (b+1) =
      pack (b+2) n (fun i => f i / 2^(b+1)) := by
  have he : pack (b+2) n (fun i => 2^(b+1)*(f i / 2^(b+1)) + f i % 2^(b+1)) =
      pack (b+2) n f := by simp only [Nat.div_add_mod]
  rw [pack_plus,pack_scale] at he
  rw [Nat.shiftRight_eq_div_pow, ← he,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by positivity)]

theorem select (b : ℕ) {z : ℤ} (hz : |z| < (2:ℤ)^b) :
    let f := (z+(2:ℤ)^(b+1)).toNat
    f % 2^(b+1) &&& ((2^(b+1)-1)*(f / 2^(b+1))) = z.toNat := by
  intro f
  have ht : 0 < (2:ℤ)^b := by positivity
  have hr : ((2^(b+1):ℕ):ℤ) = (2:ℤ)^b*2 := by rw [pow_succ]; norm_cast
  have hf : (f : ℤ) = z+(2:ℤ)^b*2 := by
    unfold f
    rw [pow_succ,Int.toNat_of_nonneg (by have := abs_lt.mp hz; omega)]
  have h := abs_lt.mp hz
  by_cases he : 0 ≤ z
  · rw [show f = z.toNat + 2^(b+1) * 1 by omega,
      Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (by omega : z.toNat < 2^(b+1)),
      Nat.mod_eq_of_lt (by omega : z.toNat < 2^(b+1)),zero_add,mul_one,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : z.toNat < 2^(b+1))]
  · rw [Nat.div_eq_of_lt (by omega : f < 2^(b+1)),mul_zero,Nat.and_zero]
    omega


theorem pos_eval (ha : ∀ i < n, |a i| < (2:ℤ)^b) :
    positive b n (value (b+2) n a) = pack (b+2) n (fun i => (a i).toNat) := by
  let u := fun i => a i+(2:ℤ)^(b+1)
  let v := fun i => (u i).toNat
  have hv (i : ℕ) (hi : i < n) : 0 ≤ u i ∧ v i < 2^(b+2) := by
    have he := abs_lt.mp (ha i hi)
    have hh : ((2^b:ℕ):ℤ) = (2:ℤ)^b := by norm_cast
    simp only [u,v,pow_add]
    norm_num
    omega
  have hp : value (b+2) n a + (2:ℤ)^(b+1)*rep (b+2) n = (pack (b+2) n v:ℤ) := by
    rw [← value_const (by omega),← value_add]
    exact value_pack (fun i hi => (hv i hi).1)
  have h₁ : 0 < 2^(b+1) := by positivity
  have h₂ : 2^(b+2) = 2^(b+1)*2 := pow_succ _ _
  have h₃ (i : ℕ) (hi : i < n) : (2^(b+1)-1)*(v i / 2^(b+1)) < 2^(b+2) := by
    have hd := (hv i hi).2
    rw [h₂] at hd
    have h := Nat.div_lt_of_lt_mul hd
    have he := Nat.mul_le_mul_left (2^(b+1)-1) (show v i / 2^(b+1) ≤ 1 by omega)
    omega
  simp only [positive,bit_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hp,Int.toNat_natCast]
  rw [low_mask (fun i hi => (hv i hi).2), bits,← pack_scale,
    and_pack (fun i _ => (Nat.mod_lt _ h₁).trans (by omega)) h₃]
  unfold pack
  exact sum_congr rfl fun i hi => congrArg (· * (2^(b+2))^i) (select b (ha i (mem_range.mp hi)))

theorem unsigned (ha : ∀ i < n, |a i| < (2:ℤ)^b) :
    2*(positive b n (value (b+2) n a) : ℤ)-value (b+2) n a =
      value (b+2) n (fun i => |a i|) := by
  rw [pos_eval ha]
  unfold value pack
  push_cast
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_assoc,←sub_mul,show 2*((a i).toNat:ℤ)-a i = |a i| by rcases le_total 0 (a i) with hi|hi <;> simp [abs_of_nonneg,abs_of_nonpos,hi]; omega]

theorem magnitude_eq {A : ℕ} (hA : A < 2^b) (hn : n*A+1 < 2^(b+2))
    (ha : ∀ i < n, |a i| ≤ (A:ℤ)) :
    (magnitude b n (value (b+2) n a):ℤ) = ∑ i ∈ range n, |a i| := by
  have hd : (2:ℤ)^(b+2) ≡ 1 [ZMOD (2:ℤ)^(b+2)-1] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr (dvd_refl _))
  have hc : value (b+2) n (fun i => |a i|) ≡ ∑ i ∈ range n, |a i|
      [ZMOD (2:ℤ)^(b+2)-1] := by
    apply Int.ModEq.sum
    intro i _
    simpa using (Int.ModEq.refl |a i|).mul (hd.pow i)
  have h₀ : 0 ≤ ∑ i ∈ range n, |a i| := by positivity
  have ht : ∑ i ∈ range n, |a i| < (2:ℤ)^(b+2)-1 := by
    apply lt_of_le_of_lt (sum_le_card_nsmul _ _ _ (fun i hi => ha i (mem_range.mp hi)))
    rw [card_range,nsmul_eq_mul,lt_sub_iff_add_lt]
    exact_mod_cast hn
  unfold Int.ModEq at hc
  rw [magnitude,bit_eq,Nat.cast_pow,Nat.cast_ofNat,
    unsigned (fun i hi => (ha i hi).trans_lt (by exact_mod_cast hA)),hc,
    Int.emod_eq_of_lt h₀ ht,Int.toNat_of_nonneg h₀]


end Submission.Obl.Clifford__trialGrowth.Pack
namespace Submission.Obl.Clifford__trialGrowth.Tensor
open Pack

variable {p q : Poly} {m n A B w b k : ℕ}

theorem Data.mass_eq (hp : Data p m n A) (hm : m < w)
    (hA : A < 2^b) (hn : ((n+1)*w)*A+1 < 2^(b+2)) :
    (magnitude b ((n+1)*w) (enc (b+2) w p):ℤ) =
      ∑ i ∈ box (w-1) n, |p.coeff i| := by
  have hw : 0 < w := by omega
  have hp' := hp.widen (show m ≤ w-1 by omega) le_rfl le_rfl
  rw [enc_value hw hp'.support,magnitude_eq hA hn (fun j _ => hp.bound (split w j))]
  symm
  refine sum_nbij' (loc w) (split w) (fun _ h => mem_range.mpr (loc_lt hw h))
    (fun j h => (split_range hw j).mpr h) ?_ (fun j _ => loc_split j) ?_
  · intro i hi
    have h := (mem_box _ _ _).mp hi
    exact split_loc (by omega)
  intro i hi
  have h := (mem_box _ _ _).mp hi
  rw [split_loc (by omega : i.1 < w)]

theorem Data.norm_mass (hp : Data p m n A) (hm : m < w)
    (hA : A < 2^b) (hn : ((n+1)*w)*A+1 < 2^(b+2))
    {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖eval x y p‖ ≤ (magnitude b ((n+1)*w) (enc (b+2) w p):ℝ) := by
  have hp' := hp.widen (show m ≤ w-1 by omega) le_rfl le_rfl
  rw [eval_box hp'.support, ← Int.cast_natCast, hp.mass_eq hm hA hn]
  push_cast
  refine (norm_sum_le _ _).trans ?_
  exact le_of_eq (sum_congr rfl fun i _ => by
    simp [norm_pow,hx,hy,Complex.norm_intCast])

theorem Data.cap (hp : Data p m n A) (hm : m < w)
    (hA : A < 2^b) (hn : ((n+1)*w)*A+1 < 2^(b+2))
    (hc : magnitude b ((n+1)*w) (enc (b+2) w p) ≤ B) :
    Data p m n B := by
  have hp' := hp.widen (show m ≤ w-1 by omega) le_rfl le_rfl
  refine ⟨hp.support,fun i => ?_⟩
  by_cases hi : p.coeff i = 0
  · simp [hi]
  have hx := hp'.support (Finsupp.mem_support_iff.mpr hi)
  exact (single_le_sum (f := fun j => |p.coeff j|) (fun j _ => abs_nonneg _) hx).trans
    ((hp.mass_eq hm hA hn).symm.le.trans (by exact_mod_cast hc))

end Submission.Obl.Clifford__trialGrowth.Tensor

