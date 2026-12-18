-- Adapted from o046 x0136:371041e, Clifford__stripDescent/Weight.lean
import Submission.Obl.Clifford__trialGrowth.Mass

/-! # Multiplying each packed coefficient by its index

Separating the bits of the index makes the cost of weighting an entire
array logarithmic in the number of rows. Each mask retains a block of
r positions after skipping the preceding r positions.
-/
open Finset
set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Weight
open Pack

def stripe (b r n : ℕ) :=
  (bit (b*r)-1) * rep (b*(r*2)) n * bit (b*r)

def tally (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1,r,v => (v &&& stripe b r (bit k)) + 2*tally b k (r*2) v

def weight (b k r : ℕ) (z : ℤ) :=
  let h := bit (b+1) * rep (b+2) (r*bit k)
  (tally (b+2) k r (z+h).toNat : ℤ) - tally (b+2) k r h

variable {r n k b : ℕ}

theorem pack_append (b n m : ℕ) (f : ℕ → ℕ) :
    pack b (n+m) f = pack b n f + 2^(b*n) * pack b m (fun j => f (n+j)) := by
  rw [pack, sum_range_add, pack, pack, mul_sum]
  simp only [pow_add,pow_mul,mul_left_comm ((2^b)^n)]

theorem pack_blocks (b r n : ℕ) (f : ℕ → ℕ) :
    pack b (r*n) f = pack (b*r) n (fun j => pack b r (fun i => f (r*j+i))) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [Nat.mul_succ,pack_append,ih]
    unfold pack
    rw [sum_range_succ]
    simp only [← pow_mul, Nat.mul_assoc, mul_comm (2^(b*(r*n)))]

theorem all_ones (hb : 0 < b) (n : ℕ) :
    pack b n (fun _ => 2^b-1) = bit (b*n)-1 := by
  rw [pack_const hb,rep, bit_eq, bit_eq, Nat.mul_comm n b]
  have h : 1 < 2^b := one_lt_pow₀ (by decide) hb.ne'
  have he := Nat.sub_dvd_pow_sub_pow (2^b) 1 n
  rw [one_pow,←pow_mul] at he
  rw [bit_eq]
  exact Nat.mul_div_cancel' he

theorem stripe_eq (hb : 0 < b) (hr : 0 < r) (n : ℕ) :
    stripe b r n = pack b (r*2*n) (fun i => (2^b-1)*(i/r % 2)) := by
  rw [pack_blocks]
  have hf (j : ℕ) : pack b (r*2) (fun i => (2^b-1)*((r*2*j+i)/r % 2)) =
      (bit (b*r)-1)*bit (b*r) := by
    rw [Nat.mul_two,pack_append]
    have he (i : ℕ) : ((r+r)*j+i)/r % 2 = i/r % 2 := by
      rw [← Nat.mul_two, Nat.mul_assoc, Nat.mul_add_div hr, Nat.mul_add_mod]
    simp only [he,show ∀ i : ℕ, (r+i)/r = 1+i/r by
      intro i; rw [Nat.add_div_left i hr,add_comm]]
    have hl : pack b r (fun i => (2^b-1)*(i/r % 2)) = 0 := by
      refine sum_eq_zero (fun i hi => ?_)
      simp [Nat.div_eq_of_lt (mem_range.mp hi)]
    rw [hl,zero_add, mul_comm, ← bit_eq (b*r)]
    congr 1
    rw [←all_ones hb]
    exact sum_congr rfl (fun i hi => by simp [Nat.div_eq_of_lt (mem_range.mp hi)])
  simp only [hf,pack_const (by positivity : 0 < b*(r*2)),stripe]
  ring


theorem tally_eq (hb : 0 < b) (hr : 0 < r) (k : ℕ)
    {f : ℕ → ℕ} (hf : ∀ i < r*2^k, f i < 2^b) :
    tally b k r (pack b (r*2^k) f) =
      pack b (r*2^k) (fun i => i/r*f i) := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero,mul_one,tally]
    symm
    exact sum_eq_zero (fun i hi => by simp [Nat.div_eq_of_lt (mem_range.mp hi)])
  | succ k ih =>
    rw [pow_succ',← mul_assoc] at *
    have ht : ∀ i < r*2*2^k, (2^b-1)*(i/r % 2) < 2^b := by
      intro i _
      have h : 0 < 2^b := by positivity
      rcases Nat.mod_two_eq_zero_or_one (i/r) with h'|h' <;> rw [h'] <;> omega
    rw [tally,bit_eq,stripe_eq hb hr,and_pack hf ht,ih (by positivity) hf,
      ←pack_scale,← pack_plus]
    refine sum_congr rfl (fun i hi => ?_)
    dsimp only
    have he : f i &&& ((2^b-1)*(i/r % 2)) = i/r % 2 * f i := by
      rcases Nat.mod_two_eq_zero_or_one (i/r) with h|h <;>
        simp [h,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hf i (mem_range.mp hi))]
    rw [he, ← Nat.div_div_eq_div_mul, ← mul_assoc 2, ← add_mul, Nat.mod_add_div]

theorem pack_z (b n : ℕ) (g : ℕ → ℕ) :
    (pack b n g : ℤ) = value b n (fun j => g j) := by
  simp [pack,value]

theorem weight_eq (hr : 0 < r) (k : ℕ) {a : ℕ → ℤ}
    (ha : ∀ i < r*2^k, |a i| < (2:ℤ)^(b+1)) :
    weight b k r (value (b+2) (r*2^k) a) =
      value (b+2) (r*2^k) (fun i => (↑(i/r):ℤ)*a i) := by
  let w (i : ℕ) := a i + (2:ℤ)^(b+1)
  let g (i : ℕ) := (w i).toNat
  have hg (i : ℕ) (hi : i < r*2^k) : (g i : ℤ) = w i ∧ g i < 2^(b+2) := by
    have hs := abs_lt.mp (ha i hi)
    have hp : ((2^(b+2):ℕ):ℤ) = (2:ℤ)^(b+1)*2 := by norm_cast
    unfold g w
    omega
  have hu : value (b+2) (r*2^k) a + ↑(bit (b+1)*rep (b+2) (r*2^k)) =
      (pack (b+2) (r*2^k) g : ℤ) := by
    rw [pack_z,bit_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      ← value_const (by omega : 0 < b+2),← value_add]
    exact sum_congr rfl fun i hi => by dsimp only; rw [(hg _ (mem_range.mp hi)).1]
  have hs : ∀ _ : ℕ, 2^(b+1) < 2^(b+2) :=
    fun _ => Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [weight,bit_eq k,hu,Int.toNat_natCast]
  rw [bit_eq,← pack_const (by omega : 0 < b+2),
    tally_eq (by omega) hr k (fun i hi => (hg i hi).2),
    tally_eq (by omega) hr k (fun i _ => hs i),pack_z,pack_z,value,value,value,←sum_sub_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  push_cast
  rw [(hg i (mem_range.mp hi)).1]
  unfold w
  ring

end Submission.Obl.Clifford__trialRealBound.Weight
