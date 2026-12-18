import Mathlib

/-! # Checking a uniform coefficient bound with packed integers

Each slot uses b bits. An a priori bound by one quarter of the slot
radix lets us translate a signed sum to nonnegative digits. Clearing
the low k bits in each slot then certifies a sharper bound at every
position by a single computation on natural numbers.
-/

open Finset
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Pack

def bit (i : ℕ) : ℕ := 1 <<< i

def digit (b v i : ℕ) := v / (2^b)^i % 2^b

def pack (b n : ℕ) (a : ℕ → ℕ) := ∑ i ∈ range n, a i * (2^b)^i

def rep (b n : ℕ) := (bit (n*b)-1)/(bit b-1)

variable {b n k : ℕ}

theorem bit_eq (i : ℕ) : bit i = 2^i := by simp [bit,Nat.shiftLeft_eq]

theorem pack_succ (b n : ℕ) (a : ℕ → ℕ) :
    pack b (n+1) a = a 0 + 2^b * pack b n (fun i => a (i+1)) := by
  unfold pack
  rw [sum_range_succ',mul_sum]
  simp only [pow_zero, mul_one]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem digit_pack {a : ℕ → ℕ} (ha : ∀ i < n, a i < 2^b)
    {i : ℕ} (hi : i < n) : digit b (pack b n a) i = a i := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    have h0 := ha 0 (Nat.zero_lt_succ _)
    rw [pack_succ]
    cases i with
    | zero =>
      simp only [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ i =>
      unfold digit
      rw [pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (show 0 < 2^b by positivity),
        Nat.div_eq_of_lt h0,zero_add]
      exact ih (fun j hj => ha (j+1) (by omega)) (Nat.lt_of_succ_lt_succ hi)

theorem mod_eq_pack (b n v : ℕ) :
    v % (2^b)^n = pack b n (digit b v) := by
  induction n with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    unfold pack at ih ⊢
    rw [sum_range_succ,Nat.mod_pow_succ,ih]
    simp only [digit,mul_comm ((2^b)^n)]

theorem digit_and (b v w i : ℕ) :
    digit b (v &&& w) i = digit b v i &&& digit b w i := by
  unfold digit
  simp only [← pow_mul,← Nat.shiftRight_eq_div_pow]
  have h : (v &&& w) >>> (b*i) = (v >>> (b*i)) &&& (w >>> (b*i)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_shiftRight,Nat.testBit_and]
  rw [h,Nat.and_mod_two_pow]

theorem rep_eq (hb : 0 < b) (n : ℕ) :
    rep b n = ∑ i ∈ range n, (2^b)^i := by
  have hh : 2 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb
  rw [Nat.geomSum_eq hh,rep,bit_eq,bit_eq,← pow_mul,mul_comm n b]

theorem pack_const (hb : 0 < b) (n a : ℕ) :
    pack b n (fun _ => a) = a * rep b n := by
  rw [rep_eq hb,mul_sum]
  rfl

theorem digit_rep (hb : 0 < b) {a : ℕ} (ha : a < 2^b)
    {i : ℕ} (hi : i < n) : digit b (a * rep b n) i = a := by
  rw [← pack_const hb]
  exact digit_pack (fun _ _ => ha) hi


theorem pack_lt (b n : ℕ) (a : ℕ → ℕ) (ha : ∀ i < n, a i < 2^b) :
    pack b n a < (2^b)^n := by
  induction n generalizing a with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ,pow_succ']
    have h := ih (fun i => a (i+1)) (fun i hi => ha (i+1) (by omega))
    have hh := Nat.mul_le_mul_left (2^b) h
    rw [Nat.mul_succ] at hh
    have ht := ha 0 (Nat.zero_lt_succ _)
    omega

theorem digit_add {v w : ℕ} (hv : v < (2^b)^n) (hw : w < (2^b)^n)
    (h : ∀ i < n, digit b v i + digit b w i < 2^b)
    {i : ℕ} (hi : i < n) : digit b (v+w) i = digit b v i + digit b w i := by
  have he : pack b n (fun i => digit b v i + digit b w i) = v+w := by
    simp only [pack,add_mul,sum_add_distrib]
    change pack b n (digit b v) + pack b n (digit b w) = v+w
    rw [← mod_eq_pack,← mod_eq_pack,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hw]
  rw [← he]
  exact digit_pack (a := fun i => digit b v i + digit b w i) h hi

theorem low_digits (hb : 0 < b) (hk : k ≤ b) {v : ℕ}
    {i : ℕ} (hi : i < n) :
    digit b (v &&& ((bit k-1)*rep b n)) i = digit b v i % 2^k := by
  have h : bit k - 1 < 2^b := by
    rw [bit_eq]
    have h₁ : 0 < 2^k := by positivity
    have h₂ : 2^k ≤ 2^b := Nat.pow_le_pow_right (by decide) hk
    omega
  rw [digit_and,digit_rep hb h hi,bit_eq,Nat.and_two_pow_sub_one_eq_mod]

theorem guard {v d : ℕ} (hb : 0 < b) (hk : k ≤ b)
    (hd : d + 2^k ≤ 2^b) (hv : v < (2^b)^n)
    (he : v = d * rep b n + (v &&& ((bit k-1)*rep b n)))
    {i : ℕ} (hi : i < n) : d ≤ digit b v i ∧ digit b v i < d+2^k := by
  have hd' : d < 2^b := by
    have : 0 < 2^k := by positivity
    omega
  have hu : d * rep b n < (2^b)^n := by
    rw [← pack_const hb]
    exact pack_lt _ _ _ (fun _ _ => hd')
  have hw : (v &&& ((bit k-1)*rep b n)) < (2^b)^n := lt_of_le_of_lt Nat.and_le_left hv
  have h := digit_add hu hw (fun j hj => by
    rw [digit_rep hb hd' hj,low_digits hb hk hj]
    have ht := Nat.mod_lt (digit b v j) (show 0 < 2^k by positivity)
    omega) hi
  rw [← he,digit_rep hb hd' hi,low_digits hb hk hi] at h
  have ht := Nat.mod_lt (digit b v i) (show 0 < 2^k by positivity)
  omega

def value (b n : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range n, a i * ((2:ℤ)^b)^i

theorem value_add (b n : ℕ) (a c : ℕ → ℤ) :
    value b n (fun i => a i+c i) = value b n a + value b n c := by
  simp [value,add_mul,sum_add_distrib]

theorem value_const (hb : 0 < b) (n : ℕ) (c : ℤ) :
    value b n (fun _ => c) = c * rep b n := by
  simp [value,rep_eq hb,mul_sum]

theorem value_pack {a : ℕ → ℤ} (ha : ∀ i < n, 0 ≤ a i) :
    value b n a = (pack b n (fun i => (a i).toNat) : ℤ) := by
  unfold value pack
  push_cast
  exact sum_congr rfl fun i hi => by rw [Int.toNat_of_nonneg (ha i (mem_range.mp hi))]

/-- The executable test. The radix is 2^(b+2) and a priori each slot
must contain a signed integer of absolute value strictly less than 2^b.
The test implies that each absolute value is at most 2^k. -/
def check (b n k : ℕ) (x : ℤ) : Bool :=
  let R := rep (b+2) n
  let v := (x + ((bit (b+1)+bit k : ℕ) : ℤ) * R).toNat
  v == bit (b+1) * R + (v &&& ((bit (k+1) - 1)*R))

theorem checked {a : ℕ → ℤ} (hk : k ≤ b)
    (ha : ∀ i < n, |a i| < (2:ℤ)^b)
    (h : check b n k (value (b+2) n a)) {i : ℕ} (hi : i < n) :
    |a i| ≤ (2:ℤ)^k := by
  let d := bit (b+1)
  let t := bit k
  let f := fun i => a i + ((d+t : ℕ) : ℤ)
  have ht : t ≤ 2^b := by unfold t; rw [bit_eq]; exact Nat.pow_le_pow_right (by decide) hk
  have hd : d = 2^b*2 := by rw [show d = bit (b+1) from rfl,bit_eq,pow_succ]
  have ha' (j : ℕ) (hj : j < n) : 0 ≤ f j ∧ (f j).toNat < 2^(b+2) := by
    have h₁ := abs_lt.mp (ha j hj)
    have h₂ : ((2^b : ℕ) : ℤ) = (2:ℤ)^b := by norm_cast
    simp only [f,pow_add]
    norm_num
    omega
  let v := pack (b+2) n (fun j => (f j).toNat)
  have hh : 0 < b+2 := by omega
  have he : value (b+2) n a + ((d+t : ℕ) : ℤ)*rep (b+2) n = (v:ℤ) := by
    rw [← value_const hh,← value_add]
    exact value_pack (fun j hj => (ha' j hj).1)
  have hg : v = d * rep (b+2) n + (v &&& ((bit (k+1)-1)*rep (b+2) n)) := by
    unfold check at h
    simp only [beq_iff_eq] at h
    change (value (b+2) n a + ((d+t : ℕ) : ℤ)*rep (b+2) n).toNat = _ at h
    dsimp [d,t] at he h
    simpa only [he,Int.toNat_natCast] using h
  have hw : d+2^(k+1) ≤ 2^(b+2) := by
    unfold t at ht
    rw [bit_eq] at ht
    rw [pow_succ,pow_add]
    norm_num
    omega
  have hv : v < (2^(b+2))^n := pack_lt _ _ _ (fun j hj => (ha' j hj).2)
  have hx := guard hh (by omega : k+1 ≤ b+2) hw hv hg hi
  unfold v at hx
  rw [digit_pack (fun j hj => (ha' j hj).2) hi] at hx
  have ht' : (t:ℤ) = (2:ℤ)^k := by simp [t,bit_eq]
  have hk' : 2^(k+1) = t*2 := by simp [t,bit_eq,pow_succ]
  have hf := (ha' i hi).1
  dsimp only [f] at hx hf
  rw [abs_le]
  omega


end Submission.Obl.Clifford__trialGrowth.Pack
