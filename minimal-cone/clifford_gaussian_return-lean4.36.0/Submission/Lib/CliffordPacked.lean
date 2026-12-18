import Mathlib

/-! # Fixed precision polynomial bounds using Kronecker substitution

The coefficient of each monomial is encoded by one 192-bit digit, biased
by 2^160. Polynomial multiplication, truncation, rounding and summing
absolute values all use natural number operations on the whole array.
The parameters describing the number of coefficients do not enter the
individual arithmetic proofs.
-/

open Finset
set_option autoImplicit false
namespace Submission.Lib.CliffordPacked

def B : ℕ := 2^192
def C : ℕ := 2^160
def K : ℕ := 2^50
def W : ℕ := 2^72

def pack (n : ℕ) (p : ℕ → ℕ) := ∑ i ∈ range n, p i * B^i

def unit (n : ℕ) := (B^n-1)/(B-1)
def bias (n : ℕ) := unit n * C

def plus (n a : ℕ) := ((a &&& bias n)/C*(C-1)) &&& a
def minus (n a : ℕ) := plus n (2*bias n-a)
def mag (n a : ℕ) := (plus n a + minus n a) % (B-1)

def weight (n : ℕ) (p : ℕ → ℤ) := ∑ i ∈ range n, (p i).natAbs
def code (n : ℕ) (p : ℕ → ℤ) := ∑ i ∈ range n, p i * (B:ℤ)^i

structure Fits (n a : ℕ) (p : ℕ → ℤ) : Prop where
  eq : (a:ℤ) = (bias n : ℤ) + code n p
  small : weight n p < C

variable {n a b : ℕ} {p q : ℕ → ℤ}

private theorem cons (n : ℕ) (p : ℕ → ℕ) :
    pack (n+1) p = p 0 + B * pack n (fun i => p (i+1)) := by
  delta pack
  rw [sum_range_succ',mul_sum,add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem pack_and {p q : ℕ → ℕ} (hp : ∀ i < n, p i < B) (hq : ∀ i < n, q i < B) :
    pack n p &&& pack n q = pack n (fun i => p i &&& q i) := by
  induction n generalizing p q with
  | zero => simp [pack]
  | succ n ih =>
    have lo : ∀ u v : ℕ, (u &&& v) % B = u % B &&& v % B :=
      fun _ _ => Nat.and_mod_two_pow
    have hi : ∀ u v : ℕ, (u &&& v) / B = u / B &&& v / B := by
      intro u v
      delta B
      simp only [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib]
    have hb : 0 < B := by decide
    have h₁ := hp 0 n.succ_pos
    have h₂ := hq 0 n.succ_pos
    rw [cons,cons,cons,← Nat.mod_add_div (_ &&& _) B,lo,hi,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂,
      Nat.add_mul_div_left _ _ hb,Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt h₁,Nat.div_eq_of_lt h₂,zero_add,zero_add]
    rw [ih (p := fun i => p (i+1)) (q := fun i => q (i+1))
      (fun i hi => hp _ (Nat.succ_lt_succ hi)) (fun i hi => hq _ (Nat.succ_lt_succ hi))]

theorem pack_mul (n : ℕ) (p : ℕ → ℕ) (k : ℕ) :
    pack n p * k = pack n (fun i => p i * k) := by
  delta pack
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem unit_eq (n : ℕ) : unit n = pack n (fun _ => 1) := by
  have hb : 1 < B := by decide
  delta unit pack
  simp only [one_mul]
  rw [← geom_sum_mul_of_one_le hb.le, Nat.mul_div_cancel _ (by omega)]

theorem bias_eq (n : ℕ) : bias n = pack n (fun _ => C) := by
  delta bias
  rw [unit_eq,pack_mul]
  simp

theorem Fits.coeff (hp : Fits n a p) {i : ℕ} (hi : i < n) : (p i).natAbs < C :=
  lt_of_le_of_lt (single_le_sum (f := fun j => (p j).natAbs) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr hi)) hp.small

theorem code_low (hs : weight n p < C) :
    (pack n (fun i => ((C:ℤ)+p i).toNat) : ℤ) = bias n + code n p := by
  rw [bias_eq]
  delta pack code
  push_cast
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have ht : (p i).natAbs < C := lt_of_le_of_lt
    (single_le_sum (f := fun j => (p j).natAbs) (fun _ _ => Nat.zero_le _) hi) hs
  rw [Int.toNat_of_nonneg (by omega),add_mul]

theorem Fits.packed (hp : Fits n a p) :
    a = pack n (fun i => ((C:ℤ)+p i).toNat) := by
  apply Int.ofNat_inj.mp
  rw [hp.eq,code_low hp.small]


theorem Fits.sub {x y : ℕ} (he : (x:ℤ) - y = (bias n : ℤ) + code n p)
    (hs : weight n p < C) : Fits n (x-y) p := by
  have he' := code_low hs
  refine ⟨?_,hs⟩
  omega

theorem Fits.neg (hp : Fits n a p) : Fits n (2*bias n-a) (fun i => -p i) := by
  apply Fits.sub
  · have he : code n (fun i => -p i) = -code n p := by simp [code,sum_neg_distrib]
    rw [he,hp.eq]
    push_cast
    ring
  · simpa [weight] using hp.small

private def flag (r : ℤ) : ℕ := if 0 ≤ r then 1 else 0

private theorem digit {r : ℤ} (hr : r.natAbs < C) :
    ((C:ℤ)+r).toNat &&& C = flag r * C ∧
    flag r * (C-1) &&& ((C:ℤ)+r).toNat = r.toNat := by
  by_cases ht : 0 ≤ r
  · have he : ((C:ℤ)+r).toNat = C+r.toNat := by omega
    have h0 : r.toNat < C := by omega
    rw [he,flag,ite_eq_left ht,one_mul,one_mul]
    delta C at *
    rw [Nat.and_two_pow,Nat.testBit_two_pow_add_eq,Nat.testBit_eq_false_of_lt h0,
      Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mod_left,Nat.mod_eq_of_lt h0]
    simp
  · have he : ((C:ℤ)+r).toNat < C := by omega
    rw [flag,ite_eq_right ht,zero_mul,zero_mul,Nat.zero_and]
    delta C at *
    rw [Nat.and_two_pow,Nat.testBit_eq_false_of_lt he]
    simp [Int.toNat_of_nonpos (le_of_not_ge ht)]

theorem Fits.pos (hp : Fits n a p) : plus n a = pack n (fun i => (p i).toNat) := by
  have hd (i) (hi : i < n) : ((C:ℤ)+p i).toNat < B := by
    have hc : 2*C ≤ B := by decide
    have ht := hp.coeff hi
    omega
  have h₁ : a &&& bias n = pack n (fun i => flag (p i)) * C := by
    rw [hp.packed,bias_eq,pack_and hd (fun i _ => by decide),pack_mul]
    exact sum_congr rfl fun i hi => by dsimp only; rw [(digit (hp.coeff (mem_range.mp hi))).1]
  have h₂ (i : ℕ) (_ : i < n) : flag (p i)*(C-1) < B := by
    unfold flag
    split <;> decide
  delta plus
  rw [h₁,Nat.mul_div_cancel _ (by decide),pack_mul,hp.packed,pack_and h₂ hd]
  exact sum_congr rfl fun i hi => by dsimp only; rw [(digit (hp.coeff (mem_range.mp hi))).2]

theorem Fits.nonpos (hp : Fits n a p) : minus n a = pack n (fun i => (-p i).toNat) :=
  hp.neg.pos

theorem Fits.mag_eq (hp : Fits n a p) : mag n a = weight n p := by
  have hb : B ≡ 1 [MOD B-1] := by decide
  have hm : plus n a + minus n a ≡ weight n p [MOD B-1] := by
    rw [hp.pos,hp.nonpos]
    delta pack weight
    rw [← sum_add_distrib]
    refine Nat.ModEq.sum fun i hi => ?_
    rw [← add_mul,show (p i).toNat + (-p i).toNat = (p i).natAbs by omega]
    simpa using (hb.pow i).mul_left (p i).natAbs
  exact (show (plus n a + minus n a) % (B-1) = weight n p % (B-1) from hm).trans
    (Nat.mod_eq_of_lt (hp.small.trans (by decide)))


/-! Retain selected coefficients, rounded towards zero. -/

def mask (s : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i r => if s i then r + (C-K)*B^i else r) n

def pick (s : ℕ → Bool) (n a : ℕ) := (a &&& mask s n)/K
def trim (s : ℕ → Bool) (n a : ℕ) :=
  bias n + pick s n (plus n a) - pick s n (minus n a)

def cut (s : ℕ → Bool) (p : ℕ → ℤ) (i : ℕ) : ℤ :=
  if s i then ((p i).toNat/K : ℕ) - ((-p i).toNat/K : ℕ) else 0

theorem mask_eq (s : ℕ → Bool) (n : ℕ) :
    mask s n = pack n (fun i => if s i then C-K else 0) := by
  induction n with
  | zero => simp [mask,pack]
  | succ n ih =>
    change (if s n then mask s n + (C-K)*B^n else mask s n) = _
    rw [ih]
    delta pack
    rw [sum_range_succ]
    cases h : s n <;> simp [h]

private theorem digit_keep (r : ℕ) (hr : r < C) : r &&& (C-K) = r/K*K := by
  have he : C-K = (2^110-1) <<< 50 := by decide
  rw [he]
  delta K
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq_mul_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases hi : 50 ≤ i
  · simp only [hi,decide_true,Bool.true_and,Nat.add_sub_of_le hi]
    by_cases ht : i-50 < 110
    · simp [ht]
    · have h : r < 2^i := hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 160 ≤ i))
      simp [Nat.testBit_eq_false_of_lt h]
  · simp [hi]

theorem pick_eq {p : ℕ → ℕ} (s : ℕ → Bool) (hp : ∀ i < n, p i < C) :
    pick s n (pack n p) = pack n (fun i => if s i then p i/K else 0) := by
  have hq (i : ℕ) (_ : i < n) : (if s i then C-K else 0) < B := by split <;> decide
  delta pick
  rw [mask_eq,pack_and (fun i hi => (hp i hi).trans (by decide)) hq]
  have hx : pack n (fun i => p i &&& (if s i then C-K else 0)) =
      pack n (fun i => if s i then p i/K else 0) * K := by
    rw [pack_mul]
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    split
    · rw [digit_keep _ (hp i (mem_range.mp hi))]
    · simp
  rw [hx,Nat.mul_div_cancel _ (by decide)]

theorem cut_abs (s : ℕ → Bool) (p : ℕ → ℤ) (i : ℕ) :
    (p i - K*cut s p i).natAbs + K*(cut s p i).natAbs = (p i).natAbs := by
  have hp := Nat.div_mul_le_self (p i).toNat K
  have hn := Nat.div_mul_le_self (-p i).toNat K
  rw [mul_comm] at hp hn
  delta cut K at *
  split <;> norm_num at *
  omega

theorem cut_weight (s : ℕ → Bool) (n : ℕ) (p : ℕ → ℤ) :
    weight n (fun i => p i - K*cut s p i) + K*weight n (cut s p) = weight n p := by
  delta weight
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => cut_abs s p i

theorem Fits.trim_eq (hp : Fits n a p) (s : ℕ → Bool) :
    Fits n (trim s n a) (cut s p) := by
  apply Fits.sub
  · have hu (i) (hi : i < n) : (p i).toNat < C := by have := hp.coeff hi; omega
    have hv (i) (hi : i < n) : (-p i).toNat < C := by have := hp.coeff hi; omega
    rw [hp.pos,hp.nonpos,pick_eq s hu,pick_eq s hv,Nat.cast_add,add_sub_assoc]
    congr 1
    delta pack code
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [cut]
    split <;> simp [*,sub_mul]
  · have hw := cut_weight s n p
    have hs := hp.small
    have ht := Nat.le_mul_of_pos_left (weight n (cut s p)) (by decide : 0 < K)
    omega


structure Grid where
  m : ℕ
  n : ℕ

def Grid.width (g : Grid) := 2*g.m+1
def Grid.size (g : Grid) := g.width*(2*g.n+1)
def Grid.keep (g : Grid) (i : ℕ) :=
  decide (i%g.width ≤ g.m ∧ i/g.width ≤ g.n)

def mon (g : Grid) (x y : ℝ) (i : ℕ) := x^(i%g.width) * y^(i/g.width)
def value (g : Grid) (x y : ℝ) (p : ℕ → ℤ) := ∑ i ∈ range g.size, (p i:ℝ)*mon g x y i

def Grid.Support (g : Grid) (p : ℕ → ℤ) := ∀ i < g.size, p i ≠ 0 → g.keep i = true

variable {g : Grid} {x y : ℝ}

theorem Grid.step {i j : ℕ} (hi : g.keep i) (hj : g.keep j) :
    i+j < g.size ∧ (i+j)%g.width = i%g.width+j%g.width ∧
      (i+j)/g.width = i/g.width+j/g.width := by
  simp only [Grid.keep,decide_eq_true_eq] at hi hj
  have ht : i%g.width+j%g.width < g.width := by unfold Grid.width at *; omega
  have hd : 0 < g.width := Nat.succ_pos _
  have hr : (i+j)/g.width = i/g.width+j/g.width := by
    conv_lhs =>
      rw [show i+j = (i%g.width+j%g.width) + g.width*(i/g.width+j/g.width) by
        rw [mul_add]; linarith [Nat.mod_add_div i g.width,Nat.mod_add_div j g.width]]
    rw [Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt ht,zero_add]
  refine ⟨?_,by rw [Nat.add_mod,Nat.mod_eq_of_lt ht],hr⟩
  rw [Grid.size,mul_comm,← Nat.div_lt_iff_lt_mul hd,hr]
  omega

def conv (n : ℕ) (p q : ℕ → ℤ) (k : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i+j=k then p i*q j else 0

theorem conv_sum {R : Type*} [CommRing R] (hp : g.Support p) (hq : g.Support q)
    (F : ℕ → R) (hf : ∀ i j, g.keep i → g.keep j → F (i+j) = F i*F j) :
    (∑ k ∈ range g.size, (conv g.size p q k:R) * F k) =
      (∑ i ∈ range g.size, (p i:R)*F i)*(∑ j ∈ range g.size, (q j:R)*F j) := by
  simp only [conv,Int.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  by_cases hi' : p i = 0
  · simp [hi']
  by_cases hj' : q j = 0
  · simp [hj']
  have h1 := hp i (mem_range.mp hi) hi'
  have h2 := hq j (mem_range.mp hj) hj'
  simp only [Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,sum_ite_eq,mem_range,
    ite_eq_left (Grid.step h1 h2).1,hf i j h1 h2,Int.cast_mul]
  ring

theorem conv_weight (n : ℕ) (p q : ℕ → ℤ) :
    weight n (conv n p q) ≤ weight n p * weight n q := by
  have h : ∀ k, (conv n p q k).natAbs ≤
      ∑ i ∈ range n, ∑ j ∈ range n, if i+j=k then (p i).natAbs*(q j).natAbs else 0 := by
    intro k
    refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun i _ =>
      (Int.natAbs_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
    split <;> simp [Int.natAbs_mul]
  delta weight
  apply le_trans (sum_le_sum (s := range n) (fun k _ => h k))
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [sum_ite_eq]
  split <;> simp

theorem conv_code (hp : g.Support p) (hq : g.Support q) :
    code g.size (conv g.size p q) = code g.size p * code g.size q := by
  simpa only [code,Int.cast_id] using conv_sum hp hq (fun i => (B:ℤ)^i)
    (fun i j _ _ => pow_add (B:ℤ) i j)

theorem conv_value (hp : g.Support p) (hq : g.Support q) (x y : ℝ) :
    value g x y (conv g.size p q) = value g x y p * value g x y q := by
  apply conv_sum hp hq (mon g x y)
  intro i j hi hj
  obtain ⟨_,ha,hb⟩ := Grid.step hi hj
  delta mon
  rw [ha,hb,pow_add,pow_add]
  ring


/-! A model covers an individual value at any fixed point of the square.
Its error and coefficients are scaled by K. -/

def raw (n a b : ℕ) : ℕ := a*b + bias n*bias n + bias n - (a+b)*bias n

theorem Fits.raw (hp : Fits g.size a p) (hq : Fits g.size b q)
    (hu : g.Support p) (hv : g.Support q) (hs : weight g.size p ≤ W)
    (ht : weight g.size q ≤ W) :
    Fits g.size (CliffordPacked.raw g.size a b) (conv g.size p q) := by
  apply Fits.sub
  · push_cast
    rw [hp.eq,hq.eq,conv_code hu hv]
    ring
  · exact (conv_weight _ _ _).trans_lt ((Nat.mul_le_mul hs ht).trans_lt (by decide))

structure Point where
  x : ℝ
  y : ℝ
  hx : |x| ≤ 1
  hy : |y| ≤ 1

theorem value_bound (g : Grid) (u : Point) (p : ℕ → ℤ) :
    |value g u.x u.y p| ≤ weight g.size p := by
  delta value weight
  rw [Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, Nat.cast_natAbs,Int.cast_abs]
  apply mul_le_of_le_one_right (abs_nonneg _)
  delta mon
  rw [abs_mul,abs_pow,abs_pow]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (abs_nonneg _) u.hy)).trans (pow_le_one₀ (abs_nonneg _) u.hx)

theorem cut_error (g : Grid) (u : Point) (p : ℕ → ℤ) :
    |value g u.x u.y p - K*value g u.x u.y (cut g.keep p)| ≤
      ((weight g.size p - K*weight g.size (cut g.keep p) : ℕ):ℝ) := by
  rw [← cut_weight g.keep g.size p,Nat.add_sub_cancel]
  refine le_trans (le_of_eq ?_) (value_bound _ u _)
  congr 1
  delta value
  simp only [mul_sum,← sum_sub_distrib,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    sub_mul,mul_assoc]

structure Model (g : Grid) where
  data : ℕ
  err : ℕ

namespace Model

def Has (a : Model g) (u : Point) (x : ℝ) : Prop :=
  ∃ p, Fits g.size a.data p ∧ g.Support p ∧ weight g.size p ≤ W ∧
    |x*K-value g u.x u.y p| ≤ a.err

def fit (g : Grid) (a err : ℕ) : Model g :=
  if mag g.size a ≤ W then ⟨a,err⟩ else ⟨bias g.size, err+mag g.size a⟩

def add (a b : Model g) : Model g :=
  fit g (a.data + b.data - bias g.size) (a.err+b.err)

def neg (a : Model g) : Model g := ⟨2*bias g.size-a.data,a.err⟩

def sub (a b : Model g) := a.add b.neg

def mul (a b : Model g) : Model g :=
  let n := g.size
  let r := raw n a.data b.data
  let t := trim g.keep n r
  let drop := mag n r - K*mag n t
  let e := a.err*(mag n b.data + b.err) + b.err*mag n a.data
  fit g t ((e+drop)/K+1)

variable {u : Point}

theorem fit_has {err : ℕ} (hp : Fits g.size a p) (hs : g.Support p)
    (he : |x*K-value g u.x u.y p| ≤ (err:ℝ)) :
    (fit g a err).Has u x := by
  delta fit
  rw [hp.mag_eq]
  split
  · exact ⟨_,hp,hs,by assumption,he⟩
  · refine ⟨fun _ => 0,⟨by simp [code],by simp [weight]; decide⟩,
      fun i _ h => (h rfl).elim,by simp [weight],?_⟩
    have h := value_bound g u p
    have h' := abs_add_le (x*K-value g u.x u.y p) (value g u.x u.y p)
    rw [sub_add_cancel] at h'
    simpa only [value,Int.cast_zero,zero_mul,sum_const_zero,sub_zero,Nat.cast_add]
      using h'.trans (add_le_add he h)

variable {s t : Model g}

theorem Has.neg (hs : s.Has u x) : s.neg.Has u (-x) := by
  obtain ⟨p,hp,hu,hb,he⟩ := hs
  refine ⟨_,hp.neg,fun i hi he => hu i hi (by simpa using he),?_,?_⟩
  · simpa [weight] using hb
  · change |-x*K - value _ _ _ _| ≤ (s.err:ℝ)
    simp only [value,Int.cast_neg,neg_mul,sum_neg_distrib,neg_sub_neg,abs_sub_comm]
    exact he

theorem Has.add (hs : s.Has u x) (ht : t.Has u y) : (s.add t).Has u (x+y) := by
  obtain ⟨p,hp,hu,hb,he⟩ := hs
  obtain ⟨q,hq,hv,hc,hf⟩ := ht
  apply fit_has (p := fun i => p i+q i)
  · apply Fits.sub
    · rw [Nat.cast_add,hp.eq,hq.eq]
      simp only [code,add_mul,sum_add_distrib]
      ring
    · refine lt_of_le_of_lt ?_ (show W+W < C by decide)
      refine le_trans ?_ (add_le_add hb hc)
      delta weight
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => Int.natAbs_add_le _ _
  · intro i hi hn
    by_cases h : p i = 0
    · exact hv i hi (by simpa [h] using hn)
    exact hu i hi h
  · rw [Nat.cast_add]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add he hf))
    congr 1
    simp only [value,Int.cast_add,add_mul,sum_add_distrib]
    ring

theorem Has.sub (hs : s.Has u x) (ht : t.Has u y) : (s.sub t).Has u (x-y) := hs.add ht.neg


theorem round_up (r : ℕ) : (r:ℝ) ≤ ((r/K+1:ℕ):ℝ)*K := by
  exact_mod_cast le_of_lt (Nat.lt_mul_div_succ r (by decide : 0 < K) |>.trans_eq (mul_comm _ _))

theorem K_pos : (0:ℝ) < K := by exact_mod_cast (by decide : 0 < K)

theorem Has.mul (hs : s.Has u x) (ht : t.Has u y) : (s.mul t).Has u (x*y) := by
  obtain ⟨p,hp,hu,hb,he⟩ := hs
  obtain ⟨q,hq,hv,hc,hf⟩ := ht
  have hr := hp.raw hq hu hv hb hc
  have hd := hr.trim_eq g.keep
  apply fit_has hd
  · intro i _ hi
    by_contra h
    exact hi (by simp [cut,h])
  · rw [hr.mag_eq,hd.mag_eq,hp.mag_eq,hq.mag_eq]
    apply le_of_mul_le_mul_right _ K_pos
    apply le_trans _ (round_up _)
    rw [← abs_of_pos K_pos,← abs_mul]
    rw [abs_of_pos K_pos]
    have hy : |y*K| ≤ (weight g.size q:ℝ) + t.err := by
      rw [← add_sub_cancel (value g u.x u.y q) (y*K)]
      exact (abs_add_le _ _).trans (add_le_add (value_bound g u q) hf)
    have ht' := mul_le_mul he hy (abs_nonneg _) (Nat.cast_nonneg _)
    have hs' := mul_le_mul hf (value_bound g u p) (abs_nonneg _) (Nat.cast_nonneg _)
    rw [← abs_mul] at ht' hs'
    have hz := cut_error g u (conv g.size p q)
    rw [conv_value hu hv] at hz
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ht' hs')) hz))
    congr 1
    ring

theorem Has.sq (hs : s.Has u x) : (s.mul s).Has u (x^2) := by
  rw [pow_two]
  exact hs.mul hs

def spread (s : Model g) (e : ℕ) : Model g := ⟨s.data,s.err+e⟩

theorem Has.spread (hs : s.Has u x) {e : ℕ} (he : |y-x| * K ≤ e) : (s.spread e).Has u y := by
  obtain ⟨p,hp,hu,hb,hh⟩ := hs
  refine ⟨p,hp,hu,hb,?_⟩
  rw [← abs_of_pos K_pos,← abs_mul] at he
  change |y*K-_| ≤ ((s.err+e:ℕ):ℝ)
  rw [Nat.cast_add]
  refine (le_of_eq ?_).trans ((abs_add_le _ _).trans (add_le_add hh he))
  congr 1
  ring

def term (g : Grid) (i a b err : ℕ) : Model g :=
  if a ≤ W ∧ b ≤ W then ⟨bias g.size + a*B^i - b*B^i,err⟩
  else ⟨bias g.size,err+a+b⟩

theorem term_has {i a b err : ℕ} (hi : i < g.size) (hh : g.keep i)
    (he : |x*K-((a:ℝ)-b)*mon g u.x u.y i| ≤ err) :
    (term g i a b err).Has u x := by
  let p : ℕ → ℤ := fun j => if j=i then (a:ℤ)-b else 0
  have hi' : i ∈ range g.size := mem_range.mpr hi
  have hv : value g u.x u.y p = ((a:ℝ)-b)*mon g u.x u.y i := by
    simp [value,p,ite_mul,hi']
  have hw : weight g.size p = ((a:ℤ)-b).natAbs := by
    simp [weight,p,apply_ite Int.natAbs,hi']
  delta term
  split
  next ht =>
    have hm : weight g.size p ≤ W := by rw [hw]; omega
    refine ⟨p,Fits.sub ?_ (hm.trans_lt (by decide)),?_,hm,by rwa [hv]⟩
    · simp [code,p,hi',ite_mul]
      ring
    · intro j _ h
      by_cases e : j=i
      · exact e ▸ hh
      · exact (h (by simp [p,e])).elim
  next =>
    refine ⟨fun _ => 0,⟨by simp [code],by simp [weight]; decide⟩,
      fun j _ h => (h rfl).elim,by simp [weight],?_⟩
    have h : |value g u.x u.y p| ≤ (a:ℝ)+b := by
      refine (value_bound _ _ _).trans ?_
      rw [hw]
      exact_mod_cast (show ((a:ℤ)-b).natAbs ≤ a+b by omega)
    rw [← hv] at he
    simp only [value,Int.cast_zero,zero_mul,sum_const_zero,sub_zero,Nat.cast_add,add_assoc]
    exact (abs_le.mpr ⟨by linarith [(abs_le.mp he).1,(abs_le.mp h).1],
      by linarith [(abs_le.mp he).2,(abs_le.mp h).2]⟩)


def atom (g : Grid) (p n e : ℕ) := term g 0 p n e
def one (g : Grid) := atom g K 0 0
def X (g : Grid) := term g 1 K 0 0
def Y (g : Grid) := term g g.width K 0 0

theorem width_pos (g : Grid) : 0 < g.width := Nat.succ_pos _
theorem size_pos (g : Grid) : 0 < g.size := mul_pos (width_pos g) (Nat.succ_pos _)

theorem atom_has {p n r : ℕ} (g : Grid) (u : Point)
    (he : |x*K-((p:ℝ)-n)| ≤ r) : (atom g p n r).Has u x :=
  term_has (size_pos g) (by simp [Grid.keep]) (by simpa [mon] using he)

theorem one_has (g : Grid) (u : Point) : (one g).Has u 1 :=
  atom_has g u (by simp)

theorem X_has (u : Point) (h : 0 < g.m) : (X g).Has u u.x := by
  have h1 : 1 < g.width := by delta Grid.width; omega
  have h2 : 1 < g.size := h1.trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  apply term_has h2
  · simp [Grid.keep,Nat.mod_eq_of_lt h1,Nat.div_eq_of_lt h1]
    exact h
  · simp [mon,Nat.mod_eq_of_lt h1,Nat.div_eq_of_lt h1,mul_comm]

theorem Y_has (u : Point) (h : 0 < g.n) : (Y g).Has u u.y := by
  have h1 := width_pos g
  have h2 : g.width < g.size := by
    delta Grid.size
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < 2*g.n+1 by omega) h1
  apply term_has h2
  · simp [Grid.keep,Nat.div_self h1]
    exact h
  · simp [mon,Nat.div_self h1,mul_comm]

/-- Total scaled absolute bound, including the error budget. -/
def top (s : Model g) : ℕ := mag g.size s.data + s.err
def head (s : Model g) : ℕ := s.data % B
def tail (s : Model g) : ℕ := top s - ((head s-C)+(C-head s))
def lower (s : Model g) : ℕ := head s - (C+tail s)
def positive (s : Model g) : Bool := decide (0 < lower s)

theorem Has.abs (hs : s.Has u x) : |x| * K ≤ s.top := by
  obtain ⟨p,hp,_,_,he⟩ := hs
  rw [top,hp.mag_eq,Nat.cast_add,← abs_of_pos K_pos,← abs_mul]
  rw [← add_sub_cancel (value g u.x u.y p) (x*K)]
  exact (abs_add_le _ _).trans (add_le_add (value_bound _ _ _) he)

theorem head_eq (hs : Fits g.size a p) : (a%B:ℕ) = ((C:ℤ)+p 0).toNat := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (size_pos g).ne'
  have hc : 2*C ≤ B := by decide
  have h0 := hs.coeff (size_pos g)
  rw [hs.packed,hn,cons,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem Has.interval (hs : s.Has u x) : |x*K - ((s.head:ℝ)-C)| ≤ s.tail := by
  obtain ⟨p,hp,_,_,he⟩ := hs
  have ht := head_eq hp
  have hc := hp.coeff (size_pos g)
  have h₁ : (s.head:ℝ)-C = p 0 := by
    have : (s.head:ℤ)-(C:ℤ) = p 0 := by delta head; omega
    exact_mod_cast this
  have h₂ : ((s.head-C)+(C-s.head)) = (p 0).natAbs := by delta head; omega
  rw [tail,top,h₂,h₁,hp.mag_eq]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (size_pos g).ne'
  let t := fun i => p (i+1)
  have hm : value g u.x u.y p = ∑ i ∈ range n,
      (t i:ℝ)*mon g u.x u.y (i+1) + (p 0:ℝ) := by
    delta value
    rw [hn,sum_range_succ']
    simp [mon,t]
  rw [hm] at he
  have h3 : |∑ i ∈ range n, (t i:ℝ)*mon g u.x u.y (i+1)| ≤ (weight n t:ℝ) := by
    delta weight
    rw [Nat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,Nat.cast_natAbs,Int.cast_abs]
    apply mul_le_of_le_one_right (abs_nonneg _)
    delta mon
    rw [abs_mul,abs_pow,abs_pow]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) u.hy)).trans (pow_le_one₀ (abs_nonneg _) u.hx)
  have hw : weight g.size p = weight n t + (p 0).natAbs := by
    delta weight
    rw [hn,sum_range_succ']
  rw [hw,add_right_comm,Nat.add_sub_cancel,Nat.cast_add]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h3 he))
  congr 1
  ring

theorem Has.lower (hs : s.Has u x) (h : 0 ≤ x) : (s.lower:ℝ) ≤ x*K := by
  have hi := (abs_le.mp hs.interval).1
  delta Model.lower
  rcases le_total (C+s.tail) s.head with h₁|h₁
  · rw [Nat.cast_sub h₁,Nat.cast_add]
    linarith
  rw [Nat.sub_eq_zero_of_le h₁,Nat.cast_zero]
  exact mul_nonneg h K_pos.le

theorem Has.pos (hs : s.Has u x) (h : s.positive) : 0 < x := by
  have hi := (abs_le.mp hs.interval).1
  have hp : C+s.tail < s.head := Nat.sub_pos_iff_lt.mp (of_decide_eq_true h)
  have hp' : (C:ℝ)+s.tail < s.head := by exact_mod_cast hp
  exact pos_of_mul_pos_left (by linarith : 0 < x*K) K_pos.le


/-! ### Rationals and nonlinear expressions

Each Newton iterate is only a guess. We can discard errors while producing it,
since the last step bounds the residual using the original input model.
-/

def frac (g : Grid) (p n d : ℕ) := atom g (p*K/d) (n*K/d) 1

private theorem div_bounds (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (↑(a/d:ℕ) : ℝ) * d ≤ a ∧ (a:ℝ) ≤ ((↑(a/d:ℕ) : ℝ)+1)*d := by
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a d,
    by exact_mod_cast (Nat.lt_mul_div_succ a hd).le.trans_eq (mul_comm _ _)⟩

theorem frac_has (g : Grid) (u : Point) (p n : ℕ) {d : ℕ} (hd : 0 < d) :
    (frac g p n d).Has u (((p:ℝ)-n)/d) := by
  apply atom_has
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hp := div_bounds (p*K) hd
  have hn := div_bounds (n*K) hd
  rw [Nat.cast_mul] at hp hn
  apply le_of_mul_le_mul_right _ hd'
  rw [← abs_of_pos hd',← abs_mul]
  rw [abs_of_pos hd', sub_mul, mul_right_comm, div_mul_cancel₀ _ hd'.ne', Nat.cast_one]
  exact abs_le.mpr ⟨by linarith [hp.1,hn.2], by linarith [hp.2,hn.1]⟩

def core (s : Model g) : Model g := ⟨s.data,0⟩

theorem Has.core (hs : s.Has u x) : ∃ v, s.core.Has u v := by
  obtain ⟨p,hp,hu,hw,_⟩ := hs
  refine ⟨value g u.x u.y p/K,p,hp,hu,hw,?_⟩
  rw [div_mul_cancel₀ _ K_pos.ne',sub_self,abs_zero]
  exact Nat.cast_nonneg _

private theorem seed_has (g : Grid) (u : Point) (z : ℕ) :
    ∃ v, (atom g z 0 0).Has u v := by
  refine ⟨(z:ℝ)/K,atom_has g u ?_⟩
  rw [div_mul_cancel₀ _ K_pos.ne',Nat.cast_zero,sub_zero,sub_self,abs_zero]

def invGuess (s : Model g) (j : ℕ) : Model g :=
  Nat.rec (motive := fun _ => Model g)
    (atom g (K*K/(s.head-C)) 0 0)
    (fun _ v => (v.add (v.mul ((one g).sub (s.core.mul v)))).core) j

theorem Has.invGuess (hs : s.Has u x) (j : ℕ) : ∃ v, (s.invGuess j).Has u v := by
  induction j with
  | zero => exact seed_has g u _
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨z,hz⟩ := hs.core
    exact (hv.add (hv.mul ((one_has g u).sub (hz.mul hv)))).core

/-- Reciprocal on the positive half line. The caller may supply a scaled
lower bound in addition to the one computed from the model. -/
def inv (s : Model g) (j c : ℕ) : Model g :=
  let v := s.invGuess j
  v.spread (((one g).sub (s.mul v)).top*K/max c s.lower + 1)

private theorem err_bound {r d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 ≤ a)
    (hb : (d:ℝ) ≤ b*K) (he : a*b*K ≤ r) :
    a*K ≤ ((r*K/d+1:ℕ):ℝ) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<d by exact_mod_cast hd)
  have h := (div_bounds (r*K) hd).2
  rw [Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left hb (mul_nonneg ha K_pos.le)).trans (le_trans ?_ h)
  rw [Nat.cast_mul,← mul_assoc, mul_right_comm a]
  exact mul_le_mul_of_nonneg_right he K_pos.le

theorem Has.inv_aux (hs : s.Has u x) (j : ℕ) {c : ℕ} (hx : 0 < x)
    (hd : 0 < max c s.lower) (hc : (c:ℝ) ≤ x*K) : (s.inv j c).Has u x⁻¹ := by
  obtain ⟨v,hv⟩ := hs.invGuess j
  apply hv.spread
  apply err_bound hd (abs_nonneg _) (b := x)
  · rw [Nat.cast_max]
    exact max_le hc (hs.lower hx.le)
  rw [← abs_of_pos hx,← abs_mul,abs_of_pos hx,sub_mul,inv_mul_cancel₀ hx.ne',mul_comm v]
  exact ((one_has g u).sub (hs.mul hv)).abs

theorem Has.inv (hs : s.Has u x) (j : ℕ) {c : ℕ} (hd : 0 < c) (hc : (c:ℝ) ≤ x*K) :
    (s.inv j c).Has u x⁻¹ := by
  have h : (0:ℝ) < c := by exact_mod_cast hd
  exact hs.inv_aux j (pos_of_mul_pos_left (h.trans_le hc) K_pos.le)
    (hd.trans_le (le_max_left _ _)) hc

theorem Has.inv_pos (hs : s.Has u x) (j : ℕ) (h : s.positive) :
    (s.inv j 0).Has u x⁻¹ := by
  have hx := hs.pos h
  exact hs.inv_aux j hx ((of_decide_eq_true h : 0 < s.lower).trans_le (le_max_right _ _))
    (by rw [Nat.cast_zero]; exact mul_nonneg hx.le K_pos.le)

/-- Multiply every coefficient by a natural number, with no rounding. -/
def times (s : Model g) (m : ℕ) : Model g :=
  if m ≤ W then fit g (s.data*m + bias g.size - bias g.size*m) (s.err*m)
  else ⟨bias g.size,s.top*m⟩

theorem Has.times (hs : s.Has u x) (m : ℕ) : (s.times m).Has u (x*m) := by
  delta times
  split
  next hm =>
    obtain ⟨p,hp,hu,hb,he⟩ := hs
    apply fit_has (p := fun i => p i*m)
    · apply Fits.sub
      · push_cast
        rw [hp.eq]
        simp only [code,mul_right_comm (p _) (m:ℤ),← sum_mul]
        ring
      · have h : weight g.size (fun i => p i*m) = weight g.size p*m := by
          simp only [weight,Int.natAbs_mul,Int.natAbs_natCast, sum_mul]
        rw [h]
        exact (Nat.mul_le_mul hb hm).trans_lt (by decide)
    · intro i hi h
      exact hu i hi (fun a => h (by simp [a]))
    · have h : value g u.x u.y (fun i => p i*m) = value g u.x u.y p*m := by
        simp only [value,Int.cast_mul,Int.cast_natCast,mul_right_comm (p _:ℝ) (m:ℝ),← sum_mul]
      rw [h,mul_right_comm x,← sub_mul,abs_mul, Nat.cast_mul,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
  next =>
    refine ⟨fun _ => 0,⟨by simp [code],by simp [weight]; decide⟩,
      fun i _ h => (h rfl).elim,by simp [weight],?_⟩
    simp only [value,Int.cast_zero,zero_mul,sum_const_zero,sub_zero,Nat.cast_mul]
    rw [mul_right_comm,abs_mul,abs_mul,abs_of_pos K_pos, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    exact mul_le_mul_of_nonneg_right hs.abs (Nat.cast_nonneg _)

theorem Has.times_left (hs : s.Has u x) (m : ℕ) : (s.times m).Has u (m*x) := by
  rw [mul_comm]
  exact hs.times m

def rootGuess (s : Model g) (j : ℕ) : Model g :=
  let v := Nat.rec (motive := fun _ => Model g)
    (atom g (K*K / Nat.sqrt ((s.head-C)*K)) 0 0)
    (fun _ v => (v.add ((v.mul ((one g).sub (s.core.mul (v.mul v)))).mul
      (atom g (K/2) 0 0))).core) j
  (s.core.mul v).core

theorem Has.rootGuess (hs : s.Has u x) (j : ℕ) : ∃ v, (s.rootGuess j).Has u v := by
  obtain ⟨z,hz⟩ := hs.core
  delta rootGuess
  suffices h : ∃ v, (Nat.rec (motive := fun _ => Model g)
      (atom g (K*K / Nat.sqrt ((s.head-C)*K)) 0 0)
      (fun _ v => (v.add ((v.mul ((one g).sub (s.core.mul (v.mul v)))).mul
        (atom g (K/2) 0 0))).core) j).Has u v by
    obtain ⟨v,hv⟩ := h
    exact (hz.mul hv).core
  induction j with
  | zero => exact seed_has g u _
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := seed_has g u (K/2)
    exact (hv.add ((hv.mul ((one_has g u).sub (hz.mul (hv.mul hv)))).mul hw)).core

/-- Square root, by applying an inverse square root iteration and bounding
the residual of the square. -/
def sqrt (s : Model g) (j : ℕ) : Model g :=
  let v := s.rootGuess j
  if v.positive then
    v.spread ((s.sub (v.mul v)).top*K/(v.lower+Nat.sqrt (s.lower*K))+1)
  else atom g 0 0 (s.top+K)

theorem Has.sqrt (hs : s.Has u x) (j : ℕ) (hx : 0 ≤ x) :
    (s.sqrt j).Has u (Real.sqrt x) := by
  obtain ⟨v,hv⟩ := hs.rootGuess j
  dsimp only [Model.sqrt]
  split
  next h =>
    have hp := hv.pos h
    have hr := Real.sqrt_nonneg x
    have hd : 0 < (s.rootGuess j).lower := of_decide_eq_true h
    apply hv.spread
    apply err_bound (Nat.add_pos_left hd _) (abs_nonneg _) (b := v+Real.sqrt x)
    · rw [Nat.cast_add,add_mul]
      refine add_le_add (hv.lower hp.le) ?_
      apply (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg hr K_pos.le)).mp
      rw [mul_pow,Real.sq_sqrt hx]
      have hn : ((Nat.sqrt (s.lower*K):ℕ):ℝ)^2 ≤ (s.lower:ℝ)*K :=
        by exact_mod_cast Nat.sqrt_le' _
      apply hn.trans
      rw [pow_two,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hs.lower hx) K_pos.le
    rw [← abs_of_pos (add_pos_of_pos_of_nonneg hp hr),← abs_mul,
      show (Real.sqrt x-v)*(v+Real.sqrt x) = x-v^2 by nlinarith [Real.sq_sqrt hx]]
    exact (hs.sub hv.sq).abs
  next =>
    apply atom_has
    rw [Nat.cast_zero,sub_zero,sub_zero,abs_mul,abs_of_pos K_pos,
      abs_of_nonneg (Real.sqrt_nonneg _),Nat.cast_add]
    have hb : Real.sqrt x ≤ |x|+1 := by
      rw [abs_of_nonneg hx]
      nlinarith [Real.sq_sqrt hx]
    refine (mul_le_mul_of_nonneg_right hb K_pos.le).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add_left hs.abs _

end Model
end Submission.Lib.CliffordPacked
