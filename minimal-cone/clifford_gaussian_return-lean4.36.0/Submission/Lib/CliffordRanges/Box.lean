import Mathlib

/-! # Fixed precision interval arithmetic for evaluation by the kernel

A box has center (p-n)/K and radius e/K. All operations on endpoints
can be reduced to arithmetic on natural numbers.
-/
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordRanges

structure Box where
  p : ℕ
  n : ℕ
  e : ℕ
deriving Repr

def K : ℕ := 1000000000000000
theorem K_pos : 0 < K := by decide
theorem K_real : (0:ℝ) < K := by exact_mod_cast K_pos

namespace Box

def mid (a : Box) : ℝ := ((a.p:ℝ) - a.n) / K
def rad (a : Box) : ℝ := (a.e:ℝ) / K
def Has (a : Box) (x : ℝ) : Prop := |x - a.mid| ≤ a.rad

def zero : Box := ⟨0,0,0⟩
def one : Box := ⟨K,0,0⟩
def neg (a : Box) : Box := ⟨a.n,a.p,a.e⟩
def add (a b : Box) : Box := ⟨a.p + b.p, a.n + b.n, a.e + b.e⟩
def sub (a b : Box) : Box := a.add b.neg
def times (a : Box) (m : ℕ) : Box := ⟨a.p*m,a.n*m,a.e*m⟩
def spread (a : Box) (m : ℕ) : Box := ⟨a.p,a.n,a.e+m⟩
def mag (a : Box) := (a.p - a.n) + (a.n - a.p)
def mul (a b : Box) : Box :=
  ⟨(a.p*b.p+a.n*b.n)/K, (a.n*b.p+a.p*b.n)/K,
    (a.mag*b.e+b.mag*a.e+a.e*b.e)/K + 2⟩

variable {a b : Box} {x y : ℝ}

theorem rad_nonneg (a : Box) : 0 ≤ a.rad := by delta rad; positivity

theorem Has.iff : a.Has x ↔ a.mid - a.rad ≤ x ∧ x ≤ a.mid + a.rad := by
  rw [Has,abs_le]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem zero_has : zero.Has 0 := by simp [Has,zero,mid,rad]
theorem one_has : one.Has 1 := by simp [Has,one,mid,rad,K_real.ne']

theorem Has.neg (ha : a.Has x) : a.neg.Has (-x) := by
  have h : a.neg.mid = -a.mid := by dsimp only [mid,Box.neg]; ring
  rw [Has,h,neg_sub_neg,abs_sub_comm]
  exact ha

theorem Has.add (ha : a.Has x) (hb : b.Has y) : (a.add b).Has (x+y) := by
  rw [Has,mid,rad,Box.add]
  push_cast
  rw [show x+y - (a.p + (b.p:ℝ) - (a.n + (b.n:ℝ))) / K = x-a.mid + (y-b.mid) by
      delta mid; ring,add_div]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem Has.sub (ha : a.Has x) (hb : b.Has y) : (a.sub b).Has (x-y) := ha.add hb.neg

theorem Has.times (ha : a.Has x) (m : ℕ) : (a.times m).Has (x*m) := by
  rw [Has,mid,rad,Box.times]
  push_cast
  rw [show x*m - (a.p * (m:ℝ) - a.n * (m:ℝ))/K = (x-a.mid)*m by delta mid; ring,
      abs_mul,abs_of_nonneg (show (0:ℝ) ≤ m by positivity),mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

theorem Has.spread (ha : a.Has x) {m : ℕ} (h : |y-x| ≤ (m:ℝ)/K) :
    (a.spread m).Has y := by
  rw [Has,Box.spread,rad]
  push_cast
  rw [add_div,add_comm ((a.e:ℝ)/K)]
  exact (abs_sub_le _ x _).trans (add_le_add h ha)

theorem mag_eq (a : Box) : (a.mag:ℝ) = |(a.p:ℝ)-a.n| := by
  rw [mag,Nat.cast_add]
  rcases le_total a.p a.n with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_zero,zero_add,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_zero,add_zero,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem round_bounds (m d : ℕ) (hd : 0 < d) :
    (((m/d:ℕ):ℝ))*d ≤ m ∧ (m:ℝ) ≤ (((m/d:ℕ):ℝ)+1)*d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self m d
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ m hd).le

theorem round_err (p n e d : ℕ) (hd : 0 < d) {X : ℝ}
    (h : |X*d - (p - (n:ℝ))| ≤ e) :
    |X - (((p/d:ℕ):ℝ) - ((n/d:ℕ):ℝ))| ≤ ((e/d + 2:ℕ):ℝ) := by
  rw [abs_le] at h ⊢
  push_cast
  obtain ⟨hp,hp'⟩ := round_bounds p d hd
  obtain ⟨hn,hn'⟩ := round_bounds n d hd
  have he := (round_bounds e d hd).2
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  constructor <;> apply le_of_mul_le_mul_right _ hd' <;> linarith

theorem scaled : a.Has x ↔ |x*K - (a.p - (a.n:ℝ))| ≤ a.e := by
  rw [Has,mid,rad,le_div_iff₀ K_real]
  rw [show x*K - (a.p - (a.n:ℝ)) = (x - (a.p-(a.n:ℝ))/K)*K by
        rw [sub_mul,div_mul_cancel₀ _ K_real.ne'],abs_mul,abs_of_pos K_real]

theorem Has.mul (ha : a.Has x) (hb : b.Has y) : (a.mul b).Has (x*y) := by
  rw [scaled] at ha hb ⊢
  dsimp only [Box.mul]
  apply round_err _ _ _ _ K_pos
  push_cast
  rw [mag_eq,mag_eq]
  let A := (a.p:ℝ) - a.n
  let B := (b.p:ℝ) - b.n
  let u := x*K-A
  let v := y*K-B
  have h : x*y*K*K - (a.p*(b.p:ℝ) + a.n*(b.n:ℝ) - (a.n*(b.p:ℝ)+a.p*(b.n:ℝ))) =
      A*v + B*u + u*v := by dsimp [A,B,u,v]; ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

def bracket (l u : ℕ) : Box := ⟨(l+u)/2, 0, (u-l)/2+1⟩

theorem bracket_has {l u : ℕ} (hl : (l:ℝ) ≤ x*K) (hu : x*K ≤ u) :
    (bracket l u).Has x := by
  rw [scaled,abs_le]
  dsimp only [bracket,Nat.cast_zero,sub_zero]
  have h : l ≤ u := by exact_mod_cast hl.trans hu
  have h₁ : (↑((l+u)/2:ℕ):ℝ) ≤ ↑l + (↑((u-l)/2+1:ℕ):ℝ) := by
    exact_mod_cast (show (l+u)/2 ≤ l + ((u-l)/2+1) by omega)
  have h₂ : (u:ℝ) ≤ (↑((l+u)/2:ℕ):ℝ) + ↑((u-l)/2+1:ℕ) := by
    exact_mod_cast (show u ≤ (l+u)/2 + ((u-l)/2+1) by omega)
  constructor <;> linarith only [hl,hu,h₁,h₂]

def lo (a : Box) (c : ℕ := 0) := c + (a.p-(a.n+a.e+c))
def hi (a : Box) := a.p+a.e-a.n

theorem Has.lo (ha : a.Has x) {c : ℕ} (h : (c:ℝ) ≤ x*K) : (a.lo c:ℝ) ≤ x*K := by
  rw [scaled,abs_le] at ha
  rw [Box.lo,Nat.cast_add]
  rcases le_total (a.n+a.e+c) a.p with hc|hc
  · rw [Nat.cast_sub hc]
    push_cast
    linarith only [ha]
  rw [Nat.sub_eq_zero_of_le hc,Nat.cast_zero, add_zero]
  exact h

theorem Has.hi (ha : a.Has x) : x*K ≤ (a.hi:ℝ) := by
  rw [scaled,abs_le] at ha
  rw [Box.hi]
  rcases le_total a.n (a.p+a.e) with h|h
  · rw [Nat.cast_sub h,Nat.cast_add]
    linarith only [ha]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  have : (a.p:ℝ)+a.e ≤ a.n := by exact_mod_cast h
  linarith only [this,ha]

def inv (a : Box) (c : ℕ) := bracket (K*K / a.hi) (K*K / (a.lo c) + 1)

theorem Has.inv (ha : a.Has x) {c : ℕ} (hc : 0 < c) (h : (c:ℝ) ≤ x*K) :
    (a.inv c).Has x⁻¹ := by
  have h0 : (0:ℝ) < c := by exact_mod_cast hc
  have hK := K_real
  have hx : 0 < x := pos_of_mul_pos_left (h0.trans_le h) hK.le
  have hl := ha.lo h
  have hl' : 0 < a.lo c := hc.trans_le (Nat.le_add_right _ _)
  have hu := ha.hi
  have hu' : 0 < a.hi := by exact_mod_cast ((h0.trans_le h).trans_le hu)
  apply bracket_has
  · rw [inv_mul_eq_div,le_div_iff₀ hx]
    apply le_of_mul_le_mul_right _ hK
    have ht := (round_bounds (K*K) a.hi hu').1
    rw [Nat.cast_mul] at ht
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans ht
  · rw [inv_mul_eq_div,div_le_iff₀ hx]
    apply le_of_mul_le_mul_right _ hK
    have ht := (round_bounds (K*K) (a.lo c) hl').2
    rw [Nat.cast_mul] at ht
    rw [Nat.cast_add,Nat.cast_one,mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left hl (by positivity))

/-- A guess for the integer square root. Only the final bounds matter. -/
def guess (n : ℕ) : ℕ → ℕ
  | 0 => 2*K
  | k+1 => let m := guess n k; (m+n/m)/2

def up (n : ℕ) :=
  let m := guess n 11 + 1
  m + (n - m*m)

theorem up_pos (n : ℕ) : 0 < up n := by dsimp [up]; omega
theorem up_sq (n : ℕ) : n ≤ up n * up n := by
  let m := guess n 11 + 1
  change n ≤ (m+(n-m*m))*(m+(n-m*m))
  have hm : 1 ≤ m := Nat.succ_pos _
  nlinarith [show n ≤ m*m + (n-m*m) by omega]

def root (a : Box) (c : ℕ := 0) :=
  let n := a.lo c * K
  bracket (n / up n) (up (a.hi*K))

theorem Has.root (ha : a.Has x) {c : ℕ} (h : (c:ℝ) ≤ x*K) :
    (a.root c).Has √x := by
  have hK := K_real
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h) hK
  have hs : (√x*K)^2 = x*K*K := by rw [mul_pow,Real.sq_sqrt hx]; ring
  apply bracket_has
  · let n := a.lo c * K
    have h₁ : (n / up n) * (n / up n) ≤ n := by
      have h₂ := Nat.div_mul_le_self n (up n)
      have h₃ := Nat.le_of_mul_le_mul_right (h₂.trans (up_sq n)) (up_pos n)
      exact (Nat.mul_le_mul_left _ h₃).trans h₂
    have h₂ : ((↑(n / up n:ℕ):ℝ))^2 ≤ (a.lo c:ℝ)*K := by
      rw [sq]
      exact_mod_cast h₁
    exact le_of_sq_le_sq (h₂.trans (hs.symm ▸ mul_le_mul_of_nonneg_right (ha.lo h) hK.le))
      (by positivity)
  · have he : (a.hi:ℝ)*K ≤ (up (a.hi*K):ℝ)^2 := by
      rw [sq]
      exact_mod_cast up_sq (a.hi*K)
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs]
    exact (mul_le_mul_of_nonneg_right ha.hi hK.le).trans he

def central (a : Box) : Box := ⟨a.p,a.n,0⟩
def err (a : Box) : Box := ⟨0,0,a.e⟩

theorem central_has (a : Box) : a.central.Has a.mid := by simp [central,Has,mid,rad]
theorem Has.err (ha : a.Has x) : a.err.Has (x-a.mid) := by
  simpa only [Box.err,Has,mid,Nat.cast_zero,zero_sub,neg_zero,zero_div,sub_zero,rad] using ha

def upper (a : Box) : Box := ⟨a.p+a.e,a.n,0⟩
theorem upper_eq (a : Box) : a.upper.Has (a.mid + a.rad) := by
  rw [Has,upper,mid,rad,mid,rad,Nat.cast_add]
  ring_nf
  simp

def byNat (a : Box) (d : ℕ) : Box := ⟨a.p/d,a.n/d,a.e/d+2⟩
theorem Has.byNat (ha : a.Has x) {d : ℕ} (hd : 0 < d) :
    (a.byNat d).Has (x/d) := by
  rw [scaled] at ha ⊢
  apply round_err _ _ _ _ hd
  rw [mul_right_comm, div_mul_cancel₀ _ (show (d:ℝ) ≠ 0 by positivity)]
  exact ha

def ztimes (a : Box) : ℤ → Box
  | .ofNat i => a.times i
  | .negSucc i => (a.times (i+1)).neg

theorem Has.ztimes (ha : a.Has x) (m : ℤ) : (a.ztimes m).Has (x*m) := by
  cases m with
  | ofNat i => exact_mod_cast ha.times i
  | negSucc i =>
    rw [show (Int.negSucc i:ℝ) = -((↑(i+1 : ℕ)):ℝ) by simp [Int.cast_negSucc],
      mul_neg]
    exact (ha.times (i+1)).neg

end Box
end Submission.Lib.CliffordRanges
