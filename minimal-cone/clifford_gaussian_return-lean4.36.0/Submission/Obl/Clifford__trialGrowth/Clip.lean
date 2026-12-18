import Submission.Obl.Clifford__trialGrowth.Tensor

/-! # Truncating packed products

Any natural number gives a polynomial by reading the low bits in a
rectangular array of slots. This is an unconditional construction. The
quality of the resulting rounded product is checked separately.
-/
open Finset AddMonoidAlgebra
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Tensor
open Pack

def rect (b w m n : ℕ) := rep b (m+1)*rep (b*w) (n+1)

variable {m n w b k : ℕ}

noncomputable def table (m n : ℕ) (f : Index → ℤ) : Poly :=
  ofCoeff (Finsupp.onFinset (box m n) (fun i => if i ∈ box m n then f i else 0)
    (fun i hi => by split at hi <;> simp_all))

theorem table_coeff (m n : ℕ) (f : Index → ℤ) (i : Index) :
    (table m n f).coeff i = if i ∈ box m n then f i else 0 := rfl

theorem table_support (m n : ℕ) (f : Index → ℤ) :
    (table m n f).coeff.support ⊆ box m n := by
  intro i hi
  rw [Finsupp.mem_support_iff,table_coeff] at hi
  split at hi
  · assumption
  contradiction

theorem eval_table (m n : ℕ) (f : Index → ℤ) {R : Type*} [CommRing R] (x y : R) :
    eval x y (table m n f) = ∑ i ∈ box m n, (f i:R) * (x^i.1*y^i.2) := by
  rw [eval_box (table_support _ _ _)]
  exact sum_congr rfl fun i hi => by rw [table_coeff,ite_eq_left hi]

theorem enc_table (hb : 0 < b) (hw : 0 < w) (m n : ℕ) (d : ℤ) :
    enc b w (table m n (fun _ => d)) = d * rect b w m n := by
  rw [enc,eval_table,rect,rep_eq hb,rep_eq (Nat.mul_pos hb hw),box,sum_product]
  simp only [Int.cast_id, Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat]
  rw [sum_mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum,pow_mul]

theorem support_width (hw : m < w) (n : ℕ) (f : Index → ℤ) :
    (table m n f).coeff.support ⊆ box (w-1) n := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := (mem_box _ _ _).mp (table_support _ _ _ hi)
  exact (mem_box _ _ _).mpr ⟨by omega,h₂⟩

theorem enc_nat (hw : m < w) (n b : ℕ) (f : Index → ℕ) :
    enc b w (table m n (fun i => (f i:ℤ))) =
      (pack b ((n+1)*w) (fun j => if split w j ∈ box m n then f (split w j) else 0) : ℤ) := by
  rw [enc_value (by omega) (support_width hw n _)]
  unfold value pack
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [table_coeff]

theorem rect_pack (hw : m < w) (hb : 0 < b) (n d : ℕ) :
    d*rect b w m n =
      pack b ((n+1)*w) (fun j => if split w j ∈ box m n then d else 0) := by
  have h := enc_nat hw n b (fun _ => d)
  rw [enc_table hb (by omega)] at h
  exact_mod_cast h

theorem rect_lt (hw : m < w) (hb : 0 < b) {d : ℕ} (hd : d < 2^b) (n : ℕ) :
    d*rect b w m n < (2^b)^((n+1)*w) := by
  rw [rect_pack hw hb]
  exact pack_lt _ _ _ (fun _ _ => by split <;> omega)

theorem rect_digit (hw : m < w) (hb : 0 < b) {d : ℕ} (hd : d < 2^b)
    {j : ℕ} (hj : j < (n+1)*w) :
    digit b (d * rect b w m n) j = if split w j ∈ box m n then d else 0 := by
  rw [rect_pack hw hb]
  exact digit_pack (fun _ _ => by split <;> omega) hj

theorem rect_mask (hw : m < w) (hb : 0 < b) (hk : k ≤ b) (n v : ℕ) :
    enc b w (table m n (fun i => ((digit b v (loc w i) % 2^k : ℕ) : ℤ))) =
      ((v &&& ((bit k-1)*rect b w m n) : ℕ):ℤ) := by
  have hm : bit k-1 < 2^b := by
    rw [bit_eq]
    have h₁ : 0 < 2^k := by positivity
    have h₂ : 2^k ≤ 2^b := Nat.pow_le_pow_right (by decide) hk
    omega
  have hh : v &&& ((bit k-1)*rect b w m n) < (2^b)^((n+1)*w) :=
    lt_of_le_of_lt Nat.and_le_right (rect_lt hw hb hm n)
  rw [enc_nat hw,← Nat.mod_eq_of_lt hh, mod_eq_pack]
  apply congrArg Nat.cast
  unfold pack
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [digit_and,rect_digit hw hb hm (mem_range.mp hi),loc_split]
  split
  · rw [bit_eq,Nat.and_two_pow_sub_one_eq_mod]
  simp


def mask (b w m n k : ℕ) := (bit (k+1)-1)*rect b w m n
def bias (b w m n k : ℕ) := bit k * rect b w m n

def read (b w m n k v : ℕ) : ℤ :=
  ((v &&& mask b w m n k : ℕ):ℤ) - (bias b w m n k : ℤ)

noncomputable def decode (b w m n k v : ℕ) : Poly :=
  table m n (fun i => ((digit b v (loc w i) % 2^(k+1) : ℕ) : ℤ) - (2:ℤ)^k)

theorem decode_data (b w m n k v : ℕ) : Data (decode b w m n k v) m n (2^k) := by
  refine ⟨table_support _ _ _,fun i => ?_⟩
  unfold decode
  rw [table_coeff]
  split
  · have hh := Nat.mod_lt (digit b v (loc w i)) (show 0 < 2^(k+1) by positivity)
    rw [pow_succ] at hh
    rw [abs_le]
    have he : ((2^k : ℕ) : ℤ) = (2:ℤ)^k := by norm_cast
    omega
  rw [abs_zero]
  positivity

theorem enc_decode (hw : m < w) (hk : k < b) (n v : ℕ) :
    enc b w (decode b w m n k v) = read b w m n k v := by
  have hb : 0 < b := by omega
  have he : decode b w m n k v =
      table m n (fun i => ((digit b v (loc w i) % 2^(k+1) : ℕ):ℤ)) -
        table m n (fun _ => (2:ℤ)^k) := by
    ext i
    simp only [decode,coeff_sub,Finsupp.sub_apply,table_coeff]
    split <;> simp
  rw [he,map_sub,rect_mask hw hb (by omega : k+1 ≤ b),enc_table hb (by omega)]
  simp [read,mask,bias,bit_eq]


/-- Degree limits are 2m and 2n. A coefficient a at the slot (i,j)
represents a x^(i-m) y^(j-n) / 2^p. -/
structure Grid where
  m : ℕ
  n : ℕ
  b : ℕ
  k : ℕ
  p : ℕ
  t : ℕ

namespace Grid

variable (r : Grid)

def width := 4*r.m+1
def len := (4*r.n+1)*r.width
def unit := bit r.p
def size := bit r.k
def center := r.m + r.width*r.n
def radix := r.b+2
def scale := bit (r.radix*r.center)
def block := rect r.radix r.width (2*r.m) (2*r.n)
def units := rep r.radix r.len

def input (v : ℕ) := read r.radix r.width (2*r.m) (2*r.n) r.k v

def rounded (z : ℤ) : ℕ :=
  let d := bit (r.b+1) + r.size*r.unit + r.unit/2
  (z + ((d*r.units : ℕ):ℤ)).toNat >>> (r.p+r.radix*r.center)

def result (z : ℤ) := r.input (r.rounded z)

def verify (z : ℤ) : Bool :=
  check r.b r.len r.t (z - ((r.unit*r.scale:ℕ):ℤ) * r.result z)

def Valid : Prop :=
  r.k < r.radix ∧ r.t ≤ r.b ∧
    (2*r.m+1)*(2*r.n+1)*(r.size*r.size) +
    (2*r.m+1)*(2*r.n+1)*(r.unit*r.size) < bit r.b

scoped instance : Decidable r.Valid := by unfold Valid; infer_instance

noncomputable def initial (v : ℕ) := decode r.radix r.width (2*r.m) (2*r.n) r.k v
noncomputable def approx (z : ℤ) := r.initial (r.rounded z)

structure Holds (p : Poly) (v : ℤ) : Prop where
  data : Data p (2*r.m) (2*r.n) r.size
  code : enc r.radix r.width p = v

theorem initial_holds (hv : r.Valid) (v : ℕ) : r.Holds (r.initial v) (r.input v) := by
  refine ⟨?_, enc_decode (by unfold width; omega) hv.1 _ _⟩
  unfold initial size
  rw [bit_eq]
  exact decode_data _ _ _ _ _ _

theorem approx_holds (hv : r.Valid) (z : ℤ) : r.Holds (r.approx z) (r.result z) :=
  r.initial_holds hv _

def area := (2*r.m+2*r.m+1)*(2*r.n+2*r.n+1)*bit r.t

noncomputable def factor (x y : ℂ) := (r.unit:ℂ)*(x^r.m*y^r.n)
noncomputable def view (p : Poly) (x y : ℂ) := eval x y p / (r.factor x y)

theorem valid_error (hv : r.Valid) {p q : Poly} {v w : ℤ} (hp : r.Holds p v)
    (hq : r.Holds q w) (ht : r.verify (v*w))
    {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖eval x y p * eval x y q - r.factor x y * eval x y (r.approx (v*w))‖ ≤ (r.area:ℝ) := by
  have hs : (r.m,r.n) ∈ box (2*r.m) (2*r.n) := (mem_box _ _ _).mpr (by dsimp; omega)
  have hh := r.approx_holds hv (v*w)
  have hw : 2*r.m+2*r.m < r.width := by unfold width; omega
  have hb := hv.2.2
  rw [bit_eq] at hb
  have he := product_error hp.data hq.data hh.data (r.unit:ℤ) hw hv.2.1
    (by simpa only [Int.natAbs_natCast] using hb) hs
  have hs₁ : loc r.width (r.m,r.n) = r.center := rfl
  have hs₂ : ((2:ℤ)^(r.b+2))^r.center = (r.scale:ℤ) := by
    rw [scale,bit_eq,pow_mul]
    simp [radix]
  have hh' : (r.n*2 + r.n*2 + 1)*r.width = r.len := by unfold len; ring
  have hcheck : check r.b ((2*r.n+2*r.n+1)*r.width) r.t
    (enc (r.b+2) r.width p * enc (r.b+2) r.width q -
      (r.unit:ℤ)*((2:ℤ)^(r.b+2))^(loc r.width (r.m,r.n))*enc (r.b+2) r.width (r.approx (v*w))) := by
    rw [hs₁,hs₂,mul_comm 2 r.n,hh']
    unfold verify at ht
    rw [Nat.cast_mul] at ht
    have h1 := hp.code
    have h2 := hq.code
    have h3 := hh.code
    unfold radix at h1 h2 h3
    rwa [h1,h2,h3]
  simpa only [factor,area,bit_eq,Int.cast_natCast] using he hcheck hx hy


theorem unit_pos : 0 < r.unit := by rw [unit,bit_eq]; positivity

theorem factor_norm {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖r.factor x y‖ = (r.unit:ℝ) := by
  simp [factor,norm_pow,hx,hy]

theorem factor_ne {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    r.factor x y ≠ 0 := by
  rw [← norm_pos_iff,r.factor_norm hx hy]
  exact_mod_cast r.unit_pos

theorem error (hv : r.Valid) {p q : Poly} {v w : ℤ} (hp : r.Holds p v)
    (hq : r.Holds q w) (ht : r.verify (v*w))
    {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖r.view p x y * r.view q x y - r.view (r.approx (v*w)) x y‖ ≤
      (r.area:ℝ)/(r.unit:ℝ)^2 := by
  have hf := r.factor_ne hx hy
  rw [show r.view p x y * r.view q x y - r.view (r.approx (v*w)) x y =
    (eval x y p * eval x y q - r.factor x y * eval x y (r.approx (v*w))) /
      (r.factor x y)^2 by unfold view; field_simp]
  rw [norm_div,norm_pow,r.factor_norm hx hy]
  exact div_le_div_of_nonneg_right (r.valid_error hv hp hq ht hx hy) (sq_nonneg _)

end Grid
end Submission.Obl.Clifford__trialGrowth.Tensor

