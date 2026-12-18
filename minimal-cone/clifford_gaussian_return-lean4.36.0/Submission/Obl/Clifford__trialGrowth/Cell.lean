import Submission.Obl.Clifford__trialGrowth.Clip
import Submission.Obl.Clifford__trialGrowth.Mass

/-! # Enclosures of values on the unit torus

A cell contains the polynomial's packed value, a bound on the
absolute value of each coefficient, and the accumulated error in
the same units as its coefficients. Multiplication rounds to the
original grid. Its error is checked over the full product grid.
-/

open Finset AddMonoidAlgebra
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Tensor
open Pack

namespace Grid
variable (r : Grid)

def slots := (2*r.n+1)*r.width

def mass (z : ℤ) := magnitude r.b r.slots z

def cost (z : ℤ) :=
  magnitude r.b r.len (z - ((r.unit*r.scale:ℕ):ℤ)*r.result z)

def allows (len a : ℕ) : Bool :=
  decide (a < bit r.b ∧ len*a+1 < bit r.radix)

def productSize (a b : ℕ) :=
  (2*r.m+1)*(2*r.n+1)*(a*b) + (2*r.m+1)*(2*r.n+1)*(r.unit*r.size)

def accepts (a b : ℕ) : Bool :=
  r.allows r.slots a && r.allows r.slots b &&
    r.allows r.len (r.productSize a b)

variable {x y : ℂ} {p q : Poly} {a b : ℕ} {v w : ℤ}

theorem permits (len a : ℕ) (ha : r.allows len a) :
    a < 2^r.b ∧ len*a+1 < 2^(r.b+2) := by
  simpa only [allows,bit_eq,decide_eq_true_eq,radix] using ha

theorem eval_le (ha : r.allows r.slots a)
    (hp : Data p (2*r.m) (2*r.n) a) (hv : enc r.radix r.width p = v)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖eval x y p‖ ≤ (r.mass v:ℝ) := by
  have h := r.permits _ _ ha
  rw [←hv]
  exact hp.norm_mass (show 2*r.m < r.width by unfold width; omega) h.1 h.2 hx hy

theorem defect (h : r.Valid) (ht : r.allows r.len (r.productSize a b))
    (hp : Data p (2*r.m) (2*r.n) a) (hv : enc r.radix r.width p = v)
    (hq : Data q (2*r.m) (2*r.n) b) (hw : enc r.radix r.width q = w)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖eval x y p * eval x y q - r.factor x y * eval x y (r.approx (v*w))‖ ≤
      (r.cost (v*w):ℝ) := by
  let f : Poly := single (r.m,r.n) (r.unit:ℤ)
  have hs : (r.m,r.n) ∈ box (2*r.m) (2*r.n) := (mem_box _ _ _).mpr (by dsimp; omega)
  have hf : Data f (2*r.m) (2*r.n) r.unit := by
    simpa using Data.single hs (r.unit:ℤ)
  have hh := r.approx_holds h (v*w)
  have he : Data (p*q-f*r.approx (v*w)) (2*r.m+2*r.m) (2*r.n+2*r.n)
      (r.productSize a b) := (hp.mul hq).sub (hf.mul hh.data)
  have hm : 2*r.m+2*r.m < r.width := by unfold width; omega
  have hl : (2*r.n+2*r.n+1)*r.width = r.len := by unfold len; ring
  have hA := r.permits _ _ ht
  have hg := he.norm_mass hm hA.1 (by rw [hl]; exact hA.2) hx hy
  have h₁ : enc r.radix r.width f = ((r.unit*r.scale:ℕ):ℤ) := by
    unfold f
    rw [enc_single,show loc r.width (r.m,r.n) = r.center from rfl,
      scale,bit_eq,pow_mul]
    norm_cast
  have h₂ : eval x y f = r.factor x y := by
    simp only [f,eval_single,Int.cast_natCast,factor]
  rw [hl,map_sub,map_mul,map_mul,h₂,show r.b+2=r.radix from rfl,map_sub,map_mul,
    map_mul,hv,hw,h₁,hh.code] at hg
  exact hg

end Grid

structure Cell where
  val : ℤ
  coeff : ℕ
  err : ℕ
  ok : Bool

namespace Cell

def pure (v : ℤ) (a : ℕ) : Cell := ⟨v,a,0,true⟩

def add (p q : Cell) : Cell :=
  ⟨p.val+q.val,p.coeff+q.coeff,p.err+q.err,p.ok && q.ok⟩

def sub (p q : Cell) : Cell :=
  ⟨p.val-q.val,p.coeff+q.coeff,p.err+q.err,p.ok && q.ok⟩

def times (a : ℤ) (p : Cell) : Cell :=
  ⟨a*p.val,a.natAbs*p.coeff,a.natAbs*p.err,p.ok⟩

variable (r : Grid)

def mul (p q : Cell) : Cell :=
  let z := p.val*q.val
  let e := r.cost z + r.mass p.val*q.err + p.err*(r.mass q.val+q.err)
  ⟨r.result z,r.size,e/r.unit + 1,p.ok && q.ok && r.accepts p.coeff q.coeff⟩

def test (p : Cell) (n d : ℕ) : Bool :=
  p.ok && r.allows r.slots p.coeff && decide ((r.mass p.val+p.err)*d ≤ r.unit*n)

def Represents (x y : ℂ) (p : Cell) (z : ℂ) : Prop :=
  p.ok → ∃ P : Poly, Data P (2*r.m) (2*r.n) p.coeff ∧
    enc r.radix r.width P = p.val ∧
    ‖z*r.factor x y - eval x y P‖ ≤ (p.err:ℝ)


variable {r : Grid} {x y z w : ℂ} {p q : Cell} {a b : ℕ}

theorem of_pure {v : ℤ} {P : Poly} (hp : Data P (2*r.m) (2*r.n) a)
    (hv : enc r.radix r.width P = v) (he : z*r.factor x y = eval x y P) :
    Represents r x y (pure v a) z := by
  exact fun _ => ⟨P,hp,hv,by simp [pure,he]⟩

theorem Represents.add (hp : Represents r x y p z) (hq : Represents r x y q w) :
    Represents r x y (add p q) (z+w) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨P,hP,hv,he⟩ := hp h₁
  obtain ⟨Q,hQ,hu,hf⟩ := hq h₂
  refine ⟨P+Q,hP.add hQ,by rw [map_add,hv,hu]; rfl,?_⟩
  rw [map_add,add_mul,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add he hf).trans_eq (Nat.cast_add ..).symm)

theorem Represents.sub (hp : Represents r x y p z) (hq : Represents r x y q w) :
    Represents r x y (sub p q) (z-w) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨P,hP,hv,he⟩ := hp h₁
  obtain ⟨Q,hQ,hu,hf⟩ := hq h₂
  refine ⟨P-Q,hP.sub hQ,by rw [map_sub,hv,hu]; rfl,?_⟩
  rw [map_sub,sub_mul,sub_sub_sub_comm]
  exact (norm_sub_le ..).trans ((add_le_add he hf).trans_eq (Nat.cast_add ..).symm)

theorem Represents.times (hp : Represents r x y p z) (d : ℤ) :
    Represents r x y (times d p) (d*z) := by
  intro h
  obtain ⟨P,hP,hv,he⟩ := hp h
  refine ⟨d • P,hP.smul d,by rw [map_zsmul,hv,zsmul_eq_mul,Int.cast_id]; rfl,?_⟩
  rw [map_zsmul,zsmul_eq_mul,mul_assoc,← mul_sub,norm_mul,Complex.norm_intCast]
  apply (mul_le_mul_of_nonneg_left he (abs_nonneg (d:ℝ))).trans_eq
  change _ = ((d.natAbs*p.err:ℕ):ℝ)
  rw [Nat.cast_mul, ← Int.cast_natCast d.natAbs,Int.natCast_natAbs,Int.cast_abs]

theorem Represents.mul (hr : r.Valid) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : Represents r x y p z) (hq : Represents r x y q w) :
    Represents r x y (mul r p q) (z*w) := by
  intro h
  change ((p.ok && q.ok) && r.accepts p.coeff q.coeff) = true at h
  simp only [Grid.accepts,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,⟨⟨h₃,h₄⟩,h₅⟩⟩ := h
  obtain ⟨P,hP,hv,he⟩ := hp h₁
  obtain ⟨Q,hQ,hu,hf⟩ := hq h₂
  let v := p.val*q.val
  have hj := r.approx_holds hr v
  refine ⟨_,hj.data,hj.code,?_⟩
  let F := r.factor x y
  let E := eval x y
  have hw : ‖w*F‖ ≤ (r.mass q.val:ℝ) + q.err := by
    rw [add_comm]
    exact (norm_le_norm_sub_add _ (E Q)).trans (add_le_add hf (r.eval_le h₄ hQ hu hx hy))
  have h8 := r.defect hr h₅ hP hv hQ hu hx hy
  have h9 : ‖E P * (w*F - E Q)‖ ≤ (r.mass p.val:ℝ)*q.err := by
    rw [norm_mul]
    exact mul_le_mul (r.eval_le h₃ hP hv hx hy) hf (norm_nonneg _) (by positivity)
  have h10 : ‖(z*F - E P)*(w*F)‖ ≤ (p.err:ℝ)*((r.mass q.val:ℝ)+q.err) := by
    rw [norm_mul]
    exact mul_le_mul he hw (norm_nonneg _) (by positivity)
  have h11 : 0 < (r.unit:ℝ) := by exact_mod_cast r.unit_pos
  apply le_of_mul_le_mul_right _ h11
  rw [← r.factor_norm hx hy,← norm_mul]
  change ‖(z*w*F-E (r.approx v))*F‖ ≤ _
  rw [show (z*w*F-E (r.approx v))*F =
    (E P * E Q - F*E (r.approx v)) + E P * (w*F - E Q) + (z*F - E P)*(w*F) by ring]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add h8 h9)) h10).trans
  rw [r.factor_norm hx hy]
  let e := r.cost v+r.mass p.val*q.err+p.err*(r.mass q.val+q.err)
  have h12 : e ≤ (e/r.unit+1)*r.unit := by
    rw [Nat.succ_mul]
    exact (Nat.lt_div_mul_add r.unit_pos).le
  change _ ≤ ((e/r.unit+1:ℕ):ℝ)*r.unit
  exact_mod_cast h12

theorem Represents.test (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : Represents r x y p z) (ht : test r p a b) :
    ‖z‖ * b ≤ (a:ℝ) := by
  simp only [Cell.test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨P,hP,hv,he⟩ := hp ht.1.1
  have hm := r.eval_le ht.1.2 hP hv hx hy
  have hu : ‖z*r.factor x y‖ ≤ ((r.mass p.val+p.err:ℕ):ℝ) := by
    rw [Nat.cast_add,add_comm]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add he hm)
  rw [norm_mul,r.factor_norm hx hy] at hu
  apply le_of_mul_le_mul_right _ (show 0 < (r.unit:ℝ) by exact_mod_cast r.unit_pos)
  rw [mul_right_comm,mul_comm (a:ℝ)]
  exact (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg b)).trans (by exact_mod_cast ht.2)

end Cell
end Submission.Obl.Clifford__trialGrowth.Tensor
