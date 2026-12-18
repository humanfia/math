-- Adapted from o046 x0120 14384ee, WeightBound/Encoding.lean
import Submission.Obl.Clifford__trialWeight.WeightBound.Transform
import Submission.Obl.Clifford__trialWeight.WeightBound.Net
import Submission.Obl.Clifford__trialGrowth.Repair.Short
import Submission.Obl.Clifford__trialGrowth.Derivatives

/-! ## The Laurent polynomial associated with a triangular Bernstein net -/
open Set Submission.Lib.CliffordEllipse.Ellipse
open Submission.Lib.CliffordAngular.Spectral (cheb)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Bezier
open Submission.Obl.Clifford__trialGrowth
open Tensor Series

def X := axis (1,0)
def Y := axis (0,1)

def A := (1+Y)^2*(1+X)^2
def B := (1+Y)^2*(-(1-X)^2)
def H := -4*X*(1-Y)^2

def poly (c : Controls) : ℕ → ℕ → ℕ → Poly
  | 0,k,i => AddMonoidAlgebra.single (0,0) (c k i)
  | d+1,k,i => H * poly c d k i + A * poly c d (k+1) (i+1) + B * poly c d (k+1) i

theorem factors : Data A 2 2 192 ∧ Data B 2 2 192 ∧ Data H 2 2 192 := by
  have hx : Data X 1 0 1 := Data.single (by simp [mem_box]) 1
  have hy : Data Y 0 1 1 := Data.single (by simp [mem_box]) 1
  have h : Data (1 : Poly) 0 0 1 := by
    change Data (AddMonoidAlgebra.single (0,0) (1:ℤ)) 0 0 1
    exact Data.single (by simp [mem_box]) 1
  have h1 := h.widen le_rfl (show 0 ≤ 1 by decide) le_rfl
  have h2 := h.widen (show 0 ≤ 1 by decide) le_rfl le_rfl
  have hu : Data ((1+Y)^2) 0 2 8 := by rw [pow_two]; exact (h1.add hy).mul (h1.add hy)
  have hv : Data ((1-Y)^2) 0 2 8 := by rw [pow_two]; exact (h1.sub hy).mul (h1.sub hy)
  have hr : Data ((1+X)^2) 2 0 8 := by rw [pow_two]; exact (h2.add hx).mul (h2.add hx)
  have hs : Data ((1-X)^2) 2 0 8 := by rw [pow_two]; exact (h2.sub hx).mul (h2.sub hx)
  have hs' : Data (-((1-X)^2)) 2 0 8 := by simpa using hs.smul (-1)
  refine ⟨hu.mul hr,hu.mul hs',?_⟩
  have hm : Data (-4*X) 1 0 4 := by simpa [zsmul_eq_mul] using hx.smul (-4)
  exact (hm.mul hv).widen (by decide) (by decide) (by decide)

theorem height {c : Controls} {k i d : ℕ} (h : Bounds 55 (control c) (3/5) 40 (16/5))
    (hk : k+d ≤ 55) (hi : i ≤ k) :
    Data (poly c d k i) (2*d) (2*d) (5184^d*2^54) := by
  induction d generalizing k i with
  | zero =>
    have hh := h.upper k hk i hi
    rw [control,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^48),
      div_le_iff₀ (by positivity)] at hh
    have ha : (c k i).natAbs ≤ 2^54 := by
      rw [← Int.ofNat_le,Int.natCast_natAbs]
      exact_mod_cast (show |(c k i : ℝ)| ≤ ((2^54:ℕ):ℝ) by push_cast; linarith)
    exact (Data.single (by simp [mem_box]) _).widen le_rfl le_rfl ha
  | succ d ih =>
    obtain ⟨ha,hb,hh⟩ := factors
    have h0 := hh.mul (ih (k := k) (i := i) (by omega) hi)
    have h1 := ha.mul (ih (k := k+1) (i := i+1) (by omega) (by omega))
    have h2 := hb.mul (ih (k := k+1) (i := i) (by omega) (by omega))
    exact ((h0.add h1).add h2).widen (by omega) (by omega) (by rw [pow_succ]; exact le_of_eq (by ring))

theorem eval_poly (b w : ℕ) (c : Controls) (d k i : ℕ) :
    enc b w (poly c d k i) = recurrence
      ((1+((2:ℤ)^b)^w)^2*(1+(2:ℤ)^b)^2)
      ((1+((2:ℤ)^b)^w)^2*(-(1-(2:ℤ)^b)^2))
      (-4*(2:ℤ)^b*(1-((2:ℤ)^b)^w)^2) c d k i := by
  unfold enc
  induction d generalizing k i with
  | zero => simp [poly,eval_single,recurrence]
  | succ d ih =>
    simp only [poly,map_add,map_mul,ih,recurrence]
    simp [H,A,B,X,Y,axis,eval_single,map_ofNat]

theorem modes {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (1+wave s)^2 = 4*wave s*s ∧ -(1-wave s)^2 = 4*wave s*(1-s) := by
  have he := wave_basis (i := 1) (m := 1) le_rfl s hs
  norm_num [cheb] at he
  constructor
  · linear_combination he
  · linear_combination -he

theorem polarized {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (c : Controls)
    (d k i : ℕ) :
    eval (wave t) (wave s) (poly c d k i) = (16 * wave t * wave s)^d * 2^48 *
      node (control c) (s,((s*(2*t-1):ℝ):ℂ)) d k i := by
  induction d generalizing k i with
  | zero =>
    simp [poly,eval_single,node,control]
    ring
  | succ d ih =>
    have hh : eval (wave t) (wave s) H = 16 * wave t * wave s *
        bottom (s,((s*(2*t-1):ℝ):ℂ)) := by
      simp [H,X,Y,axis,eval_single,bottom,map_ofNat]
      linear_combination 4 * wave t * (modes hs).2
    have ha : eval (wave t) (wave s) A = 16 * wave t * wave s *
        left (s,((s*(2*t-1):ℝ):ℂ)) := by
      simp [A,X,Y,axis,eval_single,left,(modes hs).1,(modes ht).1]
      ring
    have hb : eval (wave t) (wave s) B = 16 * wave t * wave s *
        right (s,((s*(2*t-1):ℝ):ℂ)) := by
      simp only [B,X,Y,axis,map_mul,map_neg,map_pow,map_sub,map_add,map_one,eval_single]
      simp [right,(modes hs).1]
      linear_combination 4 * wave s * s * (modes ht).2
    rw [poly,map_add,map_add,map_mul,map_mul,map_mul,hh,ha,hb,ih,ih,ih,node,pow_succ]
    ring

end Submission.Obl.Clifford__trialWeight.Bezier
