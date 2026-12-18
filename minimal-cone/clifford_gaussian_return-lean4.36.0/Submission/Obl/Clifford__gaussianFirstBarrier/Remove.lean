import Submission.Obl.Clifford__gaussianFirstBarrier.Faces

/-! ## Cancellation of the undetermined second derivative at a peak -/
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripCommute (along_line Slots)
open Submission.Lib.CliffordDrivenTriangle (K gap)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian

variable {f : ℝ × ℝ → ℝ} {r q t i j w k d g σ : ℝ} {p z L : Grid}

def raise (z : Grid) (i j w k : ℝ) (L : Grid) :=
  shift (incline z i j) (k*i+L.i) (k*j+L.j) (k*w+L.h)

def gamma (i j w k : ℝ) (L : Grid) : ℝ × ℝ × Slots :=
  (0,0,0,i,j,k*i+L.i,k*j+L.j,k*w+L.h)

theorem charge (hd : DifferentiableAt ℝ (total f t) (r,q,pack p))
    (hq : q ≠ 0) (hu : x r q = 0 ∨ i = 0) (hv : y r q = 0 ∨ j = 0) (w k : ℝ) (L : Grid) :
    fderiv ℝ (total f t) (r,q,pack p) (gamma i j w k L) =
      4*X r q p*i + 4*Y r q p*j + 4*y r q*Y r q p*k*w + form r q p L.i L.j L.h := by
  let b := 4*X r q p*i + 4*Y r q p*j + 4*y r q*Y r q p*k*w + form r q p L.i L.j L.h
  have he : (fun s : ℝ => total f t ((r,q,pack p) + s • gamma i j w k L)) =
      fun s : ℝ => eqn f t r q p + s*b := by
    funext s
    have h₁ := hu.imp_right fun h => show s*i = 0 by rw [h,mul_zero]
    have h₂ := hv.imp_right fun h => show s*j = 0 by rw [h,mul_zero]
    have h := incline_eq f t hq (shift p (s*(k*i+L.i)) (s*(k*j+L.j)) (s*(k*w+L.h))) h₁ h₂
    simp only [total,pack,unpack,gamma,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,mul_zero,add_zero]
    change eqn f t r q (incline (shift p (s*(k*i+L.i)) (s*(k*j+L.j)) (s*(k*w+L.h))) (s*i) (s*j)) = _
    rw [h,adjust]
    change eqn _ _ _ _ _ + form r q p _ _ _ + 4*X r q p*(s*i) + 4*Y r q p*(s*j) = _
    unfold b form
    rcases hu with hh|hh <;> rcases hv with hh'|hh' <;> rw [hh,hh'] <;> ring
  have hh := along_line hd (gamma i j w k L)
  rw [he] at hh
  exact (hh.unique (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add _)).trans (one_mul b)

theorem trim (h : Critical f t r q p (raise z i j w k L)) (hq : q ≠ 0)
    (hu : x r q = 0 ∨ i = 0) (hv : y r q = 0 ∨ j = 0) :
    HasDerivAt (flow f t r q p z)
      (-(4*X r q p*i + 4*Y r q p*j + 4*y r q*Y r q p*k*w + form r q p L.i L.j L.h)) 0 := by
  apply (along h.smooth z).congr_deriv
  have he : ((1,1,pack (raise z i j w k L)) : ℝ × ℝ × Slots) =
      (1,1,pack z) + gamma i j w k L := by simp [gamma,pack,raise,shift,incline]
  have ht := h.tangent
  rw [he,map_add,charge h.smooth hq hu hv w k L] at ht
  exact eq_neg_of_add_eq_zero_left ht

theorem on_shift (hu : x r q = 0 ∨ i = 0) (hv : y r q = 0 ∨ j = 0)
    (s : ℝ) (f : Function2) (t w : ℝ) (p z : Grid) :
    flow f t r q (shift p i j w) z s =
      flow f t r q p z s + 4*s*X (r+s) (q+s) (line p z s)*i +
        4*y r q*Y (r+s) (q+s) (line p z s)*w := by
  unfold flow
  have h : line (shift p i j w) z s = shift (line p z s) i j w := by
    simp only [line,shift,Grid.mk.injEq]
    exact ⟨trivial,trivial,trivial,by ring,by ring,by ring⟩
  rw [h,adjust,form,show x (r+s) (q+s) = x r q + s by unfold x; ring,
    show y (r+s) (q+s) = y r q by unfold y; ring]
  rcases hu with hh|hh <;> rcases hv with hh'|hh' <;> rw [hh,hh'] <;> ring

theorem shift_rate (hu : x r q = 0 ∨ i = 0) (hv : y r q = 0 ∨ j = 0)
    (hd : HasDerivAt (flow f t r q p z) d 0)
    (hy : HasDerivAt (fun s => Y (r+s) (q+s) (line p z s)) g 0) (w : ℝ) :
    HasDerivAt (flow f t r q (shift p i j w) z)
      (d + 4*X r q p*i + 4*y r q*g*w) 0 := by
  have hx : DifferentiableAt ℝ (fun s => X (r+s) (q+s) (line p z s)) 0 := by
    dsimp only [X,x,y,D,o,down,K,gap,line]
    fun_prop
  have ha := ((((hasDerivAt_id' (0:ℝ)).const_mul 4).fun_mul hx.hasDerivAt).mul_const i)
  have hb := ((hy.const_mul (4*y r q)).mul_const w)
  rw [show flow f t r q (shift p i j w) z =
      (fun s => flow f t r q p z s + 4*s*X (r+s) (q+s) (line p z s)*i +
        4*y r q*Y (r+s) (q+s) (line p z s)*w) from funext fun s => on_shift hu hv s f t w p z]
  apply ((hd.fun_add ha).fun_add hb).congr_deriv
  simp [line]

theorem remove (h : Critical f t r q (shift p i j w) (raise z i j w k L))
    (hq : q ≠ 0) (hp : (r,q) ∈ domain) (hr : r < 1) (hD : 0.0199 ≤ D r q p)
    (hu : x r q = 0 ∨ i = 0) (hv : y r q = 0 ∨ j = 0)
    (hi : σ*i ≤ 0) (hj : σ*j ≤ 0)
    (hd : HasDerivAt (flow f t r q p z) d 0)
    (hy : HasDerivAt (fun s => Y (r+s) (q+s) (line p z s)) g 0) :
    0 ≤ σ*(d-(k+g/Y r q p)*eqn f t r q p) + σ*form r q p L.i L.j L.h := by
  have h₀ := h.value
  rw [shift_value hu hv] at h₀
  have h₁ := (shift_rate hu hv hd hy w).unique (trim h hq hu hv)
  change d + 4*X r q p*i + 4*y r q*g*w =
      -(4*X r q p*i + 4*Y r q p*j + 4*y r q*Y r q p*k*w + form r q p L.i L.j L.h) at h₁
  have hl := lower hp hD
  have hx : 0 ≤ X r q p := (by positivity : 0 ≤ 0.0199*(1-r)^2).trans hl.1
  have hz : 0 < D r q p := by linarith
  have hy' : 0 < Y r q p := (mul_pos hz (pow_pos (sub_pos.mpr hr) 2)).trans_le hl.2.2.1
  have hc : d-(k+g/Y r q p)*eqn f t r q p + form r q p L.i L.j L.h =
      -(8*X r q p*i+4*Y r q p*j) := by
    rw [eq_neg_of_add_eq_zero_left h₀]
    field_simp
    linear_combination h₁
  rw [← mul_add,hc,mul_neg,neg_nonneg]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hx hi, mul_nonpos_of_nonneg_of_nonpos hy'.le hj]

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
