import Mathlib
import Submission.Lib.CliffordTrialChart

/-! # Finite bounds for the Hessians of the fixed strip trial

On the real band and on complex balls of radius 3/2000, we need
bounds for the value, the gradient and the Hessian of the physical
amplitude, and the Hessian of the signed height. These scalar
calculations use the same bounds on the coordinate change for both
cases.
-/
set_option autoImplicit false

namespace Submission.Lib.CliffordHessianBoxes

def v (s : ℚ) := 1 + 3*s/2
def w (s : ℚ) := 1 + 9*s/2 - 3*s^2
def K (s : ℚ) := s + 32*(1-s)/(5*v s^2)

structure Cell where
  lo : ℚ
  hi : ℚ

def box (i : ℕ) : Cell := ⟨i/64 - 13/100000, (i+1)/64 + 6/100000⟩

namespace Cell
def z (p : Cell) := p.hi + 13/100000 + 3/2000
def s (p : Cell) := p.hi + 3/2000
def k (p : Cell) := K p.lo + 41/1000
def l (p : Cell) := K p.hi - 41/1000
def j (p : Cell) := 32*(min (w p.lo) (w p.hi) - 7/1000) / (5 * v p.s ^ 3)
def u (p : Cell) := 32*(4-3*p.lo/2)/(5*v p.lo^3)
def t (p : Cell) := 126/(v (p.lo-3/2000))^4

def m (p : Cell) := max (p.k^2/p.j) (p.k + p.z*p.u*p.k/p.j)
def d (p : Cell) := max (p.k/p.j*(2*p.u+p.s*p.t*p.k/p.j))
  (p.u+p.u*p.k/p.j+p.z*((p.t*p.k+p.u^2)/p.j+p.s*p.u*p.k*p.t/p.j^2))

def r (p : Cell) := 1 + p.k/4
def b (p : Cell) := 1/4 + 1/p.l
def r₁ (p : Cell) := p.u*p.b/2
def r₂ (p : Cell) := p.t*p.b/2+p.u^2*p.b/(4*p.l)

def c (p : Cell) (f g : ℚ) := p.r*g+p.r₁*f
def e (p : Cell) (f g h : ℚ) := p.r*h+2*p.r₁*g+p.r₂*f
def first (p : Cell) (f g : ℚ) := p.c f g * p.m
def second (p : Cell) (f g h : ℚ) := (p.e f g h * p.m + p.c f g * p.d) * p.m
def height (p : Cell) (f g h : ℚ) := 2*p.first f g + p.z/p.l * p.second f g h

def Checked (p : Cell) : Prop :=
  0 < p.l ∧ 0 < p.j ∧ p.r * 6 ≤ 16 ∧ p.first 6 14 ≤ 500 ∧
  p.second 6 14 500 ≤ 120000 ∧ p.height 6 14 500 ≤ 4000 ∧
  p.height (16/5) (11/2) 90 ≤ 900

end Cell
local instance cellDecidable (p : Cell) : Decidable p.Checked := by unfold Cell.Checked; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem checked : ∀ i : Fin 64, (box i.val).Checked := by decide +kernel

open Metric Set
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordEllipse.Ellipse (Plane Space emb)

noncomputable section

/-- Complex extensions of the radial functions and first two derivatives of K. -/
def V (s : ℂ) := 1 + 3*s/2
def W (s : ℂ) := 1 + 9*s/2 - 3*s^2
def Kc (s : ℂ) := s + 32*(1-s)/(5*V s^2)
def K₁ (s : ℂ) := 1 - 32*(4-3*s/2)/(5*V s^3)
def K₂ (s : ℂ) := 32*(39/2-9*s/2)/(5*V s^4)
def J (s : ℂ) := Kc s - s*K₁ s

theorem J_eq {s : ℂ} (h : V s ≠ 0) : J s = 32*W s/(5*V s^3) := by
  delta J Kc K₁
  field_simp
  delta V W
  ring

theorem has_Kc {s : ℂ} (h : V s ≠ 0) : HasDerivAt Kc (K₁ s) s := by
  have hv : HasDerivAt V (0 + 3*1/2) s :=
    (hasDerivAt_const s (1 : ℂ)).add (((hasDerivAt_id' s).const_mul 3).div_const 2)
  have hs := hasDerivAt_id' s
  refine (hs.add (((hs.const_sub 1).const_mul 32).fun_div ((hv.pow 2).const_mul 5)
    (show 5 * V s ^ 2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ h)))).congr_deriv ?_
  delta K₁
  simp only [Pi.pow_apply]
  field_simp
  delta V
  ring

theorem has_K₁ {s : ℂ} (h : V s ≠ 0) : HasDerivAt K₁ (K₂ s) s := by
  have hv : HasDerivAt V (0 + 3*1/2) s :=
    (hasDerivAt_const s (1 : ℂ)).add (((hasDerivAt_id' s).const_mul 3).div_const 2)
  have hs := ((hasDerivAt_id' s).const_mul 3).div_const 2
  refine ((((hs.const_sub 4).const_mul 32).fun_div ((hv.pow 3).const_mul 5)
    (show 5 * V s ^ 3 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ h))).const_sub 1).congr_deriv ?_
  delta K₂
  simp only [Pi.pow_apply]
  field_simp
  delta V
  ring

def radial : Set ℝ := Icc (-(13/100000)) (1+6/100000)

theorem cover (x : ℝ) (h : x ∈ radial) :
    ∃ i : Fin 64, ((box i).lo : ℝ) ≤ x ∧ x ≤ ((box i).hi : ℝ) := by
  obtain ⟨hx,hx'⟩ := h
  by_cases h₀ : x ≤ 0
  · exact ⟨0, by norm_num [box]; linarith, by norm_num [box]; linarith⟩
  by_cases h₁ : 1 ≤ x
  · exact ⟨63, by norm_num [box]; linarith, by norm_num [box]; linarith⟩
  have hu : ⌊64*x⌋₊ < 64 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
  refine ⟨⟨_,hu⟩,?_⟩
  simp only [box]
  push_cast
  constructor <;> linarith [Nat.floor_le (show 0 ≤ 64*x by linarith),Nat.lt_floor_add_one (64*x)]

variable {x : ℝ} {s : ℂ}

private theorem v_bounds (hx : x ∈ radial) (hs : ‖s-x‖ ≤ 3/2000) :
    1+3*(x-3/2000)/2 ≤ ‖V s‖ ∧ ‖V s‖ ≤ 1+3*(x+3/2000)/2 := by
  obtain ⟨hl,-⟩ := hx
  have he : |‖V s‖ - (1+3*x/2)| ≤ 3*(3/2000)/2 := by
    have ht : 0 ≤ 1+3*x/2 := by linarith
    conv_lhs => rhs; rhs; rw [← Complex.norm_of_nonneg ht]
    refine (abs_norm_sub_norm_le ..).trans ?_
    rw [show V s - ↑(1+3*x/2) = 3*(s-x)/2 by delta V; push_cast; ring,norm_div,norm_mul]
    norm_num
    linarith
  constructor <;> linarith [abs_le.mp he]

private theorem disk (hx : x ∈ radial) (hs : ‖s-x‖ ≤ 3/2000) :
    V s ≠ 0 ∧ ‖K₂ s‖ ≤ 126 / ‖V s‖ ^ 4 ∧ ‖K₂ s‖ ≤ 130 := by
  have hv : 997/1000 ≤ ‖V s‖ := by linarith [(v_bounds hx hs).1,hx.1]
  have h : ‖39/2-9*s/2‖ ≤ 196/10 := by
    rw [show (39/2-9*s/2) = ((39/2-9*x/2:ℝ):ℂ) - 9*(s-x)/2 by push_cast; ring]
    refine (norm_sub_le ..).trans ?_
    rw [Complex.norm_of_nonneg (by linarith [hx.2] : 0 ≤ 39/2-9*x/2),norm_div,norm_mul]
    norm_num
    linarith [hx.1]
  have hu : ‖K₂ s‖ ≤ 126 / ‖V s‖ ^ 4 := by
    rw [K₂,norm_div,norm_mul,norm_mul,norm_pow]
    norm_num
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨norm_pos_iff.mp (by linarith),hu,hu.trans ?_⟩
  calc
    _ ≤ (126:ℝ) / (997/1000)^4 := by gcongr
    _ ≤ _ := by norm_num

private theorem near (hx : x ∈ radial) (hs : ‖s-x‖ ≤ 3/2000) :
    ‖K₁ s - K₁ x‖ ≤ 1 := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := K₁)
    (fun z hz => (has_K₁ (disk hx (by rwa [← dist_eq_norm,← mem_closedBall] : ‖z-x‖ ≤ 3/2000)).1).differentiableAt)
    (C := 130) (fun z hz => by
      have hd := disk hx (by rwa [← dist_eq_norm,← mem_closedBall] : ‖z-x‖ ≤ 3/2000)
      rw [(has_K₁ hd.1).deriv]
      exact hd.2.2) (convex_closedBall (x:ℂ) (3/2000))
    (mem_closedBall_self (by norm_num)) (by rwa [mem_closedBall,dist_eq_norm] : s ∈ _)
  linarith

def vr (x : ℝ) := 1 + 3*x/2
def wr (x : ℝ) := 1 + 9*x/2 - 3*x^2
def kr (x : ℝ) := x + 32*(1-x)/(5*vr x^2)
def ur (x : ℝ) := 32*(4-3*x/2)/(5*vr x^3)

private theorem radial_limits (hx : x ∈ radial) :
    999/1000 ≤ vr x ∧ vr x ≤ 2501/1000 ∧ 0 < 4 - 3*x/2 := by
  delta vr
  obtain ⟨h,h'⟩ := hx
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem slope (hx : x ∈ radial) : 1 ≤ ur x ∧ ur x ≤ 27 := by
  have ⟨hl,hu,_⟩ := radial_limits hx
  have hv : 0 < vr x := by linarith
  rw [ur,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith [pow_le_pow_left₀ hv.le hu 3,hx.2]
  · linarith [pow_le_pow_left₀ (by norm_num) hl 3,hx.1]

private theorem slope_disk (hx : x ∈ radial) (hs : ‖s-x‖ ≤ 3/2000) : ‖K₁ s‖ ≤ ur x := by
  have hs' := near hx hs
  have e : K₁ x = ((1 - ur x : ℝ) : ℂ) := by simp [K₁,V,vr,ur]
  have he : ‖K₁ x‖ = ur x - 1 := by
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith [(slope hx).1])]
    ring
  linarith [norm_sub_norm_le (K₁ s) (K₁ x)]

private theorem near_K (hx : x ∈ radial) (hs : ‖s-x‖ ≤ 3/2000) :
    ‖Kc s - (kr x:ℂ)‖ ≤ 41/1000 := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Kc)
    (fun z hz => (has_Kc (disk hx (by rwa [← dist_eq_norm,← mem_closedBall] : ‖z-x‖ ≤ 3/2000)).1).differentiableAt)
    (C := 27) (fun z hz => by
      have h' : ‖z-x‖ ≤ 3/2000 := by rwa [← dist_eq_norm,← mem_closedBall]
      rw [(has_Kc (disk hx h').1).deriv]
      exact (slope_disk hx h').trans (slope hx).2) (convex_closedBall (x:ℂ) (3/2000))
    (mem_closedBall_self (by norm_num)) (by rwa [mem_closedBall,dist_eq_norm] : s ∈ _)
  rw [show Kc x = (kr x:ℂ) by simp [Kc,V,kr,vr]] at h
  linarith

private theorem ur_anti : AntitoneOn ur radial := by
  intro a ha b hb hab
  have hv : 0 < vr a := by linarith [(radial_limits ha).1]
  have hp := (radial_limits hb).2.2
  delta ur
  gcongr
  all_goals (try delta vr) ; linarith

private theorem has_kr (hx : x ∈ radial) : HasDerivAt kr (1 - ur x) x := by
  have h : 0 < vr x := by linarith [(radial_limits hx).1]
  have hv : HasDerivAt vr (0 + 3*1/2) x :=
    (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_id' x).const_mul 3).div_const 2)
  have hs := hasDerivAt_id' x
  refine (hs.add (((hs.const_sub 1).const_mul 32).fun_div ((hv.pow 2).const_mul 5)
    (show 5 * vr x ^ 2 ≠ 0 by positivity))).congr_deriv ?_
  delta ur
  simp only [Pi.pow_apply]
  field_simp
  delta vr
  ring

private theorem kr_anti : AntitoneOn kr radial :=
  antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun _ hx => (has_kr hx).continuousAt.continuousWithinAt)
    (fun _ hx => (has_kr (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun _ hx => by
      have h := interior_subset hx
      rw [(has_kr h).deriv]
      linarith [(slope h).1])

private theorem w_min {a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) : min (wr a) (wr b) ≤ wr x := by
  delta wr
  rcases le_total x (3/4) with he|he
  · exact min_le_of_left_le (by nlinarith)
  · exact min_le_of_right_le (by nlinarith)

private theorem w_disk (hx : x ∈ radial) (hs : ‖s-x‖ ≤ 3/2000) :
    wr x - 7/1000 ≤ ‖W s‖ := by
  have h₁ : ‖((9/2-6*x : ℝ):ℂ)‖ ≤ 451/100 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have h₂ : ‖W s - (wr x:ℂ)‖ ≤ 7/1000 := by
    rw [show W s - (wr x:ℂ) = ((9/2-6*x:ℝ):ℂ)*(s-x)-3*(s-x)^2 by
      delta W wr; push_cast; ring]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,norm_mul,norm_pow]
    norm_num
    push_cast at h₁
    nlinarith [mul_le_mul h₁ hs (norm_nonneg _) (by norm_num),
      pow_le_pow_left₀ (norm_nonneg _) hs 2]
  rw [norm_sub_rev] at h₂
  have h₃ := norm_sub_norm_le ((wr x):ℂ) (W s)
  rw [Complex.norm_real,Real.norm_eq_abs] at h₃
  linarith [le_abs_self (wr x)]

private theorem edges (i : Fin 64) :
    ((box i).lo:ℝ) ∈ radial ∧ ((box i).hi:ℝ) ∈ radial ∧ 1/64 ≤ ((box i).hi:ℝ) := by
  have hu : (i.val:ℝ) ≤ 63 := by exact_mod_cast (show i.val ≤ 63 by omega)
  have hl : 0 ≤ (i.val:ℝ) := by positivity
  simp only [box, radial, mem_Icc]
  push_cast
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩

theorem Cell.k_eq (p : Cell) : (p.k:ℝ) = kr p.lo + 41/1000 := by
  simp [k,K,v,kr,vr]

theorem Cell.l_eq (p : Cell) : (p.l:ℝ) = kr p.hi - 41/1000 := by
  simp [l,K,v,kr,vr]

theorem Cell.u_eq (p : Cell) : (p.u:ℝ) = ur p.lo := by
  simp [u,ur,v,vr]

theorem Cell.t_eq (p : Cell) : (p.t:ℝ) = 126 / vr ((p.lo:ℝ)-3/2000) ^ 4 := by
  simp [t,v,vr]

theorem Cell.j_eq (p : Cell) :
    (p.j:ℝ) = 32 * (min (wr p.lo) (wr p.hi) - 7/1000) / (5 * vr p.s ^ 3) := by
  simp [j,v,w,vr,wr]

/-- A rational certificate, valid at one point in the thickened band. -/
structure Encloses (p : Cell) (z : Space) : Prop where
  checked : p.Checked
  s_bound : ‖z.1‖ ≤ p.s
  y_bound : ‖z.2‖ ≤ p.z
  v_ne : V z.1 ≠ 0
  lower : 0 < (p.l:ℝ)
  k_re : (p.l:ℝ) ≤ (Kc z.1).re
  k_bound : ‖Kc z.1‖ ≤ p.k
  j_pos : 0 < (p.j:ℝ)
  j_bound : (p.j:ℝ) ≤ ‖J z.1‖
  k₁_bound : ‖K₁ z.1‖ ≤ p.u
  k₂_bound : ‖K₂ z.1‖ ≤ p.t

theorem enclose {p : Plane} (hp : p ∈ band) {z : Space}
    (hz : z ∈ closedBall (emb p) (3/2000)) : ∃ b : Cell, Encloses b z := by
  have hx : p.1 ∈ radial := ⟨by linarith [hp.1,abs_nonneg p.2],hp.2⟩
  rw [mem_closedBall,dist_eq_norm] at hz
  have hs : ‖z.1-p.1‖ ≤ 3/2000 := (norm_fst_le (z - emb p)).trans hz
  have hy : ‖z.2-p.2‖ ≤ 3/2000 := (norm_snd_le (z - emb p)).trans hz
  obtain ⟨i,hlo,hhi⟩ := cover _ hx
  let b := box i
  have ha : (b.lo:ℝ) ∈ radial := (edges i).1
  have hb : (b.hi:ℝ) ∈ radial := (edges i).2.1
  have hp₀ : 1/64 ≤ (b.hi:ℝ) := (edges i).2.2
  change (b.lo:ℝ) ≤ p.1 at hlo
  change p.1 ≤ (b.hi:ℝ) at hhi
  have h₀ : b.Checked := checked i
  have hl : 0 < (b.l:ℝ) := by exact_mod_cast h₀.1
  have hj : 0 < (b.j:ℝ) := by exact_mod_cast h₀.2.1
  have hk₁ := kr_anti ha hx hlo
  have hk₂ := kr_anti hx hb hhi
  have hk₀ : 0 ≤ kr p.1 := by linarith [b.l_eq]
  have hk := near_K hx hs
  have hd := disk hx hs
  have hv := hd.1
  have hva := norm_pos_iff.mpr hv
  refine ⟨b,h₀,?_,?_,hv,hl,?_,?_,hj,?_,?_,?_⟩
  · have h := (norm_sub_norm_le z.1 (p.1:ℂ)).trans hs
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    have hu : |p.1| ≤ (b.hi:ℝ) := abs_le.mpr ⟨by linarith [hx.1],hhi⟩
    simp only [Cell.s]
    push_cast
    linarith
  · have h := (norm_sub_norm_le z.2 (p.2:ℂ)).trans hy
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    simp only [Cell.z]
    push_cast
    linarith [hp.1]
  · have h := abs_le.mp ((Complex.abs_re_le_norm _).trans hk)
    rw [Complex.sub_re,Complex.ofReal_re] at h
    linarith [b.l_eq]
  · have h := (norm_sub_norm_le _ _).trans hk
    rw [Complex.norm_of_nonneg hk₀] at h
    linarith [b.k_eq]
  · have hvu : ‖V z.1‖ ≤ vr b.s := by
      simp only [vr,Cell.s]
      push_cast
      linarith [(v_bounds hx hs).2]
    have hvsp : 0 < vr b.s := hva.trans_le hvu
    have hw₁ := w_min hlo hhi
    have hw₂ := w_disk hx hs
    rw [b.j_eq,J_eq hv,norm_div,norm_mul,norm_mul,norm_pow]
    norm_num
    refine (div_le_div_of_nonneg_right (show _ ≤ 32*‖W z.1‖ by linarith) (by positivity)).trans ?_
    gcongr
  · rw [b.u_eq]
    exact (slope_disk hx hs).trans (ur_anti ha hx hlo)
  · rw [b.t_eq]
    have hvu : 0 < vr ((b.lo:ℝ)-3/2000) := by delta vr; linarith [ha.1]
    have hvl : vr ((b.lo:ℝ)-3/2000) ≤ ‖V z.1‖ := by
      delta vr
      linarith [(v_bounds hx hs).1]
    exact hd.2.1.trans (by gcongr)

/-- Bounds in terms of the actual norms, before rounding to a cell.
`M` and `D` majorize the inverse differential of X and its derivative.
`R`, `R₁`, and `R₂` majorize the square root of K and its derivatives. -/
def M (z : Space) : ℝ :=
  max (‖Kc z.1‖^2/‖J z.1‖)
    (‖Kc z.1‖ + ‖z.2‖*‖K₁ z.1‖*‖Kc z.1‖/‖J z.1‖)
def D (z : Space) : ℝ :=
  let k := ‖Kc z.1‖
  let u := ‖K₁ z.1‖
  let t := ‖K₂ z.1‖
  let j := ‖J z.1‖
  max (k/j*(2*u+‖z.1‖*t*k/j)) (u+u*k/j+‖z.2‖*((t*k+u^2)/j+‖z.1‖*u*k*t/j^2))

def R (z : Space) : ℝ := Real.sqrt ‖Kc z.1‖
def R₁ (z : Space) : ℝ := ‖K₁ z.1‖*(1/R z)/2
def R₂ (z : Space) : ℝ := ‖K₂ z.1‖*(1/R z)/2+‖K₁ z.1‖^2*(1/R z)/(4*‖Kc z.1‖)

/-- The majorants for the first two derivatives of the physical model
amplitude and the second derivative of the signed height. The arguments
`f`, `g`, `h` bound the first three jets of the polynomial G. -/
def C (z : Space) (f g : ℝ) := R z*g+R₁ z*f
def E (z : Space) (f g h : ℝ) := R z*h+2*R₁ z*g+R₂ z*f
def first (z : Space) (f g : ℝ) := C z f g * M z
def second (z : Space) (f g h : ℝ) := (E z f g h * M z + C z f g * D z) * M z
def height (z : Space) (f g h : ℝ) := 2*first z f g + ‖z.2‖/‖Kc z.1‖ * second z f g h

namespace Encloses
variable {b : Cell} {z : Space} (h : Encloses b z)
include h

theorem k_pos : 0 < ‖Kc z.1‖ :=
  h.lower.trans_le (h.k_re.trans (Complex.re_le_norm _))

theorem j_ne : J z.1 ≠ 0 := norm_pos_iff.mp (h.j_pos.trans_le h.j_bound)

theorem m_bound : M z ≤ b.m := by
  have hk := h.k_bound
  have hk' := (norm_nonneg _).trans hk
  have hj := h.j_bound
  have hj' := h.j_pos
  have hu := h.k₁_bound
  have hu' := (norm_nonneg _).trans hu
  have hy := h.y_bound
  have hy' := (norm_nonneg _).trans hy
  delta M Cell.m
  push_cast
  gcongr

theorem d_bound : D z ≤ b.d := by
  have hk := h.k_bound
  have hk' := (norm_nonneg _).trans hk
  have hj := h.j_bound
  have hj' := h.j_pos
  have hu := h.k₁_bound
  have hu' := (norm_nonneg _).trans hu
  have ht := h.k₂_bound
  have ht' := (norm_nonneg _).trans ht
  have hy := h.y_bound
  have hy' := (norm_nonneg _).trans hy
  have hs := h.s_bound
  have hs' := (norm_nonneg _).trans hs
  simp only [D,Cell.d]
  push_cast
  gcongr

theorem r_bound : R z ≤ b.r := by
  delta Cell.r R
  push_cast
  nlinarith [Real.sq_sqrt (norm_nonneg (Kc z.1)), h.k_bound,
    sq_nonneg (Real.sqrt ‖Kc z.1‖ - 2)]

theorem b_bound : 1/R z ≤ b.b := by
  have hl := h.lower
  have hp := h.k_pos
  have hk := h.k_re.trans (Complex.re_le_norm _)
  delta Cell.b R
  push_cast
  refine le_trans (b := 1/4+1/‖Kc z.1‖) ?_ (by gcongr)
  rw [← Real.sq_sqrt hp.le]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hr := Real.sqrt_pos.mpr hp
  field_simp
  nlinarith [sq_nonneg (Real.sqrt ‖Kc z.1‖ - 2)]

theorem r₁_bound : R₁ z ≤ b.r₁ := by
  have hu := h.k₁_bound
  have hu' := (norm_nonneg _).trans hu
  have hb := h.b_bound
  have hr : 0 ≤ R z := Real.sqrt_nonneg _
  delta R₁ Cell.r₁
  push_cast
  gcongr

theorem r₂_bound : R₂ z ≤ b.r₂ := by
  have hu := h.k₁_bound
  have hu' := (norm_nonneg _).trans hu
  have ht := h.k₂_bound
  have ht' := (norm_nonneg _).trans ht
  have hb := h.b_bound
  have hl := h.lower
  have hk := h.k_re.trans (Complex.re_le_norm _)
  have hb' := (show (0:ℝ) ≤ 1/R z from div_nonneg zero_le_one (Real.sqrt_nonneg _)).trans hb
  delta R₂ Cell.r₂
  push_cast
  have hr : 0 ≤ R z := Real.sqrt_nonneg _
  gcongr

theorem c_bound {f g : ℚ} (hf : 0 ≤ f) (hg : 0 ≤ g) : C z f g ≤ b.c f g := by
  have hr := h.r_bound
  have hu := h.r₁_bound
  delta C Cell.c
  push_cast
  gcongr

theorem e_bound {f g t : ℚ} (hf : 0 ≤ f) (hg : 0 ≤ g) (ht : 0 ≤ t) :
    E z f g t ≤ b.e f g t := by
  have hr := h.r_bound
  have hu := h.r₁_bound
  have hv := h.r₂_bound
  delta E Cell.e
  push_cast
  gcongr

theorem first_bound {f g : ℚ} (hf : 0 ≤ f) (hg : 0 ≤ g) : first z f g ≤ b.first f g := by
  have hc := h.c_bound hf hg
  have hc' := (show 0 ≤ C z f g by delta C R₁ R; positivity).trans hc
  have hm := h.m_bound
  have hm' : 0 ≤ M z := by delta M; positivity
  delta first Cell.first
  push_cast
  gcongr

theorem second_bound {f g t : ℚ} (hf : 0 ≤ f) (hg : 0 ≤ g) (ht : 0 ≤ t) :
    second z f g t ≤ b.second f g t := by
  have h1 := h.c_bound hf hg
  have h1' := (show 0 ≤ C z f g by delta C R₁ R; positivity).trans h1
  have h2 := h.e_bound hf hg ht
  have h2' := (show 0 ≤ E z f g t by delta E R₁ R₂ R; positivity).trans h2
  have hm := h.m_bound
  have hm' : 0 ≤ M z := by delta M; positivity
  have hm₀ := hm'.trans hm
  have hd := h.d_bound
  have hd' : 0 ≤ D z := by simp only [D]; positivity
  have hd₀ := hd'.trans hd
  delta second Cell.second
  push_cast
  gcongr

theorem height_bound {f g t : ℚ} (hf : 0 ≤ f) (hg : 0 ≤ g) (ht : 0 ≤ t) :
    height z f g t ≤ b.height f g t := by
  have h1 := h.first_bound hf hg
  have h2 := h.second_bound hf hg ht
  have hp : 0 ≤ second z f g t := by
    delta second E C R₁ R₂ R M
    simp only [D]
    positivity
  have hl := h.lower
  have hk := h.k_re.trans (Complex.re_le_norm _)
  have hy := h.y_bound
  have hy' := (norm_nonneg _).trans hy
  delta height Cell.height
  push_cast
  gcongr

end Encloses

/-- The scalar factors for the chart conversion. The larger three inputs
apply on complex balls, and the smaller inputs will be used at their real
centers for sharper control of the height Hessian. -/
theorem budgets {p : Plane} (hp : p ∈ band) {z : Space}
    (hz : z ∈ closedBall (emb p) (3/2000)) :
    V z.1 ≠ 0 ∧ 0 < (Kc z.1).re ∧ J z.1 ≠ 0 ∧
    R z * 6 ≤ 16 ∧ first z 6 14 ≤ 500 ∧ second z 6 14 500 ≤ 120000 ∧
    height z 6 14 500 ≤ 4000 ∧ height z (16/5) (11/2) 90 ≤ 900 := by
  obtain ⟨b,h⟩ := enclose hp hz
  obtain ⟨_,_,hr,hf,hs,ht,ht'⟩ := h.checked
  refine ⟨h.v_ne,h.lower.trans_le h.k_re,h.j_ne,?_,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right h.r_bound (by norm_num : (0:ℝ) ≤ 6)).trans
      (by exact_mod_cast hr)
  · exact_mod_cast (h.first_bound (f := 6) (g := 14) (by norm_num) (by norm_num)).trans
      (show (b.first 6 14:ℝ) ≤ 500 by exact_mod_cast hf)
  · exact_mod_cast (h.second_bound (f := 6) (g := 14) (t := 500)
      (by norm_num) (by norm_num) (by norm_num)).trans
      (show (b.second 6 14 500:ℝ) ≤ 120000 by exact_mod_cast hs)
  · exact_mod_cast (h.height_bound (f := 6) (g := 14) (t := 500)
      (by norm_num) (by norm_num) (by norm_num)).trans
      (show (b.height 6 14 500:ℝ) ≤ 4000 by exact_mod_cast ht)
  · have hu := (h.height_bound (f := 16/5) (g := 11/2) (t := 90)
      (by norm_num) (by norm_num) (by norm_num)).trans
      (show (b.height (16/5) (11/2) 90:ℝ) ≤ 900 by exact_mod_cast ht')
    push_cast at hu
    exact hu

end
end Submission.Lib.CliffordHessianBoxes
