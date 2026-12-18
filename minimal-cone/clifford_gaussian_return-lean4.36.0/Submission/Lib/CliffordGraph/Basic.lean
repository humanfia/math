import Submission.Lib.CliffordStationary

/-! # Block-difference graphs on the normalized section

Write q for the sum of the squared lengths of the two blocks and L for
their difference. On the section q + t² + s = 1, prescribe L = -g(q,t).
The coordinate t may turn along the level. The two-dimensional domain
keeps both degenerate orbits and the time-zero boundary. -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordStationary
open Submission.Lib.CliffordPolynomial (jacobi)
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGraph

def A (x : X) := x 0 ^ 2 + x 1 ^ 2
def B (x : X) := x 2 ^ 2 + x 3 ^ 2
def q (x : X) := A x + B x
def L (x : X) := A x - B x

theorem dot_q (x : X) : dot x x = q x + x 4 ^ 2 := by
  delta dot q A B
  simp [Fin.sum_univ_succ]
  ring

theorem A_nonneg (x : X) : 0 ≤ A x := by delta A; positivity
theorem B_nonneg (x : X) : 0 ≤ B x := by delta B; positivity
theorem q_nonneg (x : X) : 0 ≤ q x := add_nonneg (A_nonneg _) (B_nonneg _)

def rad (p : Point) := Real.sqrt (Real.sqrt (mass p ^ 2 + expNegInvGlue (-p.2)))

theorem inside_pos {p : Point} (hp : p ≠ 0) : 0 < mass p ^ 2 + expNegInvGlue (-p.2) := by
  rcases le_or_gt 0 p.2 with hs|hs
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (mass_pos hs hp)) (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (expNegInvGlue.pos_of_pos (neg_pos.mpr hs))

theorem rad_pos {p : Point} (hp : p ≠ 0) : 0 < rad p :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (inside_pos hp))

theorem rad_smooth {p : Point} (hp : p ≠ 0) : ContDiffAt ℝ ∞ rad p := by
  have hd : ContDiffAt ℝ ∞ (fun q : Point => expNegInvGlue (-q.2)) p :=
    expNegInvGlue.contDiff.contDiffAt.comp p (by fun_prop)
  exact (((mass_smooth p).pow 2).add hd).sqrt (inside_pos hp).ne' |>.sqrt
    (Real.sqrt_pos.mpr (inside_pos hp)).ne'

theorem rad_eq {p : Point} (hs : 0 ≤ p.2) : rad p = Real.sqrt (mass p) := by
  delta rad
  rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hs),add_zero,
    Real.sqrt_sq (show 0 ≤ mass p from add_nonneg (dot_nonneg _) hs)]

theorem rad_sq {p : Point} (hs : 0 ≤ p.2) : rad p ^ 2 = q p.1 + p.1 4 ^ 2 + p.2 := by
  rw [rad_eq hs,Real.sq_sqrt (show 0 ≤ mass p from add_nonneg (dot_nonneg _) hs)]
  delta mass
  rw [dot_q]

abbrev Base := ℝ × ℝ
abbrev Scalar := Base → ℝ

def coord (p : Point) : Base := (q p.1 / rad p^2,p.1 4 / rad p)
def vary (k : Scalar) (p : Point) := rad p * k (coord p)
def profile (g : Scalar) (p : Point) := L p.1 / rad p + vary g p

def domain (g : Scalar) := {z : Base | |g z| ≤ z.1 ∧ z.1 + z.2^2 ≤ 1}
def core (g : Scalar) := {z : Base | |g z| < z.1 ∧ z.1 + z.2^2 < 1}
def chart (g : Scalar) (z : Base) : Point :=
  (![Real.sqrt ((z.1-g z)/2), 0, Real.sqrt ((z.1+g z)/2), 0,z.2],1-(z.1+z.2^2))

def turn (z : Base) := (z.1,-z.2)

structure Shape (g : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ g
  odd : ∀ z : Base, g (turn z) = - g z
  center : fderiv ℝ g (0,0) (0,1) ≠ 0
  pole : ∀ t : ℝ, t^2 ≤ 1 → t ≠ 0 → g (0,t) ≠ 0
  side : ∀ z ∈ domain g, 0 < z.1 → |g z| = z.1 →
    2*z.2*g z + fderiv ℝ g z (-2*z.2*z.1,z.1) ≠ 0

def Equation (g : Scalar) := ∀ z ∈ domain g, equation 0 (profile g) (chart g z) = 0

/-- Restrictions of smooth signed ambient test fields encode the
regularity required at the collapsed orbits. -/
def Trace (g k : Scalar) := ∃ V : Profile, Variation V ∧ ∀ z ∈ domain g, k z = V (chart g z)

/-- Only the interior graph Jacobi equation is required of a trace. -/
def Spectral (g : Scalar) := ∀ k : Scalar, Trace g k →
  (∀ z ∈ core g, jacobi (profile g) (vary k) (chart g z) = 0) → ∀ z ∈ domain g, k z = 0

variable {g k : Scalar} {p : Point} {z : Base} {H V : Profile}

theorem q_scale (x : X) (a : ℝ) : q (a • x) = a^2 * q x := by
  delta q A B
  simp only [Pi.smul_apply,smul_eq_mul]; ring

theorem L_scale (x : X) (a : ℝ) : L (a • x) = a^2 * L x := by
  delta L A B
  simp only [Pi.smul_apply,smul_eq_mul]; ring

theorem coord_smooth (hp : p ≠ 0) : ContDiffAt ℝ ∞ coord p := by
  have hn := (rad_pos hp).ne'
  have hr := rad_smooth hp
  refine ContDiffAt.prodMk (ContDiffAt.div ?_ (hr.pow 2) (pow_ne_zero 2 hn))
    (ContDiffAt.div ?_ hr hn)
  · delta q A B
    fun_prop
  · fun_prop

theorem vary_smooth (hp : p ≠ 0) (hk : ContDiffAt ℝ ∞ k (coord p)) :
    ContDiffAt ℝ ∞ (vary k) p := (rad_smooth hp).mul (hk.comp p (coord_smooth hp))

theorem profile_smooth (hp : p ≠ 0) (hg : ContDiff ℝ ∞ g) :
    ContDiffAt ℝ ∞ (profile g) p := by
  refine ContDiffAt.add (ContDiffAt.div ?_ (rad_smooth hp) (rad_pos hp).ne')
    (vary_smooth hp hg.contDiffAt)
  delta L A B
  fun_prop

theorem rad_rescale (x : X) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) :
    rad (a • x,a^2*s) = a * rad (x,s) := by
  rw [rad_eq (p := (a • x,a^2*s)) (mul_nonneg (sq_nonneg a) hs),
    rad_eq (p := (x,s)) hs, show mass (a • x,a^2*s) = a^2 * mass (x,s)
      from mass_move trivial a (x,s),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]

theorem coord_scale (x : X) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) :
    coord (a • x,a^2*s) = coord (x,s) := by
  delta coord
  rw [rad_rescale x hs ha,mul_pow,q_scale,mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]
  simp only [Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha.ne']

theorem profile_variation (hg : Shape g) : Variation (profile g) := by
  refine ⟨fun p hp => (profile_smooth hp hg.smooth).contDiffWithinAt,?_,?_,?_⟩
  · intro x s hs a ha
    delta profile vary
    rw [coord_scale x hs ha,rad_rescale x hs ha,L_scale,pow_two,mul_assoc a a,
      mul_div_mul_left _ _ ha.ne']
    ring
  · intro x y s hs hx
    have hA : A x = A y := hx.1
    have hB : B x = B y := hx.2.1
    have hr : rad (x,s) = rad (y,s) := by
      delta rad mass
      simp only [dot_q,q,hx.2.2,hA,hB]
    simp only [profile,vary,coord,L,q,hr,hA,hB,hx.2.2]
  · intro x s hs
    have ha : A (swap x) = B x := rfl
    have hb : B (swap x) = A x := rfl
    have ht : swap x 4 = -x 4 := rfl
    have hr : rad (swap x,s) = rad (x,s) := by
      delta rad mass
      simp only [dot_q,q,ha,hb,ht,neg_sq,add_comm (B x) (A x)]
    have hc : coord (swap x,s) = turn (coord (x,s)) := by
      simp only [coord,turn,q,ha,hb,hr,ht,neg_div,add_comm (B x) (A x)]
    rw [profile,profile,vary,vary,hc,hg.odd,hr]
    simp only [L,ha,hb]
    ring

theorem chart_q (hz : z ∈ domain g) :
    q (chart g z).1 = z.1 ∧ L (chart g z).1 = -g z := by
  obtain ⟨hl,hr⟩ := abs_le.mp hz.1
  have h₁ : A (chart g z).1 = (z.1-g z)/2 := by
    change (√((z.1-g z)/2))^2 + (0:ℝ)^2 = _
    rw [Real.sq_sqrt (by linarith)]; ring
  have h₂ : B (chart g z).1 = (z.1+g z)/2 := by
    change (√((z.1+g z)/2))^2 + (0:ℝ)^2 = _
    rw [Real.sq_sqrt (by linarith)]; ring
  rw [q,L,h₁,h₂]
  constructor <;> ring

theorem chart_mass (hz : z ∈ domain g) : mass (chart g z) = 1 := by
  delta mass
  rw [dot_q,(chart_q hz).1]
  exact add_sub_cancel _ _

theorem chart_nonneg (hz : z ∈ domain g) : 0 ≤ (chart g z).2 := sub_nonneg.mpr hz.2

theorem chart_ne (hz : z ∈ domain g) : chart g z ≠ 0 := by
  intro h
  have he := chart_mass hz
  rw [h] at he
  have h0 : mass 0 = 0 := by delta mass dot; simp
  exact zero_ne_one (h0.symm.trans he)

theorem norm_rad (hs : 0 ≤ p.2) (hm : mass p = 1) : rad p = 1 := by rw [rad_eq hs,hm,Real.sqrt_one]

theorem chart_coord (hz : z ∈ domain g) : coord (chart g z) = z := by
  rw [coord,norm_rad (chart_nonneg hz) (chart_mass hz),(chart_q hz).1,one_pow,div_one,div_one]
  rfl

theorem chart_zero (hz : z ∈ domain g) : profile g (chart g z) = 0 := by
  rw [profile,vary,chart_coord hz,norm_rad (chart_nonneg hz) (chart_mass hz),
    (chart_q hz).2,div_one,one_mul,neg_add_cancel]

theorem chart_turn (hg : Shape g) (z : Base) :
    chart g (turn z) = (swap (chart g z).1,(chart g z).2) := by
  rw [chart,hg.odd,chart]
  apply Prod.ext
  · delta turn swap
    ext i
    fin_cases i <;> simp [sub_eq_add_neg]
  · simp [turn]

theorem core_domain (hz : z ∈ core g) : z ∈ domain g := ⟨hz.1.le,hz.2.le⟩

theorem chart_cont (hg : Shape g) : Continuous (chart g) := by
  have hc := hg.smooth.continuous
  have h₁ := ((continuous_fst.sub hc).div_const (2:ℝ)).sqrt
  have h₂ := ((continuous_fst.add hc).div_const (2:ℝ)).sqrt
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    fin_cases i <;> first | exact h₁ | exact h₂ | exact continuous_const | exact continuous_snd
  · fun_prop

theorem chart_smooth (hg : Shape g) (hz : z ∈ core g) : ContDiffAt ℝ ∞ (chart g) z := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hz.1
  have hc := hg.smooth.contDiffAt (x := z)
  have h₁ := ((contDiffAt_fst.sub hc).div_const (2:ℝ)).sqrt
    (show (z.1 - g z)/2 ≠ 0 by linarith)
  have h₂ := ((contDiffAt_fst.add hc).div_const (2:ℝ)).sqrt
    (show (z.1 + g z)/2 ≠ 0 by linarith)
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> first | exact h₁ | exact h₂ | exact contDiffAt_const | exact contDiffAt_snd
  · fun_prop

theorem represent (hs : 0 ≤ p.2) (hp : p ≠ 0) (hz : profile g p = 0) :
    coord p ∈ domain g ∧ ∃ S : Symm, S.sign = 1 ∧ move S (rad p) (chart g (coord p)) = p := by
  have hr := rad_pos hp
  have hsq := sq_pos_of_pos hr
  have hq : rad p ^ 2 * (coord p).1 = q p.1 := mul_div_cancel₀ _ hsq.ne'
  have ht : rad p * (coord p).2 = p.1 4 := mul_div_cancel₀ _ hr.ne'
  have hl : rad p ^ 2 * -g (coord p) = L p.1 := by
    rw [profile,vary] at hz
    field_simp at hz
    linear_combination -hz
  have he : rad p^2 * (1-((coord p).1+(coord p).2^2)) = p.2 := by
    rw [mul_sub,mul_one,mul_add,hq,← mul_pow,ht,rad_sq hs]
    ring
  have hd : coord p ∈ domain g := by
    constructor
    · rw [← abs_neg,← mul_le_mul_iff_right₀ hsq,← abs_of_pos hsq,← abs_mul,hl,
        abs_of_pos hsq,hq,abs_le]
      delta L q
      constructor <;> linarith [A_nonneg p.1,B_nonneg p.1]
    · apply sub_nonneg.mp
      exact nonneg_of_mul_nonneg_right (he.symm ▸ hs) hsq
  let y := rad p • (chart g (coord p)).1
  have h₁ : q y = q p.1 := by rw [show y = _ from rfl,q_scale,(chart_q hd).1,hq]
  have h₂ : L y = L p.1 := by rw [show y = _ from rfl,L_scale,(chart_q hd).2,hl]
  have hb : sameBlocks y p.1 := by
    delta q L at h₁ h₂
    exact ⟨show A y = A p.1 by linarith,show B y = B p.1 by linarith,ht⟩
  obtain ⟨S,hS,hsign⟩ := blocks_mirror hb
  refine ⟨hd,S,hsign,Prod.ext ?_ he⟩
  change rad p • S.L (chart g (coord p)).1 = p.1
  rw [← map_smul]
  exact hS

theorem field_repr (hv : Variation V) (hs : 0 ≤ p.2) (hp : p ≠ 0) (hz : profile g p = 0) :
    V p = vary (V ∘ chart g) p := by
  obtain ⟨hd,S,hS,he⟩ := represent hs hp hz
  have ha := chart_nonneg hd
  conv => lhs; rw [← he]
  rw [move_apply,hv.2.1 _ _ ha _ (rad_pos hp),S.action V hv _ _ ha,hS,one_mul]
  rfl

theorem nonflat (hg : Shape g) : ∃ x : X, slice (profile g) x = 0 ∧ x 4 ≠ 0 := by
  have hz : g (1/2,0) = 0 := by
    have hh := hg.odd (1/2,0)
    simp [turn] at hh
    linarith
  have hc : Continuous (fun t : ℝ => |g (1/2,t)|) :=
    (hg.smooth.continuous.comp (continuous_const.prodMk continuous_id)).abs
  have hc' : Continuous (fun t : ℝ => 1/2+t^2) := by fun_prop
  have h₁ := hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds
    (show |g (1/2,0)| < 1/2 by rw [hz,abs_zero]; norm_num))
  have h₂ := hc'.continuousAt (x := 0) |>.eventually
    (gt_mem_nhds (show 1/2+(0:ℝ)^2 < 1 by norm_num))
  obtain ⟨t,⟨ht,ht'⟩,htp⟩ :=
    (((h₁.and h₂).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  let p := chart g (1/2,t)
  have hs : 0 < p.2 := sub_pos.mpr ht'
  let a := (Real.sqrt p.2)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  have he : a^2*p.2 = 1 := by
    dsimp only [a]
    rw [inv_pow,Real.sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']
  have hh := (profile_variation hg).2.1 p.1 p.2 hs.le a ha
  have hp : profile g p = 0 := chart_zero (z := (1/2,t)) ⟨ht.le,ht'.le⟩
  rw [he,hp,mul_zero] at hh
  exact ⟨a • p.1,hh,mul_ne_zero ha.ne' htp.ne'⟩
