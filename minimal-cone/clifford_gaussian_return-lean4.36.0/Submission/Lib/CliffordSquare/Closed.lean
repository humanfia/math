import Submission.Lib.CliffordSquare.Symbol

/-! # Cancelling the factor on the symmetry axis -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Cylinder hiding D
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSquare

/-- Equation for the amplitude b as a function of (r,x), x = z². -/
def closed (l r x : ℝ) (p : Jet) :=
  expand (radial l r) (driftR l r) (halfDeriv l r) 1 x p.y (2*p.a) p.b
    (4*p.c) p.d (p.b+2*x*p.e)

def even (f : Function2) (u : ℝ × ℝ) := f (u.1,u.2^2)

def Solves (l : ℝ) (f : Function2) :=
  ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ I, closed l r x (jet f (r,x)) = 0

def Regular (f : Function2) :=
  ∀ r : ℝ, 0 < r → ∀ x : ℝ, ContDiffAt ℝ ∞ f (r,x)

variable {f : ℝ × ℝ → ℝ} {l r z : ℝ}

theorem even_jet (hf : ContDiffAt ℝ ∞ f (r,z^2)) :
    let p := jet f (r,z^2)
    jet (even f) (r,z) = scaled 1 z p.y (2*p.a) p.b (4*p.c) p.d (p.b+2*z^2*p.e) := by
  have he : even f = fun u : ℝ × ℝ => f (u.1,u.2*u.2) := by
    delta even
    simp only [sq]
  rw [he]
  rw [sq] at hf
  dsimp only
  rw [jet_comp hf contDiffAt_fst (contDiffAt_snd.mul contDiffAt_snd),
    jet_prod contDiffAt_snd contDiffAt_snd,jet_fst,jet_snd]
  simp only [composite,lin,quad,Cylinder.prod,scaled,Jet.mk.injEq,← sq]
  constructor
  · ring
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem even_op (hf : ContDiffAt ℝ ∞ f (r,z^2)) (l : ℝ) :
    Triangle.op l r z (jet (even f) (r,z)) = -z * closed l r (z^2) (jet f (r,z^2)) := by
  rw [Triangle.op,even_jet hf,closed]
  have he := strip_expand (radial l r) (driftR l r) (halfDeriv l r) 1 z
    (jet f (r,z^2)).y (2*(jet f (r,z^2)).a) (jet f (r,z^2)).b
    (4*(jet f (r,z^2)).c) (jet f (r,z^2)).d
    ((jet f (r,z^2)).b+2*z^2*(jet f (r,z^2)).e) one_ne_zero
  simpa only [one_pow,one_mul,mul_one,rAxis,strip] using he

theorem d_smooth {x : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f x) (v : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem continuous_expand (k d j s : ℝ) {x : ℝ} {y v b u t z : ℝ → ℝ}
    (hy : ContinuousAt y x) (hv : ContinuousAt v x) (hb : ContinuousAt b x)
    (hu : ContinuousAt u x) (ht : ContinuousAt t x) (hz : ContinuousAt z x) :
    ContinuousAt (fun p => expand k d j s p (y p) (v p) (b p) (u p) (t p) (z p)) x := by
  have c (a : ℝ) : ContinuousAt (fun _ => a) x := continuousAt_const
  have X : ContinuousAt (fun x => x) x := continuousAt_id
  have W := hy.add (((c 4).mul X).mul hb)
  have A := hy.add (((c 2).mul X).mul hb)
  have L := ((c 1).sub ((c s).mul (hy.pow 2)))
  have G := (c 1).sub ((X.mul (c (s^2))).mul (hy.pow 4))
  have F := (c 1).add ((c s).mul (hy.pow 2))
  have J := (c 1).sub X
  have R := G.add (((c s).mul J).mul (W.pow 2))
  have E := (((c (k*s)).mul X).mul F).mul (hv.pow 2)
  have B := G.add (E.div_const 4)
  have M := F.mul (R.add (E.div_const 4))
  have U := L.sub ((((c (4*s)).mul X).mul hy).mul hb)
  have Z := (hy.mul L).add (((c 4).mul X).mul hb)
  have h₁ := M.mul ((((((c d).mul F).mul hv).div_const 2).sub
    (((c 6).mul L).mul A)).add (((c 2).mul hy).mul U))
  have h₂ := (((((c (k*s)).mul X).mul (F.pow 2)).mul (hv.pow 2)).div_const 4).mul
    (((c (-2)).mul Z).sub ((((c j).mul F).mul hv).div_const 2))
  have h₃ := (G.sub ((((c s).mul hy).mul J).mul W)).mul
    ((((c (4*s)).mul hy).mul (A.pow 2)).add (Z.mul U))
  have h₄ := ((((c k).mul F).mul R).div_const 4).mul
    ((F.mul hu).add (((c (2*s)).mul A).mul (hv.pow 2)))
  have h₅ := (((((c (k*s)).mul J).mul F).mul W).mul hv).mul
    ((F.mul (hv.add (((c 2).mul X).mul ht))).add
      ((((((c 4).mul X).mul (c s)).mul A).mul hv).mul hb))
  have h₆ := (((c 8).mul J).mul B).mul
    ((F.mul (((c 2).mul hb).add hz)).add
      (((((c 4).mul X).mul (c s)).mul A).mul (hb.pow 2)))
  exact ((h₄.sub h₅).add h₆).add ((h₁.add h₂).sub h₃)

theorem continuous_closed {x : ℝ} (hf : ContDiffAt ℝ ∞ f (r,x)) (l : ℝ) :
    ContinuousAt (fun y => closed l r y (jet f (r,y))) x := by
  have hr : ContDiffAt ℝ ∞ (dr f) (r,x) := d_smooth hf _
  have ht : ContDiffAt ℝ ∞ (dt f) (r,x) := d_smooth hf _
  have hrr : ContinuousAt (dr (dr f)) (r,x) := (d_smooth hr _).continuousAt
  have hrt : ContinuousAt (dt (dr f)) (r,x) := (d_smooth hr _).continuousAt
  have htr : ContinuousAt (dr (dt f)) (r,x) := (d_smooth ht _).continuousAt
  have htt : ContinuousAt (dt (dt f)) (r,x) := (d_smooth ht _).continuousAt
  have hc := hf.continuousAt
  have ha := hr.continuousAt
  have hb := ht.continuousAt
  simp only [closed,jet]
  apply continuous_expand <;> fun_prop

theorem solves_iff (hf : Regular f) :
    Solves l f ↔ ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
      Triangle.op l r z (jet (even f) (r,z)) = 0 := by
  constructor
  · intro hs r z hr hr' hz
    have hx : z^2 ∈ I := ⟨sq_nonneg _,by nlinarith [abs_le.mp hz]⟩
    rw [even_op (hf r hr _),hs r hr hr' _ hx,mul_zero]
  intro hs r hr hr' x hx
  have he (y : ℝ) (hy : 0 < y) (hy' : y ≤ 1) : closed l r y (jet f (r,y)) = 0 := by
    have hz : |√y| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr hy'
    have hh := hs r (√y) hr hr' hz
    rw [even_op (hf r hr _),Real.sq_sqrt hy.le] at hh
    exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne')
  rcases hx.1.eq_or_lt with h0|hp
  · subst x
    have hc := (continuous_closed (hf r hr 0) l).continuousWithinAt (s := Ioi (0 : ℝ))
    refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with y hy hy'
    exact (he y hy hy'.le).symm
  exact he x hp hx.2

end Submission.Lib.CliffordSquare
