import Submission.Obl.Clifford__gaussianFirstBarrier.Diagonal
import Submission.Obl.Clifford__gaussianFirstBarrier.Symbol

/-! ## The derivative and diffusion tests at a diagonal peak -/
open Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripContact (first diffusion)
open Submission.Lib.CliffordStripCommute (dr_at dt_at swap)
open Submission.Lib.CliffordStripVariation (line jet_line jet_const)
open Submission.Lib.CliffordTriangle.Cylinder (jet_prod jet_fst jet_snd)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian

variable {V A : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {σ s c r q : ℝ}

theorem smooth_dx (h : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (dx V) :=
  contDiff_iff_contDiffAt.mpr fun _ => (dr_at h.contDiffAt).add (dt_at h.contDiffAt)

theorem read_dx (h : ContDiff ℝ ∞ V) (p : ℝ × ℝ) :
    (read (dx V) p).a = (read V p).u ∧ (read (dx V) p).u = (read V p).i ∧
    (read (dx V) p).v = (read V p).j := by
  have h₁ := (dr_at (h.contDiffAt (x := p))).differentiableAt (by simp)
  have h₂ := (dt_at (h.contDiffAt (x := p))).differentiableAt (by simp)
  have h₃ : dr (dx V) p = dr (dr V) p + dr (dt V) p := by
    rw [show dx V = dr V + dt V from rfl,dr,fderiv_add h₁ h₂]; rfl
  have h₄ : dt (dx V) p = dt (dr V) p + dt (dt V) p := by
    rw [show dx V = dr V + dt V from rfl,dt,fderiv_add h₁ h₂]; rfl
  refine ⟨rfl,?_,?_⟩ <;>
    simp only [read,grid,jet,h₃,h₄,swap h.contDiffAt] <;> ring

def price (σ c z : ℝ) := -κ c-σ*μ c*z
def delta (r c : ℝ) := 6.4*(r-c)

def contact (W H : Grid) (σ c s r q : ℝ) : Grid :=
  let k := price σ c W.a
  ⟨σ*(H.a+κ c*W.a)+μ c/2*W.a^2-3.2*(r-c)^2+1e-12*s*q,
   σ*(H.u-k*W.u)-delta r c+1e-12*s,σ*(H.v-k*W.v)-delta r c-1e-12*s,
   σ*(H.i-k*W.i)+μ c*W.u^2-6.4,σ*(H.j-k*W.j)+μ c*W.u*W.v-6.4,
   σ*(H.h-k*W.h)+μ c*W.v^2-6.4⟩

def disp (c : ℝ) : Function2 := (fun _ => -c) + (1:ℝ) • Prod.fst

theorem test_read (ha : Amplitude V) (hσ : σ^2 = 1) (c s : ℝ) (p : ℝ × ℝ) :
    read (tested V σ c s) p = contact (read V p) (read (dx V) p) σ c s p.1 p.2 := by
  let f := dx V + κ c • V
  let g : Function2 := ((fun _ => 0) + σ • f) + (μ c/2) • (fun p => V p * V p)
  let h := g + (-3.2:ℝ) • (fun p => disp c p * disp c p)
  have e : tested V σ c s = h + (1e-12*s) • Prod.snd := by
    funext y
    simp only [h,g,f,disp,tested,trial,prize,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hu := ha.1.contDiffAt (x := p)
  have hz : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => (0:ℝ)) p := contDiffAt_const
  have ha' := (smooth_dx ha.1).contDiffAt (x := p)
  have hb : ContDiffAt ℝ ∞ f p := ha'.add (contDiffAt_const.smul hu)
  have hd : ContDiffAt ℝ ∞ (disp c) p := contDiffAt_const.add (contDiffAt_const.smul contDiffAt_fst)
  have hbase : ContDiffAt ℝ ∞ ((fun _ => 0) + σ • f) p := hz.add (contDiffAt_const.smul hb)
  have hg : ContDiffAt ℝ ∞ g p :=
    (hz.add (contDiffAt_const.smul hb)).add (contDiffAt_const.smul (hu.mul hu))
  have hh : ContDiffAt ℝ ∞ h p := hg.add (contDiffAt_const.smul (hd.mul hd))
  unfold read
  rw [e,jet_line hh contDiffAt_snd,jet_snd]
  unfold h
  rw [jet_line hg (hd.mul hd),jet_prod hd hd]
  unfold g disp
  rw [jet_line hbase (hu.mul hu),jet_prod hu hu,
    jet_line hz hb,show f = dx V + κ c • V from rfl,jet_line ha' hu,jet_const,jet_line contDiffAt_const contDiffAt_fst,jet_const,jet_fst]
  simp only [grid,contact,price,delta,line,Submission.Lib.CliffordTriangle.Cylinder.prod,Grid.mk.injEq]
  refine ⟨by ring,?_,?_,?_,?_,?_⟩
  all_goals ring_nf; rw [hσ]; ring

structure MaxTest (r q : ℝ) (a z : Grid) : Prop where
  xu : x r q = 0 ∨ z.u = 0
  yv : y r q = 0 ∨ z.v = 0
  u : z.u ≤ 0
  v : z.v ≤ 0
  second : form r q a z.i z.j z.h ≤ 0

theorem at_max {U : Function2} (h : ContDiffAt ℝ ∞ U (r,q))
    (ha : Margins (1/100) A) (hp : (r,q) ∈ domain)
    (hr : r < 1) (hm : IsLocalMaxOn U domain (r,q)) :
    MaxTest r q (read A (r,q)) (read U (r,q)) := by
  have hx : (read U (r,q)).u ≤ 0 := by
    have h' := first (u := 1) (v := 1) hp h hm
      ⟨fun he => (hr.ne he).elim,fun _ => by norm_num,fun _ => by norm_num⟩
    simpa only [read,grid,jet,one_mul] using h'
  have hy : (read U (r,q)).v ≤ 0 := by
    have h' := first (u := 1) (v := -1) hp h hm
      ⟨fun he => (hr.ne he).elim,fun _ => by norm_num,fun _ => by norm_num⟩
    simpa only [read,grid,jet,one_mul,neg_one_mul,sub_eq_add_neg] using h'
  refine ⟨?_,?_,hx,hy,?_⟩
  · apply or_iff_not_imp_left.mpr; intro hh
    apply le_antisymm hx
    have h' := first (u := -1) (v := -1) hp h hm
      ⟨fun _ => by norm_num,fun _ => by norm_num,fun he => by
        change q = -r at he; exfalso; apply ‹x r q ≠ 0›; rw [x,he]; ring⟩
    change 0 ≤ dr U (r,q) + dt U (r,q)
    linarith
  · apply or_iff_not_imp_left.mpr; intro hh
    apply le_antisymm hy
    have h' := first (u := -1) (v := 1) hp h hm
      ⟨fun _ => by norm_num,fun he => by
        change q = r at he; exfalso; apply ‹y r q ≠ 0›; rw [y,he]; ring,fun _ => by norm_num⟩
    change 0 ≤ dr U (r,q) - dt U (r,q)
    linarith
  · unfold read
    rw [← transform]
    exact diffusion le_rfl ha hp h hm

theorem Summit.test (h : Summit V (r,q) σ s c) (hV : Amplitude V) (ha : Margins (1/100) A) :
    MaxTest r q (read A (r,q)) (contact (read V (r,q)) (read (dx V) (r,q)) σ c s r q) := by
  have hσ : σ^2 = 1 := by rw [← sq_abs,h.sign,one_pow]
  have hu : ContDiff ℝ ∞ (tested V σ c s) :=
    (smooth_trial hV σ c).add (contDiff_const.mul contDiff_snd)
  have hh := at_max hu.contDiffAt ha h.mem (h.radius.2.trans (by norm_num)) h.localMax
  rwa [test_read hV hσ] at hh

theorem MaxTest.estimate {W H a : Grid} (hp : (r,q) ∈ domain) (hD : 0.0199 ≤ D r q a)
    (h : MaxTest r q a (contact W H σ c s r q)) :
    let k := price σ c W.a
    σ*form r q a (H.i-k*W.i) (H.j-k*W.j) (H.h-k*W.h) ≤
      6.4*form r q a 1 1 1 - μ c*4*0.0199*(1-r)^2*(x r q*W.u^2+y r q*W.v^2) := by
  have he := mul_le_mul_of_nonneg_left (coercive hp hD W.u W.v)
    (show 0 ≤ μ c by unfold μ; split <;> norm_num)
  have hm := h.second
  dsimp only [contact,form] at hm he ⊢
  linarith only [hm,he]

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
