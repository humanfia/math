-- Adapted from o074 x0200 f902264, Weight.lean and Glue.lean
import Submission.Lib.CliffordJetWindow
import Submission.Lib.CliffordFixed
import Submission.Obl.Clifford__trialWeight.RootK

/-! # A zeroth-order test for the normalization factor -/
open Set Filter Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordEllipse.Ellipse (Plane Space emb restrict)
open Submission.Lib.CliffordTrialChart (Model K w X range_band K_pos w_pos weight cover)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordStripDrive (speedSq Amplitude)
open Submission.Lib.CliffordStripSeed (raw)
open Submission.Lib.CliffordFixed (U G)
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt dr_smooth dt_smooth)
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrial (JBound)
open Submission.Lib.CliffordThinTrial (collar)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Root

def WeightTest : Prop := ∀ a : Function2, Model U a →
  (∀ p ∈ collar, ContDiffAt ℝ ∞ (fun q => raw a (0,q)) p) ∧
  (∀ p ∈ interior band, 0 < 1 + (X p).1 * a (X p)^2 ∧
    ContDiffAt ℝ ∞ (weight a) p ∧ JBound 8 20 27000 (weight a) p)

variable {a : ℝ × ℝ → ℝ} {x p : Plane}

def area (a : Function2) (p : Plane) : ℝ :=
  (w p.1 * (1 + (X p).1 * a (X p)^2))^2 * speedSq 0 a (X p)

structure Test (Q : Space → ℂ) : Prop where
  size : ∀ p ∈ interior band, |G p| ≤ 10
  actual : ∀ a, Model U a → ∀ p ∈ interior band, Q (emb p) = ↑(area a p)
  estimate : ∀ p ∈ interior band, ∀ z ∈ closedBall (emb p) (3/10000),
    ContDiffAt ℂ ∞ Q z ∧ 3/10 ≤ (Q z).re

theorem projection_smooth (h : Amplitude a) (hu : 0 < 1+x.1*a x^2) :
    ContDiffAt ℝ ∞ (fun p => (project a p).r) x ∧
    ContDiffAt ℝ ∞ (fun p => (project a p).t) x ∧
    ContDiffAt ℝ ∞ (fun p => (project a p).Q) x := by
  have ha := h.1.contDiffAt (x := x)
  have hd := contDiffAt_const (c := (1:ℝ)) |>.add (contDiffAt_fst.mul (ha.pow 2))
  exact ⟨(contDiffAt_snd.mul (ha.pow 2)).div hd hu.ne',
    ((contDiffAt_const.mul contDiffAt_fst).mul ha).div hd hu.ne',contDiffAt_const.div hd hu.ne'⟩

set_option maxHeartbeats 1000000 in
theorem smooth_raw (h : Amplitude a) (hu : 0 < 1+x.1*a x^2) (hv : 0 < speedSq 0 a x) :
    ContDiffAt ℝ ∞ (fun q => raw a (0,q)) x := by
  have ha := h.1
  have hT : ContDiff ℝ ∞ (T a) := contDiff_snd.mul ha
  have hD : ContDiff ℝ ∞ (D a) :=
    contDiff_snd.mul (contDiff_const.sub (contDiff_fst.mul (ha.pow 2)))
  obtain ⟨hr,ht,hq⟩ := projection_smooth h hu
  have hg := (dr_smooth hT).contDiffAt (x := x)
  have hk := (dt_smooth hT).contDiffAt (x := x)
  have nr : ContDiffAt ℝ ∞ (fun p => (normal a p).r) x := hg.neg.sub (hk.mul hr)
  have nt : ContDiffAt ℝ ∞ (fun p => (normal a p).t) x := contDiffAt_const.sub (hk.mul ht)
  have nq : ContDiffAt ℝ ∞ (fun p => (normal a p).Q) x := hk.neg.mul hq
  have H := (nt.smul (((hT.fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)).contDiffAt (x := x))).add
    (nq.smul (((hD.fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)).contDiffAt (x := x)))
  have c (u v : Plane) := (H.clm_apply (contDiffAt_const (c := u))).clm_apply
    (contDiffAt_const (c := v))
  have rr : ContDiffAt ℝ ∞ (fun p => (curv a p).rr) x := c (1,0) (1,0)
  have rq : ContDiffAt ℝ ∞ (fun p => (curv a p).rq) x := (c (1,0) (0,1)).add (c (0,1) (1,0))
  have qq : ContDiffAt ℝ ∞ (fun p => (curv a p).qq) x := c (0,1) (0,1)
  have hn : ContDiffAt ℝ ∞ (speedSq 0 a) x := by
    delta speedSq
    dsimp only [Coeff.pair,Coeff.ax,data,bias]
    clear ha
    fun_prop
  have hs : ContDiffAt ℝ ∞ (scalar 0 a) x := by
    delta scalar op action lap alongX alongV
    dsimp only [Curv.val,Coeff.diff,Coeff.pair,Coeff.ax,Coeff.shift,bias,extra,drift,data]
    fun_prop
  exact hs.div ((hn.sqrt hv.ne').pow 3) (pow_ne_zero _ (Real.sqrt_pos.mpr hv).ne')

variable {Q : Space → ℂ}

theorem Test.geom (h : Test Q) (ha : Model U a) (hp : p ∈ interior band) :
    0 < 1 + (X p).1*a (X p)^2 := by
  have hb := interior_subset hp
  have he : (X p).1*a (X p)^2 = p.1 * G p^2 := by
    rw [ha.value p hb,mul_pow,Real.sq_sqrt (K_pos hb).le]
    change p.1 / K p.1 * (K p.1 * G p^2) = _
    rw [← mul_assoc,div_mul_cancel₀ _ (K_pos hb).ne']
  rw [he]
  have hs := (range_band hb).1
  have hu := pow_le_pow_left₀ (abs_nonneg _) (h.size p hp) 2
  rw [sq_abs] at hu
  generalize G p = g at hu ⊢
  linarith only [hu,mul_le_mul_of_nonneg_right hs (sq_nonneg g)]

theorem Test.area_pos (h : Test Q) (ha : Model U a) (hp : p ∈ interior band) :
    0 < area a p := by
  have hq := (h.estimate p hp _ (mem_closedBall_self (by norm_num))).2
  rw [h.actual a ha p hp, Complex.ofReal_re] at hq
  linarith

theorem Test.speed_pos (h : Test Q) (ha : Model U a) (hp : p ∈ interior band) :
    0 < speedSq 0 a (X p) :=
  pos_of_mul_pos_right (h.area_pos ha hp) (sq_nonneg _)

theorem Test.ratio_eq (h : Test Q) (ha : Model U a) (hp : p ∈ interior band) :
    weight a p = restrict (ratio H Q) p := by
  have hb := interior_subset hp
  have hw := w_pos hb
  have hm := h.geom ha hp
  change _ = (root (H (emb p)) / root (Q (emb p))^3).re
  rw [H_real,h.actual a ha p hp,of_real (K_pos hb),of_real (h.area_pos ha hp),
    ← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_re]
  delta area weight
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_pos hw hm).le]

theorem Test.sufficient (h : Test Q) : WeightTest := by
  intro a ha
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := cover hx
    exact smooth_raw ha.amplitude (h.geom ha hp) (h.speed_pos ha hp)
  · intro p hp
    have hg : Good H Q p := by
      intro z hz
      obtain ⟨hd,hh,hu⟩ := H_bound (interior_subset hp) hz
      obtain ⟨hs,hq⟩ := h.estimate p hp z hz
      exact ⟨hd,hs,hh,hu,hq⟩
    refine ⟨h.geom ha hp,hg.jets ?_⟩
    filter_upwards [isOpen_interior.mem_nhds hp] with y hy
    exact h.ratio_eq ha hy

end Submission.Obl.Clifford__trialWeight.Root
