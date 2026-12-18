-- Adapted from o074 x0200 f902264, Polynomial.lean
import Submission.Obl.Clifford__trialWeight.Area

/-! # Reducing the weight estimates to positivity of a complex polynomial -/
open Set Metric
open scoped ContDiff
open Submission.Lib.CliffordEllipse.Ellipse (Plane Space emb tube cosh_lower)
open Submission.Lib.CliffordTrialChart (Model X range_band K_pos)
open Submission.Lib.CliffordJetTransport (band gauge_band)
open Submission.Lib.CliffordFixed (U G)
open Submission.Obl.Clifford__trialGrowth.Repair (fixed_smooth)
open Submission.Lib.CliffordAngular.Angular (dr dt)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Root

structure Extension (P : Space → ℂ) : Prop where
  smooth : ContDiff ℂ ∞ P
  agrees : ∀ s y : ℝ, P (s,y) = ↑(G (s,y))
  small : ∀ p ∈ tube (7/20), ‖P p‖ ≤ 10

def areaC (P : Space → ℂ) (p : Space) :=
  Qpoly p.1 p.2 (P p) (fderiv ℂ P p (1,0)) (fderiv ℂ P p (0,1))

def Lower (P : Space → ℂ) := ∀ p ∈ interior band,
  ∀ z ∈ closedBall (emb p) (3/10000), 3/10 ≤ (areaC P z).re

variable {P : Space → ℂ} {p : Plane}

theorem Extension.match_real (h : Extension P) (p : Plane) :
    P (emb p) = ↑(G p) := h.agrees p.1 p.2

theorem Extension.size (h : Extension P) (hp : p ∈ band) : |G p| ≤ 10 := by
  have hb : emb p ∈ tube (7/20) := (gauge_band hp).trans
    ((show (1:ℝ)+26/100000 ≤ 1+(7/20)^2/2 by norm_num).trans (cosh_lower (by norm_num)))
  have hh := h.small _ hb
  rwa [h.match_real,Complex.norm_real,Real.norm_eq_abs] at hh

theorem Extension.match_deriv (h : Extension P) (p u : Plane) :
    fderiv ℂ P (emb p) (emb u) = ↑(fderiv ℝ G p u) := by
  have h₁ := (((h.smooth.differentiable (by simp) (emb p)).hasFDerivAt.restrictScalars ℝ).comp
    p emb.hasFDerivAt)
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp p
    (fixed_smooth.2.1.differentiable (by simp) p).hasFDerivAt
  have he : P ∘ emb = Complex.ofRealCLM ∘ G := funext h.match_real
  rw [he] at h₁
  exact DFunLike.congr_fun (h₁.unique h₂) u

theorem Extension.area_smooth (h : Extension P) : ContDiff ℂ ∞ (areaC P) := by
  have hd := h.smooth.fderiv_right (m := ∞) (by simp)
  have hx := hd.clm_apply (contDiff_const (c := ((1,0):Space)))
  have hy := hd.clm_apply (contDiff_const (c := ((0,1):Space)))
  have hs := h.smooth
  delta areaC Qpoly
  fun_prop

theorem Extension.geom (h : Extension P) {a} (ha : Model U a) (hp : p ∈ band) :
    0 < 1 + (X p).1 * a (X p)^2 := by
  have e := h.size hp
  have hk := K_pos hp
  rw [ha.value p hp,mul_pow,Real.sq_sqrt hk.le]
  change 0 < 1+p.1 / _ * (_ * G p^2)
  rw [← mul_assoc,div_mul_cancel₀ _ hk.ne']
  generalize G p = t at e ⊢
  have hm := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at hm
  linarith only [hm,mul_le_mul_of_nonneg_right (range_band hp).1 (sq_nonneg t)]

theorem cast_Qpoly (s y g gx gy : ℝ) :
    (Qpoly s y g gx gy:ℝ) = Qpoly (s:ℂ) y g gx gy := by
  delta Qpoly
  push_cast
  rfl

theorem Extension.actual (h : Extension P) {a} (ha : Model U a) (hp : p ∈ interior band) :
    areaC P (emb p) = ↑(area a p) := by
  have e₁ : ((1,0):Space) = emb (1,0) := by
    change ((1,0):Space) = ((↑(1:ℝ):ℂ),(↑(0:ℝ):ℂ))
    norm_num
  have e₂ : ((0,1):Space) = emb (0,1) := by
    change ((0,1):Space) = ((↑(0:ℝ):ℂ),(↑(1:ℝ):ℂ))
    norm_num
  rw [area_eq ha hp (h.geom ha (interior_subset hp)),cast_Qpoly,areaC,h.match_real,
    e₁,e₂,h.match_deriv,h.match_deriv]
  rfl

theorem Extension.weight (h : Extension P) (hl : Lower P) : WeightTest := by
  apply Test.sufficient (Q := areaC P)
  exact ⟨fun _ hp => h.size (interior_subset hp),fun _ ha _ hp => h.actual ha hp,
    fun p hp z hz => ⟨h.area_smooth.contDiffAt,hl p hp z hz⟩⟩

end Submission.Obl.Clifford__trialWeight.Root
