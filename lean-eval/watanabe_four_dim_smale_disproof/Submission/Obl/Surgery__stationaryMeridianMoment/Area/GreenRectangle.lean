-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/GreenRectangle.lean.
-- Adapted from: here:o050
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.GridIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Green's formula for the two actual phase lifts on the closed square -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.GreenRectangle

open Set Filter Topology MeasureTheory TurnGrid TunnelAxes
open scoped unitInterval ContDiff
noncomputable section

abbrev Q := ℝ × ℝ
def box : Set Q := Icc (0,0) (1,1)
def dx : Q := (1,0)
def dy : Q := (0,1)

def directional (f : Q → ℝ) (v x : Q) : ℝ := fderiv ℝ f x v

def jacobian (a b : Q → ℝ) (x : Q) : ℝ :=
  directional a dx x * directional b dy x - directional a dy x * directional b dx x

private theorem partial_smooth {f : Q → ℝ} {x : Q} (h : ContDiffAt ℝ ∞ f x) (v : Q) :
    ContDiffAt ℝ ∞ (directional f v) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem partial_deriv {f : Q → ℝ} {x : Q} (h : ContDiffAt ℝ ∞ f x) (v : Q) :
    fderiv ℝ (directional f v) x = ((ContinuousLinearMap.apply ℝ ℝ) v).comp (fderiv ℝ (fderiv ℝ f) x) := by
  have h₁ := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  exact (((ContinuousLinearMap.apply ℝ ℝ) v).hasFDerivAt.comp x h₁.hasFDerivAt).fderiv

theorem jacobian_smooth {a b : Q → ℝ} {x : Q} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (jacobian a b) x :=
  ((partial_smooth ha dx).mul (partial_smooth hb dy)).sub
    ((partial_smooth ha dy).mul (partial_smooth hb dx))

private theorem divergence {a b : Q → ℝ} {x : Q} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    fderiv ℝ (fun y ↦ a y * directional b dy y) x dx +
    fderiv ℝ (fun y ↦ -(a y * directional b dx y)) x dy = jacobian a b x := by
  have h := (ha.differentiableAt (by simp)).hasFDerivAt
  have hb' (v : Q) := ((partial_smooth hb v).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (a * directional b dy) x dx + fderiv ℝ (-(a * directional b dx)) x dy = _
  rw [(h.mul (hb' dy)).fderiv,(h.mul (hb' dx)).neg.fderiv,partial_deriv hb dy,partial_deriv hb dx]
  simp only [add_apply,neg_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,smul_eq_mul,jacobian,directional]
  rw [hb.isSymmSndFDerivAt (by simp) dx dy]
  ring

theorem top_mem {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : ((1,t) : Q) ∈ box :=
  ⟨⟨zero_le_one,h.1⟩,⟨le_rfl,h.2⟩⟩

theorem area_top (a b : Q → ℝ) (ha : ∀ x ∈ box, ContDiffAt ℝ ∞ a x)
    (hb : ∀ x ∈ box, ContDiffAt ℝ ∞ b x)
    (hz : ∀ t : I, a (0,t) = 0 ∧ a (t,0) = 0 ∧ a (t,1) = 0) :
    (∫ x in box, jacobian a b x) = ∫ t in (0:ℝ)..1, a (1,t) * directional b dy (1,t) := by
  let f (x : Q) := a x * directional b dy x
  let g (x : Q) := -(a x * directional b dx x)
  have hf (x : Q) (hx : x ∈ box) : ContDiffAt ℝ ∞ f x := (ha _ hx).mul (partial_smooth (hb _ hx) dy)
  have hg (x : Q) (hx : x ∈ box) : ContDiffAt ℝ ∞ g x := ((ha _ hx).mul (partial_smooth (hb _ hx) dx)).neg
  have H (x : Q) (hx : x ∈ box) :
      fderiv ℝ f x dx + fderiv ℝ g x dy = jacobian a b x := divergence (ha x hx) (hb x hx)
  have hD {x : Q} (hx : x ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) : x ∈ box :=
    ⟨⟨hx.1.1.le,hx.2.1.le⟩,⟨hx.1.2.le,hx.2.2.le⟩⟩
  have hJ : ContinuousOn (jacobian a b) box :=
    fun x hx ↦ (jacobian_smooth (ha x hx) (hb x hx)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun x ↦ fderiv ℝ f x dx + fderiv ℝ g x dy) box :=
    hJ.congr H
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g (fderiv ℝ f) (fderiv ℝ g)
    (0,0) (1,1) (show ((0,0):Q) ≤ (1,1) from ⟨zero_le_one,zero_le_one⟩)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ ((hf x (hD hx)).differentiableAt (by simp)).hasFDerivAt)
    (fun x hx ↦ ((hg x (hD hx)).differentiableAt (by simp)).hasFDerivAt)
    (ContinuousOn.integrableOn_compact isCompact_Icc hc)
  change (∫ x in box, fderiv ℝ f x dx + fderiv ℝ g x dy) =
    (((∫ t in (0:ℝ)..1, g (t,1)) - ∫ t in (0:ℝ)..1, g (t,0)) + ∫ t in (0:ℝ)..1, f (1,t)) -
    ∫ t in (0:ℝ)..1, f (0,t) at h
  have zeroInt {k : ℝ → ℝ} (hk : ∀ t : I, k t = 0) : (∫ t in (0:ℝ)..1, k t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) (by
      rw [uIcc_of_le zero_le_one]; exact fun x hx ↦ hk ⟨x,hx⟩)]
    simp
  rw [setIntegral_congr_fun (show MeasurableSet box from isClosed_Icc.measurableSet) H,
    zeroInt (k := fun t ↦ g (t,1)) (fun t ↦ by simp [g,(hz t).2.2]),
    zeroInt (k := fun t ↦ g (t,0)) (fun t ↦ by simp [g,(hz t).2.1]),
    zeroInt (k := fun t ↦ f (0,t)) (fun t ↦ by simp [f,(hz t).1])] at h
  simpa [f] using h

/-- Green's formula with a top edge lifted to the integer grid. -/
theorem area_winding (a b : Q → ℝ) (ha : ∀ x ∈ box, ContDiffAt ℝ ∞ a x)
    (hb : ∀ x ∈ box, ContDiffAt ℝ ∞ b x) (hz : ∀ t : I, a (0,t) = 0 ∧ a (t,0) = 0 ∧ a (t,1) = 0)
    (P : Path TurnGrid.zero TurnGrid.zero) (hP : ∀ t : I, (P t).val = (a (1,t),b (1,t))) :
    (∫ x in box, jacobian a b x) = (winding P : ℝ) := by
  rw [area_top a b ha hb hz]
  apply GridIntegral.integral_eq_winding P (fun t ↦ a (1,t)) (fun t ↦ b (1,t)) (fun t ↦ directional b dy (1,t)) hP
  · exact fun t ht ↦ ((hb _ (top_mem ht)).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  · intro t ht
    exact ((hb _ (top_mem ⟨ht.1.le,ht.2.le⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (1:ℝ)).prodMk (hasDerivAt_id t))
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hv := (ha _ (top_mem ht)).mul (partial_smooth (hb _ (top_mem ht)) dy)
    exact (hv.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.GreenRectangle
