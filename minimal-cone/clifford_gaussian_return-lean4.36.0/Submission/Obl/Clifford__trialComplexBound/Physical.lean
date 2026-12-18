-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Physical.lean.
import Submission.Obl.Clifford__trialComplexBound.Conjugate
import Submission.Obl.Clifford__trialComplexBound.Cleared

/-! ## The physical numerator on a positive open substrip -/
open Real Filter Set
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Cylinder
open Submission.Lib.CliffordTriangle.Triangle (op shape)
open Submission.Lib.CliffordTrialChart (X Model K_pos w_pos numerator w pull)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordLaurent.Candidate (polynomial)
open Submission.Lib.CliffordStripModel.Scalar (formula shape_regular)
open scoped ContDiff Topology
open Submission.Obl.Clifford__trialGrowth
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialComplexBound.RadialChart
open ExtensionBound (adjusted triangle jet_triangle)

variable {s z : ℝ} {u a : Function2}

theorem jet_algebra (v z Q k i : ℝ) (hv : 0 < v) (hk : 0 < k) (J : Jet) :
    let t := 2*v^2*(1-v^2)*(Q/k)
    let t' := 2*(1-2*v^2)*(Q/k)+2*v^2*(1-v^2)*(i/k^2)
    composeR t (t*t')
      (Submission.Lib.CliffordTriangle.Cylinder.prod ⟨v,1/(2*v),0,-1/(4*v^3),0,0⟩ (adjusted z J)) =
      Chart.lift v (v^2) z (1-v^2) Q k i J := by
  simp only [composeR,Submission.Lib.CliffordTriangle.Cylinder.prod,adjusted,Chart.lift,Jet.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

def modelHeight (F : Function2) (p : Plane) := rootCoord p * triangle F p

theorem height_jet {F : Function2} (hf : ContDiff ℝ ∞ F) (hp : (s,s*z) ∈ band) (hs : 0 < s) :
    composeR (speed s) (speed s * deriv speed s) (jet (modelHeight F) (s,z)) =
      Chart.logJet (3/2) s z (jet F (s,z^2)) := by
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℝ, 0 < v ∧ s = v^2 :=
    ⟨√s,sqrt_pos.mpr hs,(sq_sqrt hs.le).symm⟩
  have hr : ContDiffAt ℝ ∞ rootCoord (v^2,z) := contDiffAt_fst.sqrt hs.ne'
  have ht : ContDiff ℝ ∞ (triangle F) := hf.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))
  have hk : 0 < w (v^2) := w_pos (p := (v^2,v^2*z)) hp
  unfold modelHeight
  rw [jet_prod hr ht.contDiffAt,jet_root hv,jet_triangle hf,speed_deriv hk,Chart.logJet,
    Real.sqrt_sq hv.le,← w_eq]
  exact jet_algebra _ _ _ _ _ hv hk _

theorem mapped (s z : ℝ) : X (s,s*z) = (radius s,radius s*z) := by
  simp only [X,radius,Prod.mk.injEq]
  exact ⟨trivial,by ring⟩

theorem height_formula (ha : Model u a) (hp : (s,s*z) ∈ interior band) (hs : 0 < s) :
    (fun p : Plane => shape a (radius p.1,p.2)) =ᶠ[𝓝 (s,z)] modelHeight (pull u) := by
  have hc : ContinuousAt (fun p : Plane => (p.1,p.1*p.2)) (s,z) := by fun_prop
  filter_upwards [hc (mem_interior_iff_mem_nhds.mp hp),continuousAt_fst (p := (s,z))
    (Ioi_mem_nhds hs)] with ⟨s,z⟩ h hpos
  change (s,s*z) ∈ band at h
  have hk : 0 < Submission.Lib.CliffordTrialChart.K s := K_pos (p := (s,s*z)) h
  have hval := ha.value _ h
  rw [mapped] at hval
  change 0 < s at hpos
  change √(radius s) * a (radius s,radius s*z) = √s * u (s,s^2*z^2)
  rw [hval,← mul_assoc,← Real.sqrt_mul (show 0 ≤ radius s from div_nonneg hpos.le hk.le)]
  dsimp only [radius]
  rw [div_mul_cancel₀ _ hk.ne',
    mul_pow]

theorem transported (hu : ContDiff ℝ ∞ u) (ha : Model u a) (hp : (s,s*z) ∈ interior band)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    Chart.raw (4-Chart.Y (5/32) (3/2) s) z (Chart.logJet (3/2) s z (jet (pull u) (s,z^2))) =
      op 0 (radius s) z (jet (shape a) (radius s,z)) := by
  have h := interior_subset hp
  have hk : 0 < Submission.Lib.CliffordTrialChart.K s := K_pos (p := (s,s*z)) h
  have hr : 0 < radius s := div_pos hs.1 hk
  have hf : ContDiff ℝ ∞ (pull u) :=
    hu.comp (contDiff_fst.prodMk ((contDiff_fst.pow 2).mul contDiff_snd))
  have hg : AnalyticAt ℝ radius s := analytic (p := (s,s*z)) h
  have e := jet_congr (height_formula ha hp hs.1)
  rw [pulled_jet hg (shape_regular ha.amplitude.1 hr z)] at e
  rw [← height_jet hf h hs.1,← e,speed_jet h,change_raw (relation h hs.2)]

theorem physical (hu : ContDiff ℝ ∞ u) (ha : Model u a) (hp : (s,s*z) ∈ interior band)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    numerator a (s,s*z) = -z * polynomial s (z^2) (jet (pull u) (s,z^2)) := by
  have h := interior_subset hp
  have hk : 0 < Submission.Lib.CliffordTrialChart.K s := K_pos (p := (s,s*z)) h
  have hr : 0 < radius s := div_pos hs.1 hk
  have e : -(Chart.K (3/2) s)^3 *
      Chart.raw (4-Chart.Y (5/32) (3/2) s) z (Chart.logJet (3/2) s z (jet (pull u) (s,z^2))) =
      z*√s * polynomial s (z^2) (jet (pull u) (s,z^2)) :=
    Chart.identity _ _ _ _ _ (by norm_num) ⟨hs.1.le,hs.2⟩
  rw [transported hu ha hp hs,formula 0 hr ha.amplitude.1,← w_eq] at e
  have he : √(radius s) = √s / √(Submission.Lib.CliffordTrialChart.K s) :=
    Real.sqrt_div hs.1.le _
  rw [he] at e
  unfold numerator
  rw [mapped]
  dsimp only
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr hs.1).ne'
  linear_combination -e

end Submission.Obl.Clifford__trialComplexBound.RadialChart
