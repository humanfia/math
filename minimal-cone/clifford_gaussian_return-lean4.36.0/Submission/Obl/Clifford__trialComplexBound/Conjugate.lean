-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Conjugate.lean.
import Submission.Obl.Clifford__trialComplexBound.Radius
import Submission.Lib.CliffordLogSymbol

/-! ## Conjugating the strip jet by the new radius -/
open Real Filter Set
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Cylinder
open Submission.Lib.CliffordLogSymbol (latitude_change block_change strip_change)
open Submission.Lib.CliffordTriangle.Triangle (op)
open Submission.Lib.CliffordTrialChart (w K_pos w_pos)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open scoped ContDiff Topology
open Submission.Obl.Clifford__trialGrowth
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialComplexBound.RadialChart

theorem along_first {f : ℝ → ℝ} {p : Plane} (hf : DifferentiableAt ℝ f p.1) :
    dr (fun z => f z.1) p = deriv f p.1 ∧ dt (fun z => f z.1) p = 0 := by
  delta dr dt
  change fderiv ℝ (f ∘ Prod.fst : Plane → ℝ) p (1,0) = _ ∧ fderiv ℝ (f ∘ Prod.fst : Plane → ℝ) p (0,1) = _
  rw [(hf.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).fderiv]
  simp

theorem radial_jet {f : ℝ → ℝ} {p : Plane} (hf : AnalyticAt ℝ f p.1) :
    jet (fun z => f z.1) p = ⟨f p.1,deriv f p.1,0,deriv (deriv f) p.1,0,0⟩ := by
  have he : ∀ᶠ q : Plane in 𝓝 p, DifferentiableAt ℝ f q.1 := by
    filter_upwards [continuousAt_fst (p := p) hf.eventually_analyticAt] with q h
    exact h.differentiableAt
  have hr : dr (fun z => f z.1) =ᶠ[𝓝 p] fun q => deriv f q.1 :=
    he.mono (fun q h => (along_first (p := q) h).1)
  have ht : dt (fun z => f z.1) =ᶠ[𝓝 p] fun _ => 0 :=
    he.mono (fun q h => (along_first (p := q) h).2)
  obtain ⟨ha,hb⟩ := along_first (p := p) hf.deriv.differentiableAt
  rw [jet,hr.self_of_nhds,ht.self_of_nhds]
  unfold dr dt at *
  rw [hr.fderiv_eq,ht.fderiv_eq,ha,hb,fderiv_const_apply]
  simp

variable {s z : ℝ}

theorem pulled_jet {A : Function2} {f : ℝ → ℝ} (h : AnalyticAt ℝ f s)
    (ha : ContDiffAt ℝ ∞ A (f s,z)) :
    jet (fun q => A (f q.1,q.2)) (s,z) =
    composeR (deriv f s) (deriv (deriv f) s) (jet A (f s,z)) := by
  have hr : ContDiffAt ℝ ∞ (fun q : Plane => f q.1) (s,z) :=
    (h.contDiffAt).comp (f := Prod.fst) (s,z) contDiffAt_fst
  rw [jet_comp (z := (s,z)) (g := fun q => f q.1) (h := Prod.snd) ha hr contDiffAt_snd,
    radial_jet (p := (s,z)) h,jet_snd]
  simp only [composeR,composite,lin,quad,Jet.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_,?_⟩ <;> ring

theorem speed_jet (hp : (s,s*z) ∈ band) (p : Jet) :
    composeR (speed s) (speed s * deriv speed s)
      (composeR (deriv radius s) (deriv (deriv radius) s) p) =
    composeR (rate (radius s)) ((2-4*radius s)*rate (radius s)) p := by
  have hf : deriv radius s * speed s = rate (radius s) :=
    first (s := s) (q_pos (p := (s,s*z)) hp) (K_pos (p := (s,s*z)) hp) (w_pos (p := (s,s*z)) hp)
  have hg : speed s^2 * deriv (deriv radius) s + speed s * deriv speed s * deriv radius s =
      (2-4*radius s)*rate (radius s) := second (p := (s,s*z)) hp
  rw [← hg,← hf]
  simp only [composeR,Jet.mk.injEq]
  refine ⟨trivial,?_,trivial,?_,?_,trivial⟩ <;> ring

theorem change_raw {r x : ℝ} (h : x*(1-r) = r) (z : ℝ) (p : Jet) :
    Chart.raw (4-x) z (composeR (rate r) ((2-4*r)*rate r) p) = op 0 r z p := by
  rw [Chart.raw,latitude_change,block_change,strip_change (y := r),op]
  unfold rate radial driftR halfDeriv
  congr 1
  · ring
  · linear_combination -2*r*h
  · ring

theorem relation (hp : (s,s*z) ∈ band) (hs : s < 1) :
    Chart.Y (5/32) (3/2) s * (1-radius s) = radius s := by
  have hk : 0 < Submission.Lib.CliffordTrialChart.K s := K_pos (p := (s,s*z)) hp
  have hq : 0 < 1+3*s/2 := q_pos (p := (s,s*z)) hp
  have hw : 0 < 1-s := by linarith
  unfold Chart.Y Chart.q radius
  rw [show 1 + (3/2:ℝ)*s = 1+3*s/2 by ring]
  field_simp
  unfold Submission.Lib.CliffordTrialChart.K
  set Q := 1 + 3*s/2
  have hqQ : 0 < Q := hq
  field_simp
  ring

end Submission.Obl.Clifford__trialComplexBound.RadialChart
