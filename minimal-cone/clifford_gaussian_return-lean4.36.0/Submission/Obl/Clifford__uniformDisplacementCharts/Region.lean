import Submission.Obl.Clifford__uniformDisplacementCharts.Jets
import Submission.Obl.Clifford__stripUniformJets.Scale

/-! Uniform control on the physical part of the lifted zero set. -/
open CliffordGaussianReturn Filter Set Metric
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordStationary Submission.Lib.CliffordGraph
open Submission.Lib.CliffordDisplacement (cylinder shift)
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__uniformDisplacementCharts

open Submission.Obl.Clifford__stripUniformJets (Sol)
open Submission.Obl.Clifford__stripUniformJets.Sol (annulus)
open Submission.Obl.Clifford__stripUniformJets.Graph (mass_sm)

open Submission.Obl.Clifford__continueProfile (uniform)

variable {p : Point}

theorem annulus_ne (hp : p ∈ annulus) : p ≠ 0 := by
  rintro rfl
  have h := Sol.positive hp
  simp [mass,dot] at h

theorem annulus_rad (hp : p ∈ annulus) : rad p ∈ Icc (1/2:ℝ) 2 := by
  rw [rad_eq hp.2]
  exact ⟨(Real.le_sqrt (by norm_num) (Sol.positive hp).le).mpr (by linarith [hp.1.1]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [hp.1.2]⟩⟩

theorem annulus_norm (hp : p ∈ annulus) : ‖p‖ ≤ 5 := by
  have hm : dot p.1 p.1 + p.2 ≤ 2 := hp.1.2
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_of_nonneg hp.2]
  exact ⟨by nlinarith [norm_sq_le p.1,hp.2],by linarith [dot_nonneg p.1]⟩

theorem unit_mem {o : Point} (hs : 0 ≤ o.2) (hm : mass o = 1) : o ∈ annulus :=
  ⟨by rw [hm]; norm_num, hs⟩

theorem near_unit :
    ∃ b : ℝ, 0 < b ∧ ∀ o : Point, 0 ≤ o.2 → mass o = 1 →
      ∀ y : Point, 0 ≤ y.2 → ‖y-o‖ ≤ b → y ∈ annulus := by
  let S := annulus ∩ {x | mass x = 1}
  have hS : IsCompact S := Sol.compact.inter_right
    (isClosed_eq mass_sm.continuous continuous_const)
  have h : ∀ᶠ w : Point in 𝓝 0, ∀ o ∈ S, mass (o+w) ∈ Icc (1/2 : ℝ) 2 := by
    apply uniform hS
    intro o ho
    have he : mass (o + 0) = 1 := by rw [add_zero]; exact ho.2
    exact ((mass_sm.continuous.comp (continuous_snd.add continuous_fst)).tendsto
      ((0 : Point),o)).eventually (eventually_mem_set.mpr
        (Icc_mem_nhds (by change 1 / 2 < mass (o+0); rw [he]; norm_num)
          (by change mass (o+0) < 2; rw [he]; norm_num)))
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨b/2,by positivity,fun o hs hm y hy hyo => ⟨?_,hy⟩⟩
  have h' := hb' (y := y-o) (by rw [dist_zero_right]; linarith) o ⟨unit_mem hs hm,hm⟩
  rwa [add_sub_cancel] at h'

def region (H : Profile) (e : Point) (d : ℝ) :=
  {x : Point | (x ∈ annulus ∧ H x = 0) ∧ d ≤ |fderiv ℝ H x e|}

theorem region_compact {H : Profile} (hs : ∀ x ∈ annulus, ContDiffAt ℝ ∞ H x)
    (e : Point) (d : ℝ) : IsCompact (region H e d) := by
  have hc : IsClosed {x ∈ annulus | H x = 0} := Sol.compact.isClosed.isClosed_eq
    (fun x hx => (hs x hx).continuousAt.continuousWithinAt) continuousOn_const
  exact Sol.compact.of_isClosed_subset
    (hc.isClosed_le continuousOn_const (fun x hx =>
      (((deriv_smooth (hs x hx.1)).continuousAt.clm_apply
        (continuousAt_const (y := e))).abs).continuousWithinAt))
    (fun _ hx => hx.1.1)

set_option maxHeartbeats 500000 in
/-- The only invocation of the derivative hypothesis for g is at the
coordinates of a zero, which belong to its own domain by represent. -/
theorem profile_jets (B : ℝ) :
    ∃ C : ℝ, ∀ g : Scalar, SmoothOdd g →
      (∀ z ∈ domain g, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j g z‖ ≤ B) →
      ∀ p ∈ annulus, profile g p = 0 → Jets 3 C (profile g) p := by
  let a (z : Point × ℝ) := L z.1.1 / rad z.1 + rad z.1 * z.2
  have ha (z : Point × ℝ) (hz : z ∈ annulus ×ˢ closedBall 0 B) : ContDiffAt ℝ ∞ a z := by
    have hn := annulus_ne hz.1
    have hr := (rad_smooth hn).comp z (contDiffAt_fst (F := ℝ))
    exact (ContDiffAt.div (f := fun z : Point × ℝ => L z.1.1)
      (by unfold L A Submission.Lib.CliffordGraph.B; fun_prop) hr (rad_pos hn).ne').add
      (hr.mul contDiffAt_snd)
  obtain ⟨D,hD⟩ := Jets.fixed 3 Sol.compact (f := coord) (fun _ h => coord_smooth (annulus_ne h))
  obtain ⟨E,hE⟩ := Jets.fixed 3 Sol.compact (f := id) (fun _ _ => contDiffAt_id)
  obtain ⟨F,hF⟩ := Jets.fixed 3 (Sol.compact.prod (isCompact_closedBall 0 B)) ha
  refine ⟨cost 3 F (max E (cost 3 B D)),fun g hg hb p hp hz => ?_⟩
  have h : Jets 3 B g (coord p) :=
    ⟨hg.1.contDiffAt,hb _ (represent hp.2 (annulus_ne hp) hz).1⟩
  exact Jets.comp (f := fun x => (x,g (coord x)))
    (hF (p,g (coord p)) ⟨hp, by simpa [mem_closedBall] using h.value⟩)
    ((hE p hp).pair (h.comp (hD p hp)))

end Submission.Obl.Clifford__uniformDisplacementCharts
