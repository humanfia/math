import Submission.Lib.CliffordPrescribedPath
import Submission.Lib.CliffordRound
import Submission.Obl.Clifford__localGraphStep.Ball
import Submission.Obl.Clifford__localGraphStep.Sphere
import Submission.Obl.Clifford__roundTube
import Submission.Obl.Clifford__roundDescent
import Submission.Obl.Clifford__prescribedRoundOperator

/-! # Relative openness of the solvable path parameters at a fixed scale

The tube chart and the descent of sphere fields are those of the unforced
continuation (o029, o030). Only the lifted operator depends on the
prescription. The sphere solver of o021 applies to any regular operator
without an edge kernel.
-/

open Filter Set Submission.Lib.CliffordRound Submission.Lib.CliffordGauge
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph (Scalar SmoothOdd)
open Submission.Lib.CliffordPrescribedPath
open Submission.Obl.Clifford__localGraphStep
open scoped Topology
set_option autoImplicit false
namespace Submission.Obl.Clifford__prescribedLocalStep

theorem openness (f : Scalar) (t : ℝ) (H : Profile) (hf : SmoothOdd f)
    (hH : Admissible H) (htH : Transverse H) (hF : Forced f t H) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop, ∀ (k : ℕ) (e : ℝ), Allowed N k e →
      ∀ s ∈ Icc (0 : ℝ) e, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ V : Profile, InBall H δ V →
        OnPath f t H (scale k) (θ*s) (1-θ) (H + e • V) →
        Clear f t H δ (scale k) e (θ*s) (1-θ) V →
        ∀ᶠ r in 𝓝 θ, r ∈ Icc (0 : ℝ) 1 → Reach f t H δ (scale k) e s r := by
  filter_upwards [Submission.Clifford.roundTube H hH htH] with δ hδ
  obtain ⟨J,hJ⟩ := hδ
  filter_upwards [Submission.Clifford.prescribedRoundOperator f t H δ J hf hH htH hF hJ]
    with N hop
  intro k e hA s hs θ hθ V hv hz hclear
  have hk : 2 ≤ k := hA.2.1
  obtain ⟨⟨c,hc,hext⟩,hedge⟩ := Submission.Clifford.roundDescent H δ J hH htH hJ k hk
  obtain ⟨Q,hQ,hker,hpath⟩ := hop k e hA s hs θ hθ V hv hz
  have hinj : ∀ v : Fn k, Edge v → ¬ ∀ p ∈ shell k, linear Q 0 0 v p = 0 := by
    intro v hvedge hnull
    obtain ⟨W,d,hd,hw,hbd,htrace⟩ := hedge v hvedge
    exact hker v hvedge hnull W d hd hw htrace (hclear.2 W hw hbd)
  have hscale : Tendsto (fun a : ℝ => a / c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_right
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).div_const c
  have hsmall := hscale.eventually (ball_perturb hv hclear.1)
  obtain ⟨a,ha,hmargin,htransfer,hsol⟩ :=
    (eventually_mem_nhdsWithin.and (hsmall.and (hpath.and (solve_round hk hQ hinj)))).exists
  have hpos : 0 < a := ha
  refine Metric.eventually_nhds_iff.mpr ⟨a*a, mul_pos hpos hpos, ?_⟩
  intro r hr _
  let b := (r - θ) / a
  have hb : |b| ≤ a := by
    rw [Real.dist_eq] at hr
    rw [show b = _ from rfl, abs_div, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr hr.le
  have her : θ + a*b = r := by
    rw [show a*b = r - θ from mul_div_cancel₀ _ hpos.ne']
    ring
  obtain ⟨u,hu,hzero⟩ := hsol b hb
  obtain ⟨W,hw,htrace⟩ := hext u hu
  have hw' := hmargin W hw
  refine ⟨V + (a/c) • W,hw',?_⟩
  rw [← her]
  apply htransfer b hb u hu hzero _ hw'
  intro p hp
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,htrace p hp,← mul_assoc,div_mul_cancel₀ _ hc.ne']

end Submission.Obl.Clifford__prescribedLocalStep
