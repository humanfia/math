import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.LinearTransport

open Set
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace Z] {a b : ℝ} {U : Set Z}

/-- Continuous dependence of linear transport on a family of coefficient paths. -/
theorem continuousOn_linearTransport_family (hab : a ≤ b)
    (A : Z → NavierStokes.ParametricODE.Coefficient a b E) (hA : ContinuousOn A U) :
    ContinuousOn (fun p : ℝ × Z × E => linearTransport hab (A p.2.1) p.1 p.2.2)
      (univ ×ˢ (U ×ˢ univ)) := by
  have hc : ContinuousOn (fun p : ℝ × Z × E => A p.2.1)
      (univ ×ˢ (U ×ˢ univ)) := by
    apply hA.comp (f := fun p : ℝ × Z × E => p.2.1)
      continuous_snd.fst.continuousOn
    exact fun p hp => hp.2.1
  have ht : ContinuousOn (fun p : ℝ × Z × E => p.1)
      (univ ×ˢ (U ×ˢ univ)) := continuous_fst.continuousOn
  have hv : ContinuousOn (fun p : ℝ × Z × E => p.2.2)
      (univ ×ˢ (U ×ˢ univ)) := continuous_snd.snd.continuousOn
  have hp : ContinuousOn (fun p : ℝ × Z × E => (A p.2.1, p.1, p.2.2))
      (univ ×ˢ (U ×ˢ univ)) :=
    hc.prodMk (ht.prodMk hv)
  exact Continuous.comp_continuousOn
    (g := fun p : NavierStokes.ParametricODE.Coefficient a b E × ℝ × E =>
      linearTransport hab p.1 p.2.1 p.2.2)
    (f := fun p : ℝ × Z × E => (A p.2.1, p.1, p.2.2))
    (continuous_linearTransport_apply (E := E) hab) hp

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
