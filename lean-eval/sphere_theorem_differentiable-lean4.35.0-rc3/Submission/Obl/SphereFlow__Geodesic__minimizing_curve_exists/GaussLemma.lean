import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.SprayVariation
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.GeodesicEnergy
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.EnergyVariation

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Gauss' lemma for the exponential map constructed from a local coordinate spray. -/
theorem eventually_gauss
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hΓsymm : ∀ z ∈ U, ∀ a b, Γ z a b = Γ z b a)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    (f : E × E → E × E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (q : E) (hq : q ∈ U) (heq : f =ᶠ[𝓝 (q, 0)] spray Γ) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ w : E,
      g (exponential f hf hc q v) (StaticFlow.flow f hf hc 1 (q, v)).2
        (fderiv ℝ (exponential f hf hc q) v w) = g q v w := by
  have hgd (z : E) (hz : z ∈ U) : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hnear := (eventually_geodesic f hf hc q heq (hU.mem_nhds hq)).and
    (eventually_local_spray f hf hc q heq)
  obtain ⟨V, hVsub, hVopen, hV0⟩ := mem_nhds_iff.mp hnear
  have henergy (z : E) (hz : z ∈ V) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      g (StaticFlow.flow f hf hc s (q, z)).1 (StaticFlow.flow f hf hc s (q, z)).2
        (StaticFlow.flow f hf hc s (q, z)).2 = g q z z := by
    have h := CoordinateEnergy.energy_eq_initial (P := fun r => StaticFlow.flow f hf hc r (q, z))
      hgd hcompat zero_le_one (fun r hr => ((hVsub hz).1 r hr).2)
      (fun r hr => ((hVsub hz).1 r hr).1) hs
    simpa only [StaticFlow.initial] using h
  filter_upwards [hVopen.mem_nhds hV0] with v hv
  intro w
  let P : ℝ → E × E := fun r => StaticFlow.flow f hf hc r (q, v)
  let J : ℝ → E × E := fun r => StaticFlow.jacobian f hf hc (q, v) r (0, w)
  have hpos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (P s).1 ∈ U :=
    ((hVsub hv).1 s hs).1
  have hvariation (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      fderiv ℝ g (P s).1 (J s).1 (P s).2 (P s).2 +
        g (P s).1 (J s).2 (P s).2 + g (P s).1 (P s).2 (J s).2 = 2 * g q v w := by
    have he : (fun z => g (StaticFlow.flow f hf hc s (q, z)).1
        (StaticFlow.flow f hf hc s (q, z)).2 (StaticFlow.flow f hf hc s (q, z)).2)
        =ᶠ[𝓝 v] fun z => g q z z := by
      filter_upwards [hVopen.mem_nhds hv] with z hz
      exact henergy z hz s hs
    have hl := velocity_label_hasFDerivAt f hf hc q v hs
    have h := CoordinateEnergy.differentiate_energy (g q) (fderiv ℝ g (P s).1)
      ((ContinuousLinearMap.fst ℝ E E).comp
        ((StaticFlow.jacobian f hf hc (q, v) s).comp (ContinuousLinearMap.inr ℝ E E)))
      ((ContinuousLinearMap.snd ℝ E E).comp
        ((StaticFlow.jacobian f hf hc (q, v) s).comp (ContinuousLinearMap.inr ℝ E E)))
      (hgd (P s).1 (hpos s hs)).hasFDerivAt hl.fst hl.snd he w
    change fderiv ℝ g (P s).1 (J s).1 (P s).2 (P s).2 +
      g (P s).1 (J s).2 (P s).2 + g (P s).1 (P s).2 (J s).2 = g q w v + g q v w at h
    rw [hsymm q hq w v] at h
    linarith
  have hgauss := CoordinateEnergy.gauss_of_energy_variation (P := P) (J := J)
    (c := g q v w) zero_le_one (fun s hs => hgd (P s).1 (hpos s hs))
    (fun s hs => hsymm (P s).1 (hpos s hs))
    (fun s hs => hΓsymm (P s).1 (hpos s hs))
    (fun s hs => hcompat (P s).1 (hpos s hs))
    (fun s hs => ((hVsub hv).1 s hs).2)
    (fun s hs => position_variation_hasDerivWithinAt f hf hc q v w hs ((hVsub hv).2 s hs))
    hvariation (by simp [J, StaticFlow.jacobian_initial])
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have hl := (velocity_label_hasFDerivAt f hf hc q v
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).fst
  have hfd : fderiv ℝ (exponential f hf hc q) v w = (J 1).1 :=
    congrArg (fun L : E →L[ℝ] E => L w) hl.fderiv
  rw [hfd]
  simpa only [one_mul, P, exponential] using hgauss

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
