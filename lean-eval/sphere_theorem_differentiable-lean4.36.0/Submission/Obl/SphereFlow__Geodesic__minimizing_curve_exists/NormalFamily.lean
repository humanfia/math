import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.NormalNeighborhood
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.JointExponential
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.UniformGauss
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.FiberInverse

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Every point has a common neighborhood lying in normal charts centered at every
sufficiently nearby point. -/
theorem exists_normal_family
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hΓsymm : ∀ z ∈ U, ∀ a b, Γ z a b = Γ z b a)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    {q₀ : E} (hq₀ : q₀ ∈ U) :
    ∃ W ∈ 𝓝 q₀, ∃ Z ∈ 𝓝 q₀, ∀ q ∈ W,
      ∃ N : NormalNeighborhood g Γ U q, Z ⊆ N.chart.target := by
  obtain ⟨f, hf, hc, heq, hzero, hd, _⟩ := exists_cutoff hU hΓ hq₀
  obtain ⟨e₀, he₀, h0, hi₀⟩ := exists_joint_exponential_inverse f hf hc q₀ hzero hd
  have hnear := (eventually_normal_data g Γ hU hg hsymm hΓsymm hcompat
    f hf hc q₀ hq₀ heq).and heq
  obtain ⟨V, hVsub, hVopen, hVmem⟩ := mem_nhds_iff.mp hnear
  let e := e₀.restr V
  have he : (e : E × E → E × E) = jointExponential f hf hc := he₀
  have hsource : e.source = e₀.source ∩ V := by simp [e, hVopen.interior_eq]
  have hcenter : (q₀, (0 : E)) ∈ e.source := by rw [hsource]; exact ⟨h0, hVmem⟩
  have hefirst (p : E × E) : (e p).1 = p.1 := by rw [he]; rfl
  have hei : ContDiffOn ℝ ∞ e.symm e.target := hi₀.mono (fun _ hy => hy.1)
  have hdata (p : E × E) (hp : p ∈ e.source) := (hVsub ((hsource ▸ hp).2)).1
  have heqon (p : E × E) (hp : p ∈ e.source) : f p = spray Γ p :=
    (hVsub ((hsource ▸ hp).2)).2
  have hecenter : e (q₀, 0) = (q₀, 0) := by
    rw [he]
    change (q₀, exponential f hf hc q₀ 0 - q₀) = (q₀, 0)
    rw [exponential_zero f hf hc q₀ hzero, sub_self]
  have htarget : (q₀, (0 : E)) ∈ e.target := by
    simpa only [hecenter] using e.map_source hcenter
  have hW : {q : E | (q, (0 : E)) ∈ e.source} ∈ 𝓝 q₀ :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (e.open_source.mem_nhds hcenter)
  have hZ : {p : E × E | (p.1, p.2 - p.1) ∈ e.target} ∈ 𝓝 (q₀, q₀) := by
    have hc' : Continuous (fun p : E × E => (p.1, p.2 - p.1)) :=
      continuous_fst.prodMk (continuous_snd.sub continuous_fst)
    have htend : Tendsto (fun p : E × E => (p.1, p.2 - p.1))
        (𝓝 (q₀, q₀)) (𝓝 (q₀, (0 : E))) := by
      simpa only [sub_self] using hc'.tendsto (q₀, q₀)
    exact htend.eventually (e.open_target.mem_nhds htarget)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hZ
  refine ⟨A ∩ {q : E | (q, (0 : E)) ∈ e.source}, inter_mem hA hW, B, hB, ?_⟩
  intro q hq
  let c := addTargetChart (fiberChart e hefirst q) q
  have hcsource : c.source = {v : E | (q, v) ∈ e.source} := rfl
  have hceq : (c : E → E) = exponential f hf hc q := by
    funext v
    change (e (q, v)).2 + q = exponential f hf hc q v
    rw [he]
    change exponential f hf hc q v - q + q = exponential f hf hc q v
    exact sub_add_cancel _ _
  have hqU : q ∈ U := (hdata (q, 0) hq.2).1
  have hqzero : f (q, 0) = 0 := (heqon (q, 0) hq.2).trans (spray_zero Γ q)
  have hqeq : f =ᶠ[𝓝 (q, 0)] spray Γ :=
    Filter.mem_of_superset (e.open_source.mem_nhds hq.2) (fun p hp => heqon p hp)
  have hqd : HasFDerivAt f zeroVelocityLinearization (q, 0) :=
    (hasFDerivAt_zero ((hΓ.contDiffAt (hU.mem_nhds hqU)).differentiableAt
      (by simp))).congr_of_eventuallyEq hqeq
  have hcgeo (v : E) (hv : v ∈ c.source) := (hdata (q, v) hv).2.1
  have hczero : c 0 = q := by rw [hceq]; exact exponential_zero f hf hc q hqzero
  have hci : ContDiffOn ℝ ∞ c.symm c.target :=
    addTargetChart_inverse_smooth (fiberChart e hefirst q)
      (fiberChart_inverse_smooth e hefirst hei q) q
  have hcU : c.target ⊆ U := by
    intro y hy
    have h := (hcgeo (c.symm y) (c.map_target hy) 1 ⟨zero_le_one, le_rfl⟩).1
    change exponential f hf hc q (c.symm y) ∈ U at h
    rwa [← hceq, c.right_inv hy] at h
  have hcgauss (v : E) (hv : v ∈ c.source) (w : E) :
      g (c v) (StaticFlow.flow f hf hc 1 (q, v)).2 (fderiv ℝ c v w) = g q v w := by
    rw [hceq]
    exact (hdata (q, v) hv).2.2 w
  refine ⟨⟨f, hf, hc, c, hceq, hq.2, hczero, ?_, hci, hcU, hcgeo, hcgauss⟩, ?_⟩
  · rw [hceq]
    exact exponential_hasFDerivAt_zero f hf hc q hqzero hqd
  · intro y hy
    change (q, y - q) ∈ e.target
    exact hAB (show (q, y) ∈ A ×ˢ B from ⟨hq.1, hy⟩)

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
