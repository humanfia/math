import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.NormalFamily
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.NormalSegmentDistance
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LocalCoercivity

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Near any parameter value of a continuous minimizing segment, normal radius between every
pair of segment points is exactly their parameter distance. -/
theorem exists_segment_normal_window
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < g z v v)
    (hΓsymm : ∀ z ∈ U, ∀ a b, Γ z a b = Γ z b a)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    {γ : ℝ → E} {L t₀ : ℝ} (H : CoordinateLength.IsSegment g U γ L)
    (ht₀ : t₀ ∈ Icc 0 L) :
    ∃ ε > 0, ∀ s ∈ Icc 0 L, |s - t₀| < ε →
      ∃ N : NormalNeighborhood g Γ U (γ s), ∀ t ∈ Icc 0 L, |t - t₀| < ε →
        γ t ∈ N.chart.target ∧ N.radius (γ t) = |t - s| := by
  have hpU := H.mem_domain ht₀
  obtain ⟨W, hW, Z, hZ, hfamily⟩ :=
    exists_normal_family g Γ hU hg hΓ hsymm hΓsymm hcompat hpU
  obtain ⟨c, hc, hcoercive⟩ := exists_local_speed_lower_bound
    (hg.continuousOn.continuousAt (hU.mem_nhds hpU)) (hpos (γ t₀) hpU)
  have hnear : W ∩ (Z ∩ (U ∩ {z | ∀ v, c * ‖v‖ ≤ Real.sqrt (g z v v)})) ∈ 𝓝 (γ t₀) :=
    inter_mem hW (inter_mem hZ (inter_mem (hU.mem_nhds hpU) hcoercive))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hnear
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hclosed : Metric.closedBall (γ t₀) R ⊆
      W ∩ (Z ∩ (U ∩ {z | ∀ v, c * ‖v‖ ≤ Real.sqrt (g z v v)})) := by
    intro z hz
    apply hrsub
    exact lt_of_le_of_lt hz (half_lt_self hr)
  obtain ⟨δ, hδ, hδmap⟩ := (Metric.continuousWithinAt_iff.mp (H.continuous t₀ ht₀))
    (R / 2) (half_pos hR)
  let ε := min δ (c * R / 4)
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hsmall (s : ℝ) (hs : s ∈ Icc 0 L) (hsε : |s - t₀| < ε) :
      ‖γ s - γ t₀‖ < R / 2 := by
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq]
      exact hsε.trans_le (min_le_left _ _)
    simpa only [dist_eq_norm] using hδmap hs hdist
  have hball (s : ℝ) (hs : s ∈ Icc 0 L) (hsε : |s - t₀| < ε) :
      γ s ∈ Metric.closedBall (γ t₀) R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ((hsmall s hs hsε).trans (half_lt_self hR)).le
  refine ⟨ε, hε, ?_⟩
  intro s hs hsε
  obtain ⟨N, hNZ⟩ := hfamily (γ s) (hclosed (hball s hs hsε)).1
  refine ⟨N, ?_⟩
  intro t ht htε
  have htN : γ t ∈ N.chart.target := hNZ (hclosed (hball t ht htε)).2.1
  refine ⟨htN, ?_⟩
  apply N.radius_eq_parameter hg hU hcompat hsymm hpos H hs ht hc
    (fun z hz => hNZ (hclosed hz).2.1) (fun z hz => (hclosed hz).2.2.2)
    ((hsmall s hs hsε).trans (half_lt_self hR)) htN
  have htriangle : |t - s| ≤ |t - t₀| + |s - t₀| := by
    simpa only [Real.dist_eq, abs_sub_comm t₀ s] using dist_triangle t t₀ s
  have hgap : |t - s| < 2 * ε := by linarith
  have hεbound : ε ≤ c * R / 4 := min_le_right _ _
  have hmargin := mul_lt_mul_of_pos_left (hsmall s hs hsε) hc
  nlinarith

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
