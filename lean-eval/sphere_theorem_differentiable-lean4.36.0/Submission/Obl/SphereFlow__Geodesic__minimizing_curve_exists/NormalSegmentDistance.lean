import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.NormalLength
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.CoordinateSegment
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.ShortCurveConfinement

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray.NormalNeighborhood

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {U : Set E} {q : E}

/-- The radial geodesic, regarded as an admissible coordinate competitor. -/
noncomputable def radialCompetitor (N : NormalNeighborhood g Γ U q)
    {y : E} (hy : y ∈ N.chart.target) : CoordinateLength.Competitor U q y where
  curve := N.radialPath (N.chart.symm y)
  a := 0
  b := 1
  ordered := zero_le_one
  smooth := (N.radialPath_smooth (N.chart.symm y)).contDiffOn.of_le (by simp)
  image := fun t ht => (N.geodesic (N.chart.symm y) (N.chart.map_target hy) t ht).1
  initial := N.radialPath_zero _
  terminal := (N.radialPath_one _).trans (N.chart.right_inv hy)

theorem radialCompetitor_length (N : NormalNeighborhood g Γ U q)
    (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    {y : E} (hy : y ∈ N.chart.target) :
    (N.radialCompetitor hy).length g = N.radius y :=
  N.radialPath_length hg hcompat (N.chart.map_target hy)

/-- On a sufficiently short part of a minimizing segment, the normal radius equals its
parameter distance. The strict budget ensures all nearly shortest competitors stay inside
the normal neighborhood. -/
theorem radius_eq_parameter
    (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < g z v v)
    {γ : ℝ → E} {L s t : ℝ} (H : CoordinateLength.IsSegment g U γ L)
    (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L)
    (N : NormalNeighborhood g Γ U (γ s))
    {p : E} {R c : ℝ} (hc : 0 < c)
    (hball : Metric.closedBall p R ⊆ N.chart.target)
    (hcoerce : ∀ z ∈ Metric.closedBall p R, ∀ v, c * ‖v‖ ≤ Real.sqrt (g z v v))
    (hstart : ‖γ s - p‖ < R) (htarget : γ t ∈ N.chart.target)
    (hbudget : |t - s| < c * (R - ‖γ s - p‖)) :
    N.radius (γ t) = |t - s| := by
  have hgd (z : E) (hz : z ∈ U) : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro δ hδ
    let η := min δ ((c * (R - ‖γ s - p‖) - |t - s|) / 2)
    have hη : 0 < η := lt_min hδ (half_pos (sub_pos.mpr hbudget))
    obtain ⟨C, hC⟩ := H.upper_abs hs ht hη
    have hCbudget : C.length g < c * (R - ‖C.curve C.a - p‖) := by
      rw [C.initial]
      have hηbound : η ≤ (c * (R - ‖γ s - p‖) - |t - s|) / 2 := min_le_right _ _
      linarith
    have hCstay := CoordinateLength.stays_in_ball_of_length_lt hg.continuousOn hc
      (hball.trans N.target_subset) hcoerce C.ordered C.smooth C.image
      (by simpa only [C.initial] using hstart) hCbudget
    have hCchart : MapsTo C.curve (Icc C.a C.b) N.chart.target := fun u hu =>
      hball (Metric.ball_subset_closedBall (hCstay hu))
    have hrad := N.radius_le_length hg hU hcompat hsymm hpos C.ordered C.smooth hCchart C.initial
    rw [C.terminal] at hrad
    change N.radius (γ t) ≤ C.length g at hrad
    have hηδ : η ≤ δ := min_le_left _ _
    linarith
  · have h := H.lower_abs hs ht (N.radialCompetitor htarget)
    rw [N.radialCompetitor_length hgd hcompat htarget] at h
    exact h

end CoordinateSpray.NormalNeighborhood
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
