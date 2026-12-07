import Submission.SectorLocalSides

namespace Submission.SectorJoinedGraph

open Set
open Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Join a graph defined to the left of `u₀` to one defined to its right. -/
noncomputable def joinAt (u₀ : ℝ) (gLeft gRight : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ u₀ then gLeft u else gRight u

lemma joinAt_of_le
    (u₀ : ℝ) (gLeft gRight : ℝ → ℝ) {u : ℝ}
    (hu : u ≤ u₀) :
    joinAt u₀ gLeft gRight u = gLeft u := by
  simp [joinAt, hu]

lemma joinAt_of_lt
    (u₀ : ℝ) (gLeft gRight : ℝ → ℝ) {u : ℝ}
    (hu : u₀ < u) :
    joinAt u₀ gLeft gRight u = gRight u := by
  simp [joinAt, not_le_of_gt hu]

lemma continuous_joinAt
    {u₀ : ℝ} {gLeft gRight : ℝ → ℝ}
    (hLeft : Continuous gLeft) (hRight : Continuous gRight)
    (hvalue : gLeft u₀ = gRight u₀) :
    Continuous (joinAt u₀ gLeft gRight) := by
  unfold joinAt
  apply Continuous.if_le hLeft hRight continuous_id continuous_const
  intro u hu
  change u = u₀ at hu
  subst u
  exact hvalue

/-- A local curve which is the left graph on one side of a vertex and the
right graph on the other is the graph of `joinAt` on the whole box. -/
lemma local_eq_joinAt
    (k : SectorIndex) {u₀ l u b : ℝ}
    {gLeft gRight : ℝ → ℝ}
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hlocal :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k (joinAt u₀ gLeft gRight)
              (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          (k.sweepCoord x ≤ u₀ ∧
              k.crossCoord x =
                gLeft (k.sweepCoord x)) ∨
            (u₀ < k.sweepCoord x ∧
              k.crossCoord x =
                gRight (k.sweepCoord x)))) :
    ∀ x ∈
        Submission.SectorLocalSides.graphBand
          k (joinAt u₀ gLeft gRight)
            (Set.Ioo l u) (Set.Ioo (-b) b),
      (x ∈ Set.range r ↔
        k.crossCoord x =
          joinAt u₀ gLeft gRight (k.sweepCoord x)) := by
  intro x hx
  rw [hlocal x hx]
  by_cases hsweep : k.sweepCoord x ≤ u₀
  · simp [joinAt, hsweep]
  · have hsweep' : u₀ < k.sweepCoord x := lt_of_not_ge hsweep
    simp [joinAt, hsweep, hsweep']

/-- Once the joined local graph model is available, its upper and lower
bands give the two local Jordan sides exactly as for an ordinary smooth
graph point. -/
lemma boundedSide_upper_iff_lower_not
    (k : SectorIndex) {u₀ l u b : ℝ}
    {gLeft gRight : ℝ → ℝ}
    (hLeft : Continuous gLeft) (hRight : Continuous gRight)
    (hvalue : gLeft u₀ = gRight u₀)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    (hb : 0 < b)
    (hlocal :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k (joinAt u₀ gLeft gRight)
              (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x =
            joinAt u₀ gLeft gRight (k.sweepCoord x)))
    {x₀ xUpper xLower : Plane}
    (hx₀range : x₀ ∈ Set.range r)
    (hx₀full :
      x₀ ∈
        Submission.SectorLocalSides.graphBand
          k (joinAt u₀ gLeft gRight)
            (Set.Ioo l u) (Set.Ioo (-b) b))
    (hxUpper :
      xUpper ∈
        Submission.SectorLocalSides.graphBand
          k (joinAt u₀ gLeft gRight)
            (Set.Ioo l u) (Set.Ioo 0 b))
    (hxLower :
      xLower ∈
        Submission.SectorLocalSides.graphBand
          k (joinAt u₀ gLeft gRight)
            (Set.Ioo l u) (Set.Ioo (-b) 0)) :
    (xUpper ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      xLower ∉
          Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  exact
    Submission.SectorLocalSides.boundedSide_upper_iff_lower_not_of_mem_range
        k (continuous_joinAt hLeft hRight hvalue)
        r hcont hinj hb hlocal hx₀range hx₀full
        hxUpper hxLower

end Submission.SectorJoinedGraph
