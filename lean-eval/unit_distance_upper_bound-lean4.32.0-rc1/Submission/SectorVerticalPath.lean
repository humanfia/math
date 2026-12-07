import Submission.JordanLoops
import Submission.SectorLocalSides
import Mathlib.Analysis.Convex.PathConnected

namespace Submission.SectorVerticalPath

open scoped Convex
open Set
open Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Sector sweep coordinates commute with affine interpolation. -/
lemma sweepCoord_lineMap
    (k : SectorIndex) (x y : Plane) (t : ℝ) :
    k.sweepCoord (AffineMap.lineMap x y t) =
      AffineMap.lineMap
        (k.sweepCoord x) (k.sweepCoord y) t := by
  simp [AffineMap.lineMap_apply_module, SectorIndex.sweepCoord,
    inner_add_right, inner_smul_right]

/-- Sector transverse coordinates commute with affine interpolation. -/
lemma crossCoord_lineMap
    (k : SectorIndex) (x y : Plane) (t : ℝ) :
    k.crossCoord (AffineMap.lineMap x y t) =
      AffineMap.lineMap
        (k.crossCoord x) (k.crossCoord y) t := by
  simp [AffineMap.lineMap_apply_module, SectorIndex.crossCoord,
    inner_add_right, inner_smul_right]

/-- Three continuous graph germs with a common value have simultaneous
points in every prescribed ball immediately to the right of the common
sweep coordinate. -/
lemma exists_three_graph_points_in_ball_right
    (k : SectorIndex) (g₀ g₁ g₂ : ℝ → ℝ)
    (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂)
    {u₀ bound ε : ℝ}
    (hvalue₁ : g₁ u₀ = g₀ u₀)
    (hvalue₂ : g₂ u₀ = g₀ u₀)
    (hε : 0 < ε) (hbound : u₀ < bound) :
    ∃ u ∈ Set.Ioo u₀ bound,
      k.pointOfCoords u (g₀ u) ∈
          Metric.ball (k.pointOfCoords u₀ (g₀ u₀)) ε ∧
      k.pointOfCoords u (g₁ u) ∈
          Metric.ball (k.pointOfCoords u₀ (g₀ u₀)) ε ∧
      k.pointOfCoords u (g₂ u) ∈
          Metric.ball (k.pointOfCoords u₀ (g₀ u₀)) ε := by
  obtain ⟨a, ha, b, hb, hbox⟩ :=
    Submission.SectorLocalSides.exists_graphBand_subset_ball
      k hg₀ u₀ hε
  let d₁ : ℝ → ℝ := fun u => g₁ u - g₀ u
  let d₂ : ℝ → ℝ := fun u => g₂ u - g₀ u
  have hd₁ : Continuous d₁ := hg₁.sub hg₀
  have hd₂ : Continuous d₂ := hg₂.sub hg₀
  have hu₀d₁ : u₀ ∈ d₁ ⁻¹' Set.Ioo (-b) b := by
    change d₁ u₀ ∈ Set.Ioo (-b) b
    simp [d₁, hvalue₁, hb]
  have hu₀d₂ : u₀ ∈ d₂ ⁻¹' Set.Ioo (-b) b := by
    change d₂ u₀ ∈ Set.Ioo (-b) b
    simp [d₂, hvalue₂, hb]
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.isOpen_iff.1
      (isOpen_Ioo.preimage hd₁) u₀ hu₀d₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.isOpen_iff.1
      (isOpen_Ioo.preimage hd₂) u₀ hu₀d₂
  let η := min a (min δ₁ (min δ₂ (bound - u₀)))
  have hη : 0 < η := by
    exact
      lt_min ha
        (lt_min hδ₁
          (lt_min hδ₂ (sub_pos.mpr hbound)))
  let u := u₀ + η / 2
  have hu : u ∈ Set.Ioo u₀ bound := by
    dsimp [u]
    constructor
    · linarith
    · have hηBound :
          η ≤ bound - u₀ :=
        (min_le_right _ _).trans <|
          (min_le_right _ _).trans <|
            min_le_right _ _
      linarith
  have huChart : u ∈ Set.Ioo (u₀ - a) (u₀ + a) := by
    have hηa : η ≤ a := min_le_left _ _
    dsimp [u]
    constructor <;> linarith
  have huBall₁ : u ∈ Metric.ball u₀ δ₁ := by
    rw [Real.ball_eq_Ioo]
    have hηδ₁ :
        η ≤ δ₁ :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp [u]
    constructor <;> linarith
  have huBall₂ : u ∈ Metric.ball u₀ δ₂ := by
    rw [Real.ball_eq_Ioo]
    have hηδ₂ :
        η ≤ δ₂ :=
      (min_le_right _ _).trans <|
        (min_le_right _ _).trans <|
          min_le_left _ _
    dsimp [u]
    constructor <;> linarith
  have hd₁Mem : d₁ u ∈ Set.Ioo (-b) b :=
    hball₁ huBall₁
  have hd₂Mem : d₂ u ∈ Set.Ioo (-b) b :=
    hball₂ huBall₂
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · apply hbox
    constructor
    · simpa using huChart
    · simpa using hb
  · apply hbox
    constructor
    · simpa using huChart
    · simpa [d₁] using hd₁Mem
  · apply hbox
    constructor
    · simpa using huChart
    · simpa [d₂] using hd₂Mem

/-- Left-hand version of
`exists_three_graph_points_in_ball_right`. -/
lemma exists_three_graph_points_in_ball_left
    (k : SectorIndex) (g₀ g₁ g₂ : ℝ → ℝ)
    (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂)
    {lower u₀ ε : ℝ}
    (hvalue₁ : g₁ u₀ = g₀ u₀)
    (hvalue₂ : g₂ u₀ = g₀ u₀)
    (hε : 0 < ε) (hlower : lower < u₀) :
    ∃ u ∈ Set.Ioo lower u₀,
      k.pointOfCoords u (g₀ u) ∈
          Metric.ball (k.pointOfCoords u₀ (g₀ u₀)) ε ∧
      k.pointOfCoords u (g₁ u) ∈
          Metric.ball (k.pointOfCoords u₀ (g₀ u₀)) ε ∧
      k.pointOfCoords u (g₂ u) ∈
          Metric.ball (k.pointOfCoords u₀ (g₀ u₀)) ε := by
  obtain ⟨a, ha, b, hb, hbox⟩ :=
    Submission.SectorLocalSides.exists_graphBand_subset_ball
      k hg₀ u₀ hε
  let d₁ : ℝ → ℝ := fun u => g₁ u - g₀ u
  let d₂ : ℝ → ℝ := fun u => g₂ u - g₀ u
  have hd₁ : Continuous d₁ := hg₁.sub hg₀
  have hd₂ : Continuous d₂ := hg₂.sub hg₀
  have hu₀d₁ : u₀ ∈ d₁ ⁻¹' Set.Ioo (-b) b := by
    change d₁ u₀ ∈ Set.Ioo (-b) b
    simp [d₁, hvalue₁, hb]
  have hu₀d₂ : u₀ ∈ d₂ ⁻¹' Set.Ioo (-b) b := by
    change d₂ u₀ ∈ Set.Ioo (-b) b
    simp [d₂, hvalue₂, hb]
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.isOpen_iff.1
      (isOpen_Ioo.preimage hd₁) u₀ hu₀d₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.isOpen_iff.1
      (isOpen_Ioo.preimage hd₂) u₀ hu₀d₂
  let η := min a (min δ₁ (min δ₂ (u₀ - lower)))
  have hη : 0 < η := by
    exact
      lt_min ha
        (lt_min hδ₁
          (lt_min hδ₂ (sub_pos.mpr hlower)))
  let u := u₀ - η / 2
  have hu : u ∈ Set.Ioo lower u₀ := by
    dsimp [u]
    constructor
    · have hηLower :
          η ≤ u₀ - lower :=
        (min_le_right _ _).trans <|
          (min_le_right _ _).trans <|
            min_le_right _ _
      linarith
    · linarith
  have huChart : u ∈ Set.Ioo (u₀ - a) (u₀ + a) := by
    have hηa : η ≤ a := min_le_left _ _
    dsimp [u]
    constructor <;> linarith
  have huBall₁ : u ∈ Metric.ball u₀ δ₁ := by
    rw [Real.ball_eq_Ioo]
    have hηδ₁ :
        η ≤ δ₁ :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp [u]
    constructor <;> linarith
  have huBall₂ : u ∈ Metric.ball u₀ δ₂ := by
    rw [Real.ball_eq_Ioo]
    have hηδ₂ :
        η ≤ δ₂ :=
      (min_le_right _ _).trans <|
        (min_le_right _ _).trans <|
          min_le_left _ _
    dsimp [u]
    constructor <;> linarith
  have hd₁Mem : d₁ u ∈ Set.Ioo (-b) b :=
    hball₁ huBall₁
  have hd₂Mem : d₂ u ∈ Set.Ioo (-b) b :=
    hball₂ huBall₂
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · apply hbox
    constructor
    · simpa using huChart
    · simpa using hb
  · apply hbox
    constructor
    · simpa using huChart
    · simpa [d₁] using hd₁Mem
  · apply hbox
    constructor
    · simpa using huChart
    · simpa [d₂] using hd₂Mem

/-- A vertical line segment inside a two-graph neighborhood of a Jordan
curve stays on one Jordan side whenever its whole transverse interval
avoids the two graph heights. -/
lemma boundedSide_iff_of_vertical_segment
    (k : SectorIndex)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hr : Continuous r)
    {v x y : Plane} {ε u : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hxBall : x ∈ Metric.ball v ε)
    (hyBall : y ∈ Metric.ball v ε)
    (hxSweep : k.sweepCoord x = u)
    (hySweep : k.sweepCoord y = u)
    (hlocal :
      ∀ z ∈ Metric.ball v ε,
        (z ∈ Set.range r ↔
          k.crossCoord z = g₁ (k.sweepCoord z) ∨
          k.crossCoord z = g₂ (k.sweepCoord z)))
    (havoid :
      ∀ c ∈ Set.uIcc (k.crossCoord x) (k.crossCoord y),
        c ≠ g₁ u ∧ c ≠ g₂ u) :
    (x ∈ Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      y ∈ Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  let p : Path x y := Path.segment x y
  apply
    Submission.JordanLoops.path_endpoints_same_boundedSide_of_disjoint
      r hr p
  rw [Set.disjoint_left]
  intro z hzPath hzCurve
  obtain ⟨t, rfl⟩ := hzPath
  have ht : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := t.2
  have hsegment :
      Path.segment x y t ∈ [x -[ℝ] y] := by
    simpa [Path.segment_apply] using
      (lineMap_mem_segment ℝ x y ht)
  have hzBall :
      Path.segment x y t ∈ Metric.ball v ε :=
    (convex_ball v ε).segment_subset hxBall hyBall hsegment
  have hsweepLine :
      k.sweepCoord (Path.segment x y t) =
        AffineMap.lineMap
          (k.sweepCoord x) (k.sweepCoord y) (t : ℝ) := by
    simpa [Path.segment_apply] using
      sweepCoord_lineMap k x y (t : ℝ)
  have hcrossLine :
      k.crossCoord (Path.segment x y t) =
        AffineMap.lineMap
          (k.crossCoord x) (k.crossCoord y) (t : ℝ) := by
    simpa [Path.segment_apply] using
      crossCoord_lineMap k x y (t : ℝ)
  have hzSweep :
      k.sweepCoord (Path.segment x y t) = u := by
    rw [hsweepLine, hxSweep, hySweep]
    simp
  have hzCross :
      k.crossCoord (Path.segment x y t) ∈
        Set.uIcc (k.crossCoord x) (k.crossCoord y) := by
    rw [hcrossLine, ← segment_eq_uIcc]
    exact lineMap_mem_segment ℝ _ _ ht
  have hne := havoid _ hzCross
  have hcurve := (hlocal _ hzBall).1 hzCurve
  rw [hzSweep] at hcurve
  exact hcurve.elim hne.1 hne.2

end Submission.SectorVerticalPath
