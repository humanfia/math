import Submission.Lib.ModTwoCompactSupports.Dimension
import Submission.Lib.ModTwoCompactSupports.Excision

-- Adapted from: here:o035

/-! # Excision, compact descent and change of coordinates for mod-two relative chains -/

namespace Submission.Lib.ModTwoCompactSupports

open Set Filter Function Topology Metric Module
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains

/-- Every compact subset of Euclidean space has the dimension bound once it holds for
closed coordinate rectangles. Intersections of rectangles are rectangles. -/
theorem vanishesAbove_of_rectangles {k d : ℕ} {K : Set (Fin k → ℝ)} (hK : IsCompact K)
    (hv : ∀ a b : Fin k → ℝ, VanishesAbove (Icc a b) d) : VanishesAbove K d := by
  let B := {C : Set (Fin k → ℝ) | ∃ a b, C = Icc a b}
  apply vanishesAbove_of_basis (O := univ) B _ _ _ _ hK (subset_univ K)
  · intro x _ U hx
    obtain ⟨r, hr, hRU⟩ := nhds_basis_closedBall.mem_iff.mp hx
    refine ⟨closedBall x r, ?_, closedBall_mem_nhds x hr, hRU⟩
    refine ⟨fun i => x i - r, fun i => x i + r, ?_⟩
    simp only [closedBall_pi x hr.le, Real.closedBall_eq_Icc, pi_univ_Icc]
  · rintro C ⟨a,b,rfl⟩
    exact isCompact_Icc
  · rintro C ⟨a,b,rfl⟩ D ⟨u,v,rfl⟩
    exact ⟨_, _, Icc_inter_Icc⟩
  · rintro C ⟨a,b,rfl⟩
    exact hv a b

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]

/-- Boundaryless ambient coordinates with values in an ordinary coordinate space. -/
noncomputable def coordinateChart {k : ℕ} (dim : finrank ℝ E = k) (x : M) :
    OpenPartialHomeomorph M (Fin k → ℝ) :=
  let e : OpenPartialHomeomorph M E := {
    toPartialEquiv := extChartAt I x
    open_source := isOpen_extChartAt_source _
    open_target := isOpen_extChartAt_target _
    continuousOn_toFun := continuousOn_extChartAt _
    continuousOn_invFun := continuousOn_extChartAt_symm _ }
  let L := (LinearEquiv.ofFinrankEq (R := ℝ) E (Fin k → ℝ) (by simp [dim])).toContinuousLinearEquiv
  e.trans L.toHomeomorph.toOpenPartialHomeomorph

theorem mem_coordinateChart_source {k : ℕ} (dim : finrank ℝ E = k) (x : M) :
    x ∈ (coordinateChart I dim x).source := ⟨mem_extChartAt_source _, trivial⟩

include I in
/-- Transfer the model-space calculation on closed rectangles to all compact supports
on a boundaryless manifold. -/
theorem manifold_vanishesAbove_of_rectangles [T2Space M] [LocallyCompactSpace M] {k d : ℕ}
    (dim : finrank ℝ E = k) (hv : ∀ a b : Fin k → ℝ, VanishesAbove (Icc a b) d)
    (K : Set M) (hK : IsCompact K) : VanishesAbove K d := by
  refine vanishesAbove_of_locally d (fun x => ?_) hK
  let e := coordinateChart I dim x
  refine ⟨e.source, e.open_source.mem_nhds (mem_coordinateChart_source I dim x), fun A hA hAe => ?_⟩
  let C := e '' A
  have hC : IsCompact C := hA.image_of_continuousOn (e.continuousOn.mono hAe)
  have hvC := vanishesAbove_of_rectangles hC hv
  have hCt : C ⊆ e.target := image_subset_iff.mpr fun x hx => e.map_source (hAe hx)
  have heq : e.symm '' C = A := e.symm_image_image_of_subset_source hAe
  intro n hn
  rw [← heq, relativeVanishes_in_chart_iff e hC hCt]
  exact hvC n hn

end Submission.Lib.ModTwoCompactSupports
