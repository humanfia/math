-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryHoledChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryDiskFamilies.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PLCellPullback
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.HoledSphereExtension
import Submission.DG.Topology.PiecewiseLinear.Section34SplitDisksDisjoint

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryHoledChart.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace E3 M]

theorem IsPLCellOn.exists_planar_chart_boundary_complement
    {S B : Set M} (hS : IsPLCellOn 3 S B)
    {ι : Type*} (D J : ι → Set M)
    (hD : ∀ i, IsPLCellOn 2 (D i) (J i))
    (hDB : ∀ i, D i ⊆ B)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (i₀ : ι) :
    ∃ (P : Set E3) (u : E3 → M) (χ : E3 → Plane) (Δ : Set Plane),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧
      S = u '' P ∧ B = u '' frontier P ∧ IsPLBall 2 Δ ∧
      IsPLHomeomorphOn χ
        (frontier P \ (Function.invFunOn u P '' D i₀ \
          Function.invFunOn u P '' J i₀)) Δ ∧
      χ '' (Function.invFunOn u P '' J i₀) = frontier Δ ∧
      ∀ i, i ≠ i₀ →
        χ '' (Function.invFunOn u P '' D i) ⊆ interior Δ ∧
        IsPLHomeomorphOn χ (Function.invFunOn u P '' D i)
          (χ '' (Function.invFunOn u P '' D i)) ∧
        χ '' (Function.invFunOn u P '' J i) =
          frontier (χ '' (Function.invFunOn u P '' D i)) := by
  classical
  obtain ⟨P, r, u, hr, hu, hSdef, hBdef⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hB : B = u '' frontier P := by
    rw [hBdef, hr.image_stdSimplexBoundary_eq_frontier]
  have hfrontP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  have hDQ (i : ι) : D i ⊆ u '' P :=
    (hDB i).trans (hB ▸ image_mono hfrontP)
  have hqExists (i : ι) :
      ∃ q : (Fin 3 → ℝ) → E3,
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
          (Function.invFunOn u P '' D i) ∧
        Function.invFunOn u P '' J i = q '' stdSimplexBoundary 2 :=
    (hD i).exists_isPLHomeomorphOn_invFunOn hu (hDQ i)
  choose q hq hqJ using hqExists
  have hDS (i : ι) : Function.invFunOn u P '' D i ⊆ frontier P := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ u '' frontier P := hB ▸ hDB i hx
    rw [hu.injOn.leftInvOn_invFunOn (hfrontP hz)]
    exact hz
  have hdis' : Pairwise fun i j =>
      Disjoint (Function.invFunOn u P '' D i) (Function.invFunOn u P '' D j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hx' := hu.injOn.bijOn_image.invOn_invFunOn.2 (hDQ i hx)
    have hy' := hu.injOn.bijOn_image.invOn_invFunOn.2 (hDQ j hy)
    have hxy : x = y := by
      rw [← hx', ← hy', hyx]
    exact disjoint_left.mp (hdis hij) hx (hxy ▸ hy)
  obtain ⟨χ, Δ, hΔ, hχ, hχ₀, hχi⟩ :=
    hP.isPLSphere_frontier.exists_holed_chart hq hDS hdis' i₀
  refine ⟨P, u, χ, Δ, hP, hu, hSdef, hB, hΔ, ?_, ?_, ?_⟩
  · simpa only [← hqJ i₀] using hχ
  · simpa only [← hqJ i₀] using hχ₀
  · intro i hi
    obtain ⟨-, hinside, hpl, hrim⟩ := hχi i hi
    exact ⟨hinside, hpl, by simpa only [← hqJ i] using hrim⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryHoledChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryDiskFamilies.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}

theorem section34_splitDisk_subset_vertex_boundary
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hends : ∀ e, src (.splitDisk e) =
      src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦')
    (hinc : w = (ends e).1 ∨ w = (ends e).2) :
    src (.splitDisk e) ⊆ srcBd (.vertexBall w) := by
  have hsub : src (.splitDisk e) ⊆ src (.vertexBall w) := by
    rcases hinc with hw | hw
    · subst w
      rw [hends e]
      exact inter_subset_left
    · subst w
      rw [hends e]
      exact inter_subset_right
  rw [hframe.2.2.2.2.1 (.vertexBall w)]
  exact subset_iUnion₂_of_subset (.splitDisk e) ⟨hsub, by simp⟩ Subset.rfl

theorem section34_source_vertex_boundary_disks
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hends : ∀ e, src (.splitDisk e) =
      src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    (w : Section34VertexIndex 𝒦 𝒦') :
    (∀ i : {e : Section34EdgeIndex 𝒦 𝒦' //
        w = (ends e).1 ∨ w = (ends e).2},
      IsPLCellOn 2 (src (.splitDisk i.1)) (srcBd (.splitDisk i.1))) ∧
    (∀ i : {e : Section34EdgeIndex 𝒦 𝒦' //
        w = (ends e).1 ∨ w = (ends e).2},
      src (.splitDisk i.1) ⊆ srcBd (.vertexBall w)) ∧
    Pairwise (fun i j : {e : Section34EdgeIndex 𝒦 𝒦' //
        w = (ends e).1 ∨ w = (ends e).2} =>
      Disjoint (src (.splitDisk i.1)) (src (.splitDisk j.1))) := by
  refine ⟨fun i => hframe.2.2.2.1 (.splitDisk i.1),
    fun i => section34_splitDisk_subset_vertex_boundary hframe hends w i.1 i.2, ?_⟩
  intro i j hij
  apply section34_splitDisks_disjoint hframe
  intro h
  exact hij (Subtype.ext h)

theorem section34_target_vertex_boundary_disks
    {DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
    {Dd DdBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
    (hDd : ∀ e, IsPLCellOn 2 (Dd e) (DdBd e))
    (hDdBd : ∀ e, Dd e ⊆ DvBd (ends e).1 ∩ DvBd (ends e).2)
    (hDddisj : ∀ e d, e ≠ d → Disjoint (Dd e) (Dd d))
    (w : Section34VertexIndex 𝒦 𝒦') :
    (∀ i : {e : Section34EdgeIndex 𝒦 𝒦' //
        w = (ends e).1 ∨ w = (ends e).2},
      IsPLCellOn 2 (Dd i.1) (DdBd i.1)) ∧
    (∀ i : {e : Section34EdgeIndex 𝒦 𝒦' //
        w = (ends e).1 ∨ w = (ends e).2},
      Dd i.1 ⊆ DvBd w) ∧
    Pairwise (fun i j : {e : Section34EdgeIndex 𝒦 𝒦' //
        w = (ends e).1 ∨ w = (ends e).2} =>
      Disjoint (Dd i.1) (Dd j.1)) := by
  refine ⟨fun i => hDd i.1, ?_, ?_⟩
  · intro i
    rcases i.2 with hw | hw
    · intro x hx
      exact (congrArg DvBd hw.symm) ▸ (hDdBd i.1 hx).1
    · intro x hx
      exact (congrArg DvBd hw.symm) ▸ (hDdBd i.1 hx).2
  · intro i j hij
    apply hDddisj i.1 j.1
    intro h
    exact hij (Subtype.ext h)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryDiskFamilies.lean ======
