-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/BallBoundaryCoordinates.lean, DifferentialGeometry/Topology/Manifold/PuncturedBoundaryAtlas.lean, DifferentialGeometry/Topology/ThreeManifold/PairedBallPuncturedAtlas.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.BallChart.Defs
import Submission.DG.Topology.Manifold.SpherePolarCoordinates
import Submission.DG.Topology.Manifold.EuclideanBoundaryCoordinates
import Submission.DG.Topology.ThreeManifold.ConnectedSum.Collar
import Submission.DG.Topology.Manifold.SmoothBoundaryAtlas
import Submission.DG.Topology.ThreeManifold.PairedBallGluing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/BallBoundaryCoordinates.lean ======
section


noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.BallChart

variable {n : ℕ}


local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  (c : BallChart (n + 1) (𝓡 (n + 1)) M)

private def angularHeightChart (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ((sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × ℝ) (EuclideanSpace ℝ (Fin (n + 1))) ∞ :=
  (PartialDiffeomorph.prod (PartialDiffeomorph.extendedChart (I := 𝓡 n) z)
    (translateDiffeomorph (-1 : ℝ)).toPartialDiffeomorph).trans
      (signedNormalFirstDiffeomorph n true).toPartialDiffeomorph

private def unrestrictedRadialBoundaryChart (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) M (EuclideanSpace ℝ (Fin (n + 1))) ∞ :=
  (c.chart.symm.trans (Manifold.spherePolarChart (n := n) z).symm).trans
    (angularHeightChart z)

private theorem unrestrictedRadialBoundaryChart_zero (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) (x : M) :
    unrestrictedRadialBoundaryChart c z x 0 = ‖c.chart.symm x‖ - 1 := by
  change signedNormalFirstEquiv n true (_, ‖c.chart.symm x‖ + -1) 0 = _
  rw [signedNormalFirstEquiv_zero]
  rfl

private theorem chart_sphere_mem_unrestrictedRadialBoundaryChart_source (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    c.chart z ∈ (unrestrictedRadialBoundaryChart c z).source := by
  have hz : (z : (EuclideanSpace ℝ (Fin (n + 1)))) ∈ c.chart.source := c.sphere_subset_source z.property
  have hpoint : c.chart.symm (c.chart z) = (z : (EuclideanSpace ℝ (Fin (n + 1)))) := c.chart.left_inv hz
  change (c.chart z ∈ c.chart.target ∧ c.chart.symm (c.chart z) ≠ 0) ∧
    (Manifold.spherePolarChart (n := n) z).symm (c.chart.symm (c.chart z)) ∈
      (angularHeightChart z).source
  rw [hpoint]
  refine ⟨⟨c.chart.map_source hz, ne_zero_of_mem_unit_sphere z⟩, ?_⟩
  change ((Manifold.sphereDirection z z ∈ (extChartAt (𝓡 n) z).source ∧ True) ∧ True)
  have hs : Manifold.sphereDirection z (z : (EuclideanSpace ℝ (Fin (n + 1)))) = z := by
    simpa only [one_smul] using Manifold.sphereDirection_pos_smul z z zero_lt_one
  rw [hs]
  exact ⟨⟨mem_extChartAt_source z, trivial⟩, trivial⟩

def radialBoundaryChart (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) M (EuclideanSpace ℝ (Fin (n + 1))) ∞ :=
  PartialDiffeomorph.restrict (unrestrictedRadialBoundaryChart c z)
    (c.chart '' ball (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (c.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      (fun _ hx => c.closedBall_subset_source (ball_subset_closedBall hx)))

theorem chart_sphere_mem_radialBoundaryChart_source (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    c.chart z ∈ (c.radialBoundaryChart z).source := by
  refine ⟨chart_sphere_mem_unrestrictedRadialBoundaryChart_source c z, z, ?_, rfl⟩
  simp only [mem_ball, dist_zero_right, norm_eq_of_mem_sphere]
  norm_num

theorem radialBoundaryChart_zero (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) (x : M) :
    c.radialBoundaryChart z x 0 = ‖c.chart.symm x‖ - 1 :=
  unrestrictedRadialBoundaryChart_zero c z x

theorem radialBoundaryChart_source_subset_image_ball (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    (c.radialBoundaryChart z).source ⊆ c.chart '' ball (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 2 :=
  fun _ hx => hx.2

theorem not_mem_ball_iff_radialBoundaryChart_nonneg (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) {x : M}
    (hx : x ∈ (c.radialBoundaryChart z).source) :
    x ∉ c.chart '' ball (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1 ↔ 0 ≤ c.radialBoundaryChart z x 0 := by
  have hxt : x ∈ c.chart.target := hx.1.1.1
  rw [radialBoundaryChart_zero]
  constructor
  · intro h
    by_contra hn
    apply h
    refine ⟨c.chart.symm x, ?_, c.chart.right_inv hxt⟩
    rw [mem_ball, dist_zero_right]
    linarith [not_le.mp hn]
  · rintro h ⟨y, hy, rfl⟩
    change 0 ≤ ‖c.chart.symm (c.chart y)‖ - 1 at h
    have hn : ‖c.chart.symm (c.chart y)‖ = ‖y‖ :=
      congrArg norm (c.chart.left_inv (c.ball_subset_source hy))
    have hy1 : ‖y‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hy
    linarith [hn]

theorem radialBoundaryChart_zero_iff_mem_sphere (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) {x : M}
    (hx : x ∈ (c.radialBoundaryChart z).source) :
    c.radialBoundaryChart z x 0 = 0 ↔ x ∈ c.chart '' sphere (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1 := by
  have hxt : x ∈ c.chart.target := hx.1.1.1
  rw [radialBoundaryChart_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨c.chart.symm x, by simpa only [mem_sphere, dist_zero_right] using h,
      c.chart.right_inv hxt⟩
  · rintro ⟨y, hy, rfl⟩
    change ‖c.chart.symm (c.chart y)‖ = 1
    exact (congrArg norm (c.chart.left_inv (c.sphere_subset_source hy))).trans
      (by simpa only [mem_sphere, dist_zero_right] using hy)

end DifferentialGeometry.Topology.BallChart
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BallBoundaryCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/PuncturedBoundaryAtlas.lean ======
section


noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.BallChart

variable {n : ℕ}


variable {A M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  (c : A → BallChart (n + 1) (𝓡 (n + 1)) M)
  (hdisj : Pairwise fun a b =>
    Disjoint ((c a).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 2) ((c b).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 2))

include hdisj in
theorem not_mem_ball_union_iff_radialBoundaryChart_nonneg (a : A) (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) {x : M}
    (hx : x ∈ ((c a).radialBoundaryChart z).source) :
    x ∉ ⋃ b, (c b).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1 ↔
      0 ≤ (c a).radialBoundaryChart z x 0 := by
  rw [← (c a).not_mem_ball_iff_radialBoundaryChart_nonneg z hx]
  constructor
  · intro h hx'
    exact h (mem_iUnion.mpr ⟨a, hx'⟩)
  · intro h hu
    obtain ⟨b, y, hy, hyx⟩ := mem_iUnion.mp hu
    by_cases hba : b = a
    · subst b
      exact h ⟨y, hy, hyx⟩
    · obtain ⟨w, hw, hwx⟩ := (c a).radialBoundaryChart_source_subset_image_ball z hx
      exact disjoint_left.mp (hdisj hba)
        ⟨y, ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hy, hyx⟩
        ⟨w, ball_subset_closedBall hw, hwx⟩

include hdisj in
theorem mem_sphere_union_iff_of_mem_radialBoundaryChart_source (a : A) (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) {x : M}
    (hx : x ∈ ((c a).radialBoundaryChart z).source) :
    x ∈ ⋃ b, (c b).chart '' sphere (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1 ↔
      x ∈ (c a).chart '' sphere (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1 := by
  constructor
  · intro h
    obtain ⟨b, y, hy, hyx⟩ := mem_iUnion.mp h
    by_cases hba : b = a
    · subst b
      exact ⟨y, hy, hyx⟩
    · obtain ⟨w, hw, hwx⟩ := (c a).radialBoundaryChart_source_subset_image_ball z hx
      exact False.elim (disjoint_left.mp (hdisj hba)
        ⟨y, sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hy, hyx⟩
        ⟨w, ball_subset_closedBall hw, hwx⟩)
  · intro h
    exact mem_iUnion.mpr ⟨a, h⟩

variable [Finite A] [T2Space M] [IsManifold (𝓡 (n + 1)) ∞ M]

include hdisj in
theorem exists_smoothBoundaryAtlas_ball_complement :
    ∃ C : SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1) (⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1)ᶜ,
      ∀ x : ↥((⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1)ᶜ),
        C.ambientChart x x.val 0 = 0 ↔ x.val ∈ ⋃ a, (c a).chart '' sphere (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1 := by
  classical
  let K := (⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1)ᶜ
  let O := (⋃ a, (c a).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1)ᶜ
  have hopen : IsOpen O := (isClosed_iUnion_of_finite
    (fun a => (c a).isCompact_closedBall_image.isClosed)).isOpen_compl
  have hsub : O ⊆ K := by
    intro x hx h
    obtain ⟨a, y, hy, hyx⟩ := mem_iUnion.mp h
    exact hx (mem_iUnion.mpr ⟨a, y, ball_subset_closedBall hy, hyx⟩)
  have hcover : ∀ x : K, x.val ∈ O ∨ ∃ (a : A) (z : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)), (c a).chart z = x.val := by
    intro x
    by_cases hx : x.val ∈ O
    · exact Or.inl hx
    · have hh : x.val ∈ ⋃ a, (c a).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1 := not_not.mp hx
      obtain ⟨a, y, hy, hyx⟩ := mem_iUnion.mp hh
      have hnorm : ‖y‖ = 1 := by
        apply le_antisymm (by simpa only [mem_closedBall, dist_zero_right] using hy)
        by_contra h
        exact x.property (mem_iUnion.mpr ⟨a, y,
          by simpa only [mem_ball, dist_zero_right] using lt_of_not_ge h, hyx⟩)
      exact Or.inr ⟨a, ⟨y, by simpa only [mem_sphere, dist_zero_right] using hnorm⟩, hyx⟩
  have hcharts : ∀ x : K, ∃ φ : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) M (EuclideanSpace ℝ (Fin (n + 1))) ∞,
      x.val ∈ φ.source ∧ (∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0) ∧
        (φ x.val 0 = 0 ↔ x.val ∈ ⋃ a, (c a).chart '' sphere (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1) := by
    intro x
    rcases hcover x with hx | ⟨a, z, hz⟩
    · obtain ⟨φ, hxφ, hφO, hpos⟩ := exists_positiveChart_of_mem_open (n := n + 1) hopen hx
      refine ⟨φ, hxφ, fun y hy => iff_of_true (hsub (hφO hy)) (hpos y hy).le, ?_⟩
      apply iff_of_false (ne_of_gt (hpos x.val hxφ))
      intro h
      obtain ⟨a, y, hy, hyx⟩ := mem_iUnion.mp h
      exact hx (mem_iUnion.mpr ⟨a, y, sphere_subset_closedBall hy, hyx⟩)
    · have hxs : x.val ∈ ((c a).radialBoundaryChart z).source :=
        hz ▸ (c a).chart_sphere_mem_radialBoundaryChart_source z
      refine ⟨(c a).radialBoundaryChart z, hxs, ?_, ?_⟩
      · intro y hy
        exact not_mem_ball_union_iff_radialBoundaryChart_nonneg c hdisj a z hy
      · exact ((c a).radialBoundaryChart_zero_iff_mem_sphere z hxs).trans
          (mem_sphere_union_iff_of_mem_radialBoundaryChart_source c hdisj a z hxs).symm
  choose φ hmem hiff hz using hcharts
  exact ⟨⟨φ, hmem, hiff⟩, hz⟩


include hdisj in
theorem exists_isManifold_ball_complement :
    ∃ charts : ChartedSpace (EuclideanHalfSpace (n + 1))
        ↥((⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1)ᶜ),
      let _ := charts
      IsManifold (𝓡∂ (n + 1)) ∞ ↥((⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1)ᶜ) ∧
        ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞
          (Subtype.val : ↥((⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1)ᶜ) → M) ∧
        ∀ x : ↥((⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1)ᶜ),
          (𝓡∂ (n + 1)).IsBoundaryPoint x ↔ x.val ∈ ⋃ a, (c a).chart '' sphere (0 : (EuclideanSpace ℝ (Fin (n + 1)))) 1 := by
  obtain ⟨C, hC⟩ := exists_smoothBoundaryAtlas_ball_complement c hdisj
  refine ⟨C.toChartedSpace, C.isManifold, C.contMDiff_subtype_val, ?_⟩
  intro x
  exact (C.isBoundaryPoint_iff x).trans (hC x)

end DifferentialGeometry.Topology.BallChart
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/PuncturedBoundaryAtlas.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PairedBallPuncturedAtlas.lean ======
section


noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.PairedBallGluing

universe u v w
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)

theorem sigma_mem_flag_image_union_iff (v : V) (S : Set E3) (x : (N v).Carrier) :
    (⟨v, x⟩ : Σ v, (N v).Carrier) ∈ ⋃ p, flagMap N endpoint chart p '' S ↔
      x ∈ ⋃ p : {p : E × Bool // endpoint p.1 p.2 = v},
        (incidenceChart N endpoint chart v p).chart '' S := by
  constructor
  · intro hx
    obtain ⟨p, y, hy, hyx⟩ := mem_iUnion.mp hx
    have hv : endpoint p.1 p.2 = v := congrArg Sigma.fst hyx
    refine mem_iUnion.mpr ⟨⟨p, hv⟩, y, hy, ?_⟩
    have h := (incidenceChart_sigma_apply N endpoint chart v ⟨p, hv⟩ y).trans hyx
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro hx
    obtain ⟨p, y, hy, hyx⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨p.val, y, hy, ?_⟩
    exact (incidenceChart_sigma_apply N endpoint chart v p y).symm.trans
      (congrArg (Sigma.mk v) hyx)

variable [Finite E]
  (hdisj : Pairwise fun p q =>
    Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
      (flagMap N endpoint chart q '' closedBall (0 : E3) 2))

include hdisj in
theorem exists_smoothBoundaryAtlas_puncturedFactor (v : V) :
    ∃ C : SmoothBoundaryAtlas (𝓡 3) 3
        {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉ ⋃ p, flagMap N endpoint chart p '' ball (0 : E3) 1},
      ∀ x : PuncturedFactor N endpoint chart v,
        C.ambientChart x x.val 0 = 0 ↔
          (⟨v, x.val⟩ : Σ v, (N v).Carrier) ∈ ⋃ p, flagMap N endpoint chart p '' sphere (0 : E3) 1 := by
  let c := fun p : {p : E × Bool // endpoint p.1 p.2 = v} =>
    (incidenceChart N endpoint chart v p).toBallChart
  have hc : Pairwise fun p q =>
      Disjoint ((c p).chart '' closedBall (0 : E3) 2) ((c q).chart '' closedBall (0 : E3) 2) :=
    pairwise_disjoint_incidenceChart_image N endpoint chart v hdisj
  have hK : {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉
      ⋃ p, flagMap N endpoint chart p '' ball (0 : E3) 1} =
      (⋃ p, (c p).chart '' ball (0 : E3) 1)ᶜ := by
    ext x
    exact not_congr (sigma_mem_flag_image_union_iff N endpoint chart v (ball (0 : E3) 1) x)
  have hboundary (x : (N v).Carrier) :
      x ∈ ⋃ p, (c p).chart '' sphere (0 : E3) 1 ↔
        (⟨v, x⟩ : Σ v, (N v).Carrier) ∈ ⋃ p, flagMap N endpoint chart p '' sphere (0 : E3) 1 :=
    (sigma_mem_flag_image_union_iff N endpoint chart v (sphere (0 : E3) 1) x).symm
  change ∃ C : SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉
      ⋃ p, flagMap N endpoint chart p '' ball (0 : E3) 1},
    ∀ x : ↥{x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉
      ⋃ p, flagMap N endpoint chart p '' ball (0 : E3) 1},
      C.ambientChart x x.val 0 = 0 ↔
        (⟨v, x.val⟩ : Σ v, (N v).Carrier) ∈ ⋃ p, flagMap N endpoint chart p '' sphere (0 : E3) 1
  rw [hK]
  obtain ⟨C, hC⟩ := BallChart.exists_smoothBoundaryAtlas_ball_complement c hc
  exact ⟨C, fun x => (hC x).trans (hboundary x.val)⟩

include hdisj in
theorem exists_isManifold_puncturedFactor (v : V) :
    ∃ charts : ChartedSpace (EuclideanHalfSpace 3) (PuncturedFactor N endpoint chart v),
      let _ := charts
      IsManifold (𝓡∂ 3) ∞ (PuncturedFactor N endpoint chart v) ∧
        ContMDiff (𝓡∂ 3) (𝓡 3) ∞
          (Subtype.val : PuncturedFactor N endpoint chart v → (N v).Carrier) ∧
        ∀ x : PuncturedFactor N endpoint chart v,
          (𝓡∂ 3).IsBoundaryPoint x ↔
            (⟨v, x.val⟩ : Σ v, (N v).Carrier) ∈ ⋃ p, flagMap N endpoint chart p '' sphere (0 : E3) 1 := by
  obtain ⟨C, hC⟩ := exists_smoothBoundaryAtlas_puncturedFactor N endpoint chart hdisj v
  exact ⟨C.toChartedSpace, C.isManifold, C.contMDiff_subtype_val,
    fun x => (C.isBoundaryPoint_iff x).trans (hC x)⟩

end DifferentialGeometry.Topology.PairedBallGluing
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PairedBallPuncturedAtlas.lean ======
