-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Convex/SegmentInterior.lean, DifferentialGeometry/Topology/Manifold/AnnulusCoreSmoothing.lean, DifferentialGeometry/Topology/PiecewiseLinear/SimplicialFaceSeparation.lean, DifferentialGeometry/Topology/PlanarJordan/SegmentCoordinates.lean, DifferentialGeometry/Topology/Manifold/SurfaceSegmentFamilySmoothing.lean, DifferentialGeometry/Topology/Manifold/SurfacePointSmoothingMapsTo.lean, DifferentialGeometry/Topology/Manifold/SurfaceSimplicialSkeleton.lean, DifferentialGeometry/Topology/Manifold/SurfaceTriangulationSmoothing.lean, DifferentialGeometry/Topology/Manifold/SphereDiffeomorph.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryComplexPLCellAttachmentZero.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundarySphereComponent.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundarySurfaceEmbedding.lean, DifferentialGeometry/Topology/PiecewiseLinear/SmoothAnnulusCollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/IsSmoothHandleStageAdjunctionTwo.lean, DifferentialGeometry/Topology/PiecewiseLinear/IsSmoothHandleStageAdjunctionZero.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphereBandChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceAnnulusShrink.lean, DifferentialGeometry/Topology/PiecewiseLinear/SmoothAnnulusTaming.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceDiskMove.lean, DifferentialGeometry/Topology/PiecewiseLinear/SmoothBoundaryDisksTaming.lean, DifferentialGeometry/Topology/PiecewiseLinear/RelativeBoundaryGluing.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLSmoothingCompact.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Topology
import Submission.DG.Topology.Manifold.SurfaceSegmentSupport
import Submission.DG.Topology.PiecewiseLinear.Barycentric
import Mathlib.Geometry.Manifold.Diffeomorph
import Submission.DG.Topology.PlanarJordan.PlanarArcSmoothing
import Submission.DG.Topology.Manifold.SurfacePointSmoothing
import Submission.DG.Topology.Manifold.SurfaceTriangleReplacement
import Submission.DG.Topology.PiecewiseLinear.SimplexBoundary
import Submission.DG.Topology.PiecewiseLinear.Combinatorial
import Submission.DG.Topology.PiecewiseLinear.SphereChartTriangulation
import Submission.DG.Topology.PiecewiseLinear.BallStarring
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodHandleFiltration
import Submission.DG.Topology.PiecewiseLinear.CellMapTriangulation
import Submission.DG.Topology.PiecewiseLinear.SubcomplexNhdsWithin
import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.DG.Topology.InvarianceOfDomainManifold
import Submission.DG.Topology.Simplex.NormedBall
import Submission.DG.Topology.PiecewiseLinear.Polyhedron
import Submission.DG.Geometry.Boundary.Manifold.Basic
import Submission.DG.Geometry.Boundary.Model.EuclideanHalfSpace
import Submission.DG.Topology.PiecewiseLinear.AnnulusTamingSteps
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Submission.DG.Topology.Manifold.Boundary.DefiningCollar
import Submission.DG.Topology.Manifold.BoundaryCollar.Diffeomorph
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Topology.Manifold.SphereDirection
import Submission.DG.Topology.PiecewiseLinear.TwoHandleModelAttachment
import Submission.DG.Topology.PiecewiseLinear.IsSmoothHandleStageAdjunctionOne
import Submission.DG.Topology.Cell.Coordinates
import Submission.DG.Topology.Handle.Manifold
import Submission.DG.Topology.Handle.SmoothStage
import Submission.DG.Topology.Manifold.ClosedBall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Submission.DG.Topology.PiecewiseLinear.SurfaceDiskShrink
import Submission.DG.Topology.PiecewiseLinear.BoundaryIsotopyExtension
import Submission.DG.Topology.Homeomorph.Alexander
import Submission.DG.Topology.Homeomorph.JordanDiskMove
import Submission.DG.Topology.PiecewiseLinear.PrismAnnulusChart
import Submission.DG.Topology.PiecewiseLinear.SphereGluing
import Submission.DG.Topology.PiecewiseLinear.SphereInclusion
import Submission.DG.Topology.PiecewiseLinear.SubcomplexComplementLink
import Submission.DG.Topology.PiecewiseLinear.PrismBoundary
import Submission.DG.Topology.PiecewiseLinear.Smoothing
import Submission.DG.Topology.PiecewiseLinear.IsSmoothHandleStageAdjunctionThree
import Submission.DG.Topology.PiecewiseLinear.Exhaustion
import Submission.DG.Topology.PiecewiseLinear.PieceParametrization
import Submission.DG.Topology.PiecewiseLinear.BoundaryInvariance
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubdivision
import Submission.DG.Topology.Manifold.InteriorAtlas

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Convex/SegmentInterior.lean ======
section


open Set

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

theorem Convex.openSegment_subset_interior_or_disjoint {C : Set E} (hC : Convex 𝕜 C)
    {p q : E} (hp : p ∈ C) (hq : q ∈ C) :
    openSegment 𝕜 p q ⊆ interior C ∨ Disjoint (openSegment 𝕜 p q) (interior C) := by
  by_cases hmeet : (openSegment 𝕜 p q ∩ interior C).Nonempty
  · obtain ⟨z, hz, hzC⟩ := hmeet
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t, -, rfl⟩ := hz
    exact Or.inl ((openSegment_subset_union p q ⟨t, rfl⟩).trans
      (insert_subset_iff.mpr ⟨hzC, union_subset
        (hC.openSegment_self_interior_subset_interior hp hzC)
        (hC.openSegment_interior_self_subset_interior hzC hq)⟩))
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hmeet))
end
-- ====== end DifferentialGeometry/Analysis/Convex/SegmentInterior.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/AnnulusCoreSmoothing.lean ======
section


open Set Metric Filter Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Manifold

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PlanarJordan

theorem det_fderiv_ne_zero_of_eventually_leftInverse {f g : Plane → Plane} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    LinearMap.det (fderiv ℝ f x : Plane →ₗ[ℝ] Plane) ≠ 0 := by
  have h1 : fderiv ℝ (g ∘ f) x = ContinuousLinearMap.id ℝ Plane := by
    have hev : g ∘ f =ᶠ[𝓝 x] id := h
    rw [hev.fderiv_eq, fderiv_id]
  rw [fderiv_comp x hg hf] at h1
  have hd : LinearMap.det (((fderiv ℝ g (f x)).comp (fderiv ℝ f x) : Plane →L[ℝ] Plane) :
      Plane →ₗ[ℝ] Plane) = 1 := by
    rw [h1, ContinuousLinearMap.coe_id, LinearMap.det_id]
  change LinearMap.det ((fderiv ℝ g (f x) : Plane →ₗ[ℝ] Plane).comp
    (fderiv ℝ f x : Plane →ₗ[ℝ] Plane)) = 1 at hd
  rw [LinearMap.det_comp] at hd
  intro h0
  rw [h0, mul_zero] at hd
  exact zero_ne_one hd

theorem contDiffOn_chart_comp_of_mem_maximalAtlas {S : Type*} [TopologicalSpace S]
    [ChartedSpace Plane S] {c : OpenPartialHomeomorph Plane S}
    (hc : c.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S) {b : OpenPartialHomeomorph S Plane}
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S) :
    ContDiffOn ℝ ∞ (fun v => b (c v)) (c.source ∩ c ⁻¹' b.source) ∧
      ∀ v ∈ c.source ∩ c ⁻¹' b.source,
        LinearMap.det (fderiv ℝ (fun v => b (c v)) v : Plane →ₗ[ℝ] Plane) ≠ 0 := by
  have hcs : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ c c.source := by
    have := contMDiffOn_symm_of_mem_maximalAtlas hc
    rwa [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_target] at this
  have hcsi : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ c.symm c.target :=
    contMDiffOn_of_mem_maximalAtlas hc
  have hb1 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ b b.source :=
    contMDiffOn_of_mem_maximalAtlas hb
  have hb2 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ b.symm b.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hb
  have hU : IsOpen (c.source ∩ c ⁻¹' b.source) := c.isOpen_inter_preimage b.open_source
  have hf : ContDiffOn ℝ ∞ (fun v => b (c v)) (c.source ∩ c ⁻¹' b.source) :=
    contMDiffOn_iff_contDiffOn.mp (hb1.comp (hcs.mono inter_subset_left) fun v hv => hv.2)
  refine ⟨hf, fun v hv => ?_⟩
  have hg : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (fun w => c.symm (b.symm w)) (b (c v)) := by
    have h1 : b.symm (b (c v)) = c v := b.left_inv hv.2
    have h2 := hcsi.contMDiffAt (c.open_target.mem_nhds (c.map_source hv.1))
    rw [← h1] at h2
    exact h2.comp _ (hb2.contMDiffAt (b.open_target.mem_nhds (b.map_source hv.2)))
  refine det_fderiv_ne_zero_of_eventually_leftInverse
    ((hf.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp))
    ((contMDiffAt_iff_contDiffAt.mp hg).differentiableAt (by simp)) ?_
  filter_upwards [hU.mem_nhds hv] with w hw
  rw [b.left_inv hw.2, c.left_inv hw.1]

theorem contDiffOn_comp_sub_const_of_det {φ : Plane → Plane} {U V : Set Plane} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U)
    (hdet : ∀ w ∈ U, LinearMap.det (fderiv ℝ φ w : Plane →ₗ[ℝ] Plane) ≠ 0) (q : Plane)
    (hV : ∀ z ∈ V, z - q ∈ U) :
    ContDiffOn ℝ ∞ (fun z => φ (z - q)) V ∧
      ∀ z ∈ V, LinearMap.det (fderiv ℝ (fun z => φ (z - q)) z : Plane →ₗ[ℝ] Plane) ≠ 0 := by
  refine ⟨hφ.comp (contDiff_id.sub contDiff_const).contDiffOn hV, fun z hz => ?_⟩
  have hg : DifferentiableAt ℝ (fun z : Plane => z - q) z :=
    differentiableAt_id.sub_const q
  have hdg : LinearMap.det (fderiv ℝ (fun z : Plane => z - q) z : Plane →ₗ[ℝ] Plane) ≠ 0 := by
    rw [fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact one_ne_zero
  exact det_fderiv_comp_ne_zero (f := φ) (g := fun z : Plane => z - q) hg
    ((hφ.contDiffAt (hU.mem_nhds (hV z hz))).differentiableAt (by simp)) hdg (hdet _ (hV z hz))

theorem contDiffOn_det_congr {f g : Plane → Plane} {V : Set Plane} (hV : IsOpen V)
    (hfg : ∀ z ∈ V, f z = g z) (hg : ContDiffOn ℝ ∞ g V)
    (hdet : ∀ z ∈ V, LinearMap.det (fderiv ℝ g z : Plane →ₗ[ℝ] Plane) ≠ 0) :
    ContDiffOn ℝ ∞ f V ∧ ∀ z ∈ V, LinearMap.det (fderiv ℝ f z : Plane →ₗ[ℝ] Plane) ≠ 0 := by
  refine ⟨hg.congr hfg, fun z hz => ?_⟩
  have hev : f =ᶠ[𝓝 z] g := Filter.eventuallyEq_of_mem (hV.mem_nhds hz) hfg
  rw [hev.fderiv_eq]
  exact hdet z hz

theorem planeAbs_lt_of_mem_ball {z x : Plane} {ε : ℝ} (hz : z ∈ ball x ε) :
    |z 0 - x 0| < ε ∧ |z 1 - x 1| < ε :=
  ⟨lt_of_le_of_lt (planeAbsSub_le_dist z x 0) (mem_ball.mp hz),
    lt_of_le_of_lt (planeAbsSub_le_dist z x 1) (mem_ball.mp hz)⟩

theorem mem_ball_of_abs_add_abs_lt {w q : Plane} {r : ℝ} (hw : |w 0 - q 0| + |w 1 - q 1| < r) :
    w ∈ ball q r := by
  rw [mem_ball]
  exact lt_of_le_of_lt (planeDist_le_abs_add_abs _ _) hw

theorem polarStripMap_mk_add_shift {n : ℕ} {α : ℝ} (hnα : (n : ℝ) * α = 2 * Real.pi) {k : ℕ}
    (hk : k < n) (v : Plane) :
    polarStripMap (Plane.mk (α * k) 0 + v) =
      polarStripMap (Plane.mk (α * ((k + 1) % n : ℕ)) 0 + (v - Plane.mk α 0)) := by
  rcases lt_or_ge (k + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    congr 1
    ext i
    fin_cases i
    · change α * (k : ℝ) + v 0 = α * ((k + 1 : ℕ) : ℝ) + (v 0 - α)
      push_cast
      ring
    · change (0 : ℝ) + v 1 = 0 + (v 1 - 0)
      ring
  · have hk1 : k + 1 = n := by omega
    rw [hk1, Nat.mod_self]
    have hkR : (k : ℝ) + 1 = n := by exact_mod_cast hk1
    have e1 : Plane.mk (α * k) 0 + v =
        Plane.mk ((v 0 - α) + 2 * Real.pi * ((1 : ℤ) : ℝ)) (v 1) := by
      ext i
      fin_cases i
      · change α * (k : ℝ) + v 0 = (v 0 - α) + 2 * Real.pi * ((1 : ℤ) : ℝ)
        push_cast
        rw [← hnα, ← hkR]
        ring
      · change (0 : ℝ) + v 1 = v 1
        ring
    have e2 : Plane.mk (α * ((0 : ℕ) : ℝ)) 0 + (v - Plane.mk α 0) = Plane.mk (v 0 - α) (v 1) := by
      ext i
      fin_cases i
      · change α * ((0 : ℕ) : ℝ) + (v 0 - α) = v 0 - α
        simp
      · change (0 : ℝ) + (v 1 - 0) = v 1
        ring
    rw [e1, e2, polarStripMap_add_two_pi_mul]

theorem exists_isotopy_smooth_polar_arc {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] (Φ : OpenPartialHomeomorph Plane S)
    (hΦ : {x : Plane | 1 < ‖x‖ ∧ ‖x‖ < 2} ⊆ Φ.source) (J₁ : S ≃ₜ S) {a α r₀ r₁ lam : ℝ}
    (hα1 : α < 1) (hr₁ : 0 < r₁) (hr₁α : r₁ * 8 ≤ α) (hr₀lam : r₀ * 8 ≤ lam)
    (hαlam : α * 4 ≤ lam)
    (hmove : ∀ y : Plane, |y 1| < 1 / 2 → ∃ y' : Plane, dist y' y < 2 * r₀ ∧ |y' 1| < 1 / 2 ∧
      J₁ (Φ (polarStripMap y)) = Φ (polarStripMap y'))
    (b : OpenPartialHomeomorph S Plane) (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S)
    (hbleb : ∀ y ∈ ball (Plane.mk (a + α / 2) 0) lam, Φ (polarStripMap y) ∈ b.source)
    (cL cR : OpenPartialHomeomorph Plane S)
    (hcL : cL.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S)
    (hcR : cR.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S)
    (hcLs : ball (0 : Plane) r₁ ⊆ cL.source) (hcRs : ball (0 : Plane) r₁ ⊆ cR.source)
    (hcLe : ∀ v ∈ ball (0 : Plane) r₁, J₁ (Φ (polarStripMap (Plane.mk a 0 + v))) = cL v)
    (hcRe : ∀ v ∈ ball (Plane.mk α 0) r₁,
      J₁ (Φ (polarStripMap (Plane.mk a 0 + v))) = cR (v - Plane.mk α 0)) :
    ∃ κ : OpenPartialHomeomorph Plane S,
      planeRect (r₁ / 2 - 3 * (r₁ / 16)) (α - r₁ / 2 + 3 * (r₁ / 16)) (-(r₁ / 16)) (r₁ / 16) ⊆
        κ.source ∧
      (∀ v ∈ κ.source, κ v = J₁ (Φ (polarStripMap (Plane.mk a 0 + v)))) ∧
      ∃ ρ > 0, ρ ≤ r₁ / 16 ∧ ∃ δ > 0, δ < r₁ / 16 ∧ ∃ h : Plane ≃ₜ Plane,
        (∀ v : Plane, |v 1| < δ → (v 0 ≤ r₁ / 2 - ρ ∨ α - r₁ / 2 + ρ ≤ v 0) → h v = v) ∧
        (∀ v ∈ planeOpenRect (r₁ / 2 - 3 * ρ) (α - r₁ / 2 + 3 * ρ) (-δ) δ, κ (h v) ∈ b.source) ∧
        ContDiffOn ℝ ∞ (fun v => b (κ (h v)))
          (planeOpenRect (r₁ / 2 - 3 * ρ) (α - r₁ / 2 + 3 * ρ) (-δ) δ) ∧
        (∀ v ∈ planeOpenRect (r₁ / 2 - 3 * ρ) (α - r₁ / 2 + 3 * ρ) (-δ) δ,
          LinearMap.det (fderiv ℝ (fun v => b (κ (h v))) v : Plane →ₗ[ℝ] Plane) ≠ 0) ∧
        ∃ G : ℝ → S ≃ₜ S, Continuous (fun q : ℝ × S => G q.1 q.2) ∧
          Continuous (fun q : ℝ × S => (G q.1).symm q.2) ∧ G 0 = Homeomorph.refl S ∧
          (∀ t, EqOn (G t) id (κ '' planeRect (r₁ / 2 - 3 * (r₁ / 16))
            (α - r₁ / 2 + 3 * (r₁ / 16)) (-(r₁ / 16)) (r₁ / 16))ᶜ) ∧
          ∀ v ∈ κ.source, G 1 (κ v) = κ (h v) := by
  have hannu : ∀ u : Plane, |u 1| < 1 / 2 → polarStripMap u ∈ Φ.source := by
    intro u hu
    apply hΦ
    change 1 < ‖polarStripMap u‖ ∧ ‖polarStripMap u‖ < 2
    rw [abs_lt] at hu
    rw [norm_polarStripMap, abs_of_pos (by linarith : 0 < 3 / 2 + u 1)]
    exact ⟨by linarith, by linarith⟩
  let Φ₁ := Φ.trans J₁.toOpenPartialHomeomorph
  have hΦ₁s : {x : Plane | 1 < ‖x‖ ∧ ‖x‖ < 2} ⊆ Φ₁.source := by
    intro x hx
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hΦ hx, mem_univ _⟩
  obtain ⟨κ, hκs, hκe⟩ := exists_polarStrip_chart Φ₁ hΦ₁s (Plane.mk a 0) rfl
  have hκJ : ∀ v ∈ κ.source, κ v = J₁ (Φ (polarStripMap (Plane.mk a 0 + v))) := hκe
  have hp1 : ∀ v : Plane, (Plane.mk a 0 + v) 1 = v 1 := fun v => by
    change 0 + v 1 = v 1
    rw [zero_add]
  have hR₀κ : planeRect (r₁ / 2 - 3 * (r₁ / 16)) (α - r₁ / 2 + 3 * (r₁ / 16)) (-(r₁ / 16))
      (r₁ / 16) ⊆ κ.source := by
    intro v hv
    rw [hκs]
    exact ⟨by linarith [hv.1], by linarith [hv.2.1], by linarith [hv.2.2.1],
      by linarith [hv.2.2.2]⟩
  have hRb : ∀ v ∈ planeRect (r₁ / 2 - 3 * (r₁ / 16)) (α - r₁ / 2 + 3 * (r₁ / 16))
      (-(r₁ / 16)) (r₁ / 16), κ v ∈ b.source := by
    intro v hv
    have hv0 : r₁ / 2 - 3 * (r₁ / 16) ≤ v 0 := hv.1
    have hv0' : v 0 ≤ α - r₁ / 2 + 3 * (r₁ / 16) := hv.2.1
    have hv1 : |v 1| ≤ r₁ / 16 := abs_le.mpr ⟨hv.2.2.1, hv.2.2.2⟩
    have hy1 : |(Plane.mk a 0 + v) 1| < 1 / 2 := by
      rw [hp1]
      linarith
    obtain ⟨y', hy'd, -, hy'e⟩ := hmove (Plane.mk a 0 + v) hy1
    rw [hκJ v (hR₀κ hv), hy'e]
    refine hbleb y' ?_
    rw [mem_ball]
    have hc : dist (Plane.mk a 0 + v) (Plane.mk (a + α / 2) 0) ≤ α / 2 + r₁ / 16 := by
      refine (planeDist_le_abs_add_abs _ _).trans ?_
      have e0 : (Plane.mk a 0 + v) 0 - (Plane.mk (a + α / 2) 0) 0 = v 0 - α / 2 := by
        change a + v 0 - (a + α / 2) = v 0 - α / 2
        ring
      have e1 : (Plane.mk a 0 + v) 1 - (Plane.mk (a + α / 2) 0) 1 = v 1 := by
        rw [hp1]
        change v 1 - 0 = v 1
        ring
      rw [e0, e1]
      have : |v 0 - α / 2| ≤ α / 2 := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    calc dist y' (Plane.mk (a + α / 2) 0)
        ≤ dist y' (Plane.mk a 0 + v) + dist (Plane.mk a 0 + v) (Plane.mk (a + α / 2) 0) :=
          dist_triangle _ _ _
      _ < 2 * r₀ + (α / 2 + r₁ / 16) := add_lt_add_of_lt_of_le hy'd hc
      _ ≤ lam := by linarith
  have hinR : ∀ τ : ℝ, 5 * r₁ / 16 ≤ τ - r₁ / 16 → τ + r₁ / 16 ≤ α - 5 * r₁ / 16 →
      ∀ v ∈ ball (Plane.mk τ 0) (r₁ / 16), v ∈ planeRect (r₁ / 2 - 3 * (r₁ / 16))
        (α - r₁ / 2 + 3 * (r₁ / 16)) (-(r₁ / 16)) (r₁ / 16) := by
    intro τ h1 h2 v hv
    obtain ⟨hv0, hv1⟩ := planeAbs_lt_of_mem_ball hv
    change |v 0 - τ| < r₁ / 16 at hv0
    change |v 1 - 0| < r₁ / 16 at hv1
    rw [sub_zero, abs_lt] at hv1
    rw [abs_lt] at hv0
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hleft : ContDiffOn ℝ ∞ (fun v => b (κ v)) (ball (Plane.mk (r₁ / 2) 0) (r₁ / 16)) ∧
      ∀ v ∈ ball (Plane.mk (r₁ / 2) 0) (r₁ / 16),
        LinearMap.det (fderiv ℝ (fun v => b (κ v)) v : Plane →ₗ[ℝ] Plane) ≠ 0 := by
    obtain ⟨hTs, hTd⟩ := contDiffOn_chart_comp_of_mem_maximalAtlas hcL hb
    have hball : ∀ v ∈ ball (Plane.mk (r₁ / 2) 0) (r₁ / 16), v ∈ ball (0 : Plane) r₁ := by
      intro v hv
      obtain ⟨hv0, hv1⟩ := planeAbs_lt_of_mem_ball hv
      change |v 0 - r₁ / 2| < r₁ / 16 at hv0
      change |v 1 - 0| < r₁ / 16 at hv1
      refine mem_ball_of_abs_add_abs_lt ?_
      change |v 0 - 0| + |v 1 - 0| < r₁
      simp only [sub_zero] at hv1 ⊢
      rw [abs_lt] at hv0
      rw [abs_of_pos (by linarith : (0 : ℝ) < v 0)]
      linarith
    have hmem : ∀ v ∈ ball (Plane.mk (r₁ / 2) 0) (r₁ / 16), v ∈ cL.source ∩ cL ⁻¹' b.source := by
      intro v hv
      have hvR := hinR (r₁ / 2) (by linarith) (by linarith) v hv
      refine ⟨hcLs (hball v hv), ?_⟩
      have := hRb v hvR
      rw [hκJ v (hR₀κ hvR), hcLe v (hball v hv)] at this
      exact this
    refine contDiffOn_det_congr isOpen_ball (fun v hv => ?_) (hTs.mono hmem)
      fun v hv => hTd v (hmem v hv)
    have hvR := hinR (r₁ / 2) (by linarith) (by linarith) v hv
    change b (κ v) = b (cL v)
    rw [hκJ v (hR₀κ hvR), hcLe v (hball v hv)]
  have hright : ContDiffOn ℝ ∞ (fun v => b (κ v)) (ball (Plane.mk (α - r₁ / 2) 0) (r₁ / 16)) ∧
      ∀ v ∈ ball (Plane.mk (α - r₁ / 2) 0) (r₁ / 16),
        LinearMap.det (fderiv ℝ (fun v => b (κ v)) v : Plane →ₗ[ℝ] Plane) ≠ 0 := by
    obtain ⟨hTs, hTd⟩ := contDiffOn_chart_comp_of_mem_maximalAtlas hcR hb
    have hUo : IsOpen (cR.source ∩ cR ⁻¹' b.source) := cR.isOpen_inter_preimage b.open_source
    have hball : ∀ v ∈ ball (Plane.mk (α - r₁ / 2) 0) (r₁ / 16),
        v ∈ ball (Plane.mk α 0) r₁ ∧ v - Plane.mk α 0 ∈ ball (0 : Plane) r₁ := by
      intro v hv
      obtain ⟨hv0, hv1⟩ := planeAbs_lt_of_mem_ball hv
      change |v 0 - (α - r₁ / 2)| < r₁ / 16 at hv0
      change |v 1 - 0| < r₁ / 16 at hv1
      rw [sub_zero] at hv1
      rw [abs_lt] at hv0
      have hb0 : |v 0 - α| < 9 * r₁ / 16 := by
        rw [abs_lt]
        constructor <;> linarith
      constructor
      · refine mem_ball_of_abs_add_abs_lt ?_
        change |v 0 - α| + |v 1 - 0| < r₁
        rw [sub_zero]
        linarith
      · refine mem_ball_of_abs_add_abs_lt ?_
        change |v 0 - α - 0| + |v 1 - 0 - 0| < r₁
        simp only [sub_zero]
        linarith
    have hform : ∀ v ∈ ball (Plane.mk (α - r₁ / 2) 0) (r₁ / 16), κ v = cR (v - Plane.mk α 0) := by
      intro v hv
      have hvR := hinR (α - r₁ / 2) (by linarith) (by linarith) v hv
      rw [hκJ v (hR₀κ hvR)]
      exact hcRe v (hball v hv).1
    have hmem : ∀ v ∈ ball (Plane.mk (α - r₁ / 2) 0) (r₁ / 16),
        v - Plane.mk α 0 ∈ cR.source ∩ cR ⁻¹' b.source := by
      intro v hv
      have hvR := hinR (α - r₁ / 2) (by linarith) (by linarith) v hv
      refine ⟨hcRs (hball v hv).2, ?_⟩
      have := hRb v hvR
      rw [hform v hv] at this
      exact this
    obtain ⟨h1, h2⟩ := contDiffOn_comp_sub_const_of_det hUo hTs hTd (Plane.mk α 0) hmem
    exact contDiffOn_det_congr isOpen_ball (fun v hv => by rw [hform v hv]) h1 h2
  obtain ⟨ρ, hρ, hρr, δ, hδ, hδW, h, hends, hmaps, hsm, hdet, G, hGc, hGi, hG0, hGfix, hGκ⟩ :=
    exists_isotopy_smooth_arc_chart κ b (by positivity : (0 : ℝ) < r₁ / 16)
      (by positivity : (0 : ℝ) < r₁ / 16) (by linarith) hR₀κ hRb hleft.1 hright.1 hleft.2
      hright.2
  exact ⟨κ, hR₀κ, hκJ, ρ, hρ, hρr, δ, hδ, hδW, h, hends, hmaps, hsm, hdet, G, hGc, hGi, hG0,
    hGfix, hGκ⟩

theorem fin_eq_of_mul_add_eq {n : ℕ} {α : ℝ} (hα : 0 < α) (hnα : (n : ℝ) * α = 2 * Real.pi)
    (j k : Fin n) (m : ℤ) (s : ℝ) (hs : |s| < α)
    (h : α * (j : ℕ) + s = α * (k : ℕ) + 2 * Real.pi * m) : j = k ∧ m = 0 := by
  have hkey : |((j : ℕ) : ℝ) - (k : ℕ) - n * m| < 1 := by
    have heq : α * (((j : ℕ) : ℝ) - (k : ℕ) - n * m) = -s := by
      rw [← hnα] at h
      linarith
    have hb : |α * (((j : ℕ) : ℝ) - (k : ℕ) - n * m)| < α := by
      rw [heq, abs_neg]
      exact hs
    rw [abs_mul, abs_of_pos hα] at hb
    nlinarith [abs_nonneg (((j : ℕ) : ℝ) - (k : ℕ) - n * m)]
  obtain ⟨h1, h2⟩ := eq_and_eq_zero_of_abs_sub_lt j.2 k.2 hkey
  exact ⟨Fin.ext h1, h2⟩

theorem polarBand_exists_local_chart {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
    (F : OpenPartialHomeomorph Plane S) (E : Plane → S) (A : S → S)
    (hFE : ∀ z, F (polarStripMap z) = A (E z)) {n : ℕ} {α r₁ δ : ℝ} (hα : 0 < α)
    (hnα : (n : ℝ) * α = 2 * Real.pi) (hr₁α : r₁ * 8 ≤ α) (hδr : δ ≤ r₁ / 8)
    (cJ : Fin n → OpenPartialHomeomorph Plane S)
    (hcJmax : ∀ k, (cJ k).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S)
    (hcJs : ∀ k, ball (0 : Plane) r₁ ⊆ (cJ k).source)
    (hcJe : ∀ (k : Fin n), ∀ v ∈ ball (0 : Plane) r₁,
      E (Plane.mk (α * (k : ℕ)) 0 + v) = cJ k v)
    (hshift : ∀ (k : Fin n) (v : Plane), E (Plane.mk (α * (k : ℕ)) 0 + v) =
      E (Plane.mk (α * (((k : ℕ) + 1) % n : ℕ)) 0 + (v - Plane.mk α 0)))
    (κ : Fin n → Plane → S) (b : Fin n → OpenPartialHomeomorph S Plane)
    (hbmax : ∀ k, b k ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S) (ρ δa : Fin n → ℝ)
    (h : Fin n → Plane → Plane) (hρ : ∀ k, 0 < ρ k) (hρr : ∀ k, ρ k ≤ r₁ / 16)
    (hδa : ∀ k, δ ≤ δa k) (hδaW : ∀ k, δa k < r₁ / 16)
    (hκE : ∀ (k : Fin n), ∀ v ∈ planeRect (r₁ / 2 - 3 * (r₁ / 16)) (α - r₁ / 2 + 3 * (r₁ / 16))
      (-(r₁ / 16)) (r₁ / 16), κ k v = E (Plane.mk (α * (k : ℕ)) 0 + v))
    (hAκ : ∀ (k : Fin n), ∀ v ∈ planeRect (r₁ / 2 - 3 * (r₁ / 16)) (α - r₁ / 2 + 3 * (r₁ / 16))
      (-(r₁ / 16)) (r₁ / 16), A (κ k v) = κ k (h k v))
    (hends : ∀ (k : Fin n) (v : Plane), |v 1| < δa k →
      (v 0 ≤ r₁ / 2 - ρ k ∨ α - r₁ / 2 + ρ k ≤ v 0) → h k v = v)
    (hmaps : ∀ (k : Fin n), ∀ v ∈ planeOpenRect (r₁ / 2 - 3 * ρ k) (α - r₁ / 2 + 3 * ρ k)
      (-δa k) (δa k), κ k (h k v) ∈ (b k).source)
    (hsm : ∀ k : Fin n, ContDiffOn ℝ ∞ (fun v => b k (κ k (h k v)))
      (planeOpenRect (r₁ / 2 - 3 * ρ k) (α - r₁ / 2 + 3 * ρ k) (-δa k) (δa k)))
    (hdet : ∀ (k : Fin n), ∀ v ∈ planeOpenRect (r₁ / 2 - 3 * ρ k) (α - r₁ / 2 + 3 * ρ k)
      (-δa k) (δa k), LinearMap.det
        (fderiv ℝ (fun v => b k (κ k (h k v))) v : Plane →ₗ[ℝ] Plane) ≠ 0)
    (hfix : ∀ z : Plane, |z 1| < δ → (∀ (j : Fin n) (v : Plane),
      v ∈ planeRect (r₁ / 2 - 3 * (r₁ / 16)) (α - r₁ / 2 + 3 * (r₁ / 16)) (-(r₁ / 16))
        (r₁ / 16) → |v 1| < δ → ∀ m : ℤ, α * (j : ℕ) + v 0 = z 0 + 2 * Real.pi * m →
          h j v = v) → A (E z) = E z) :
    ∀ x : Plane, x 0 ∈ Ico 0 (2 * Real.pi) → |x 1| < δ → ∃ V : Set Plane, IsOpen V ∧
      x ∈ V ∧ (∀ z ∈ V, |z 1| < δ) ∧ ∃ bb ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S,
        (∀ z ∈ V, F (polarStripMap z) ∈ bb.source) ∧
        ContDiffOn ℝ ∞ (fun z => bb (F (polarStripMap z))) V ∧
        ∀ z ∈ V, LinearMap.det
          (fderiv ℝ (fun z => bb (F (polarStripMap z))) z : Plane →ₗ[ℝ] Plane) ≠ 0 := by
  intro x hx0 hx1
  have hxa : 0 ≤ x 0 / α := div_nonneg hx0.1 hα.le
  obtain ⟨kF, hkx, hxk⟩ : ∃ kF : Fin n, α * (kF : ℕ) ≤ x 0 ∧ x 0 < α * (kF : ℕ) + α := by
    refine ⟨⟨⌊x 0 / α⌋₊, ?_⟩, ?_, ?_⟩
    · rw [Nat.floor_lt hxa, div_lt_iff₀ hα, hnα]
      exact hx0.2
    · have := Nat.floor_le hxa
      rw [le_div_iff₀ hα] at this
      change α * (⌊x 0 / α⌋₊ : ℝ) ≤ x 0
      linarith
    · have := Nat.lt_floor_add_one (x 0 / α)
      rw [div_lt_iff₀ hα] at this
      change x 0 < α * (⌊x 0 / α⌋₊ : ℝ) + α
      linarith
  have hρk := hρ kF
  have hρkr := hρr kF
  have hδkF := hδa kF
  have hδaWk := hδaW kF
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hx1.le
  have hαr : r₁ * 8 ≤ α := hr₁α
  have hr₁ : 0 ≤ r₁ := by
    have := hδ0.trans hδr
    linarith
  have hVδ : ∀ ε, ε ≤ δ - |x 1| → ∀ z ∈ ball x ε, |z 1| < δ := by
    intro ε hε z hz
    have h1 := (planeAbs_lt_of_mem_ball hz).2
    have h2 := abs_sub_abs_le_abs_sub (z 1) (x 1)
    linarith
  set q : Plane := Plane.mk (α * (kF : ℕ)) 0 with hqdef
  have hq0 : ∀ z : Plane, (z - q) 0 = z 0 - α * (kF : ℕ) := fun z => rfl
  have hq1 : ∀ z : Plane, (z - q) 1 = z 1 := fun z => by
    change z 1 - 0 = z 1
    rw [sub_zero]
  have hE : ∀ z : Plane, E z = E (q + (z - q)) := fun z => by rw [add_sub_cancel]
  have hR₀ : ∀ v ∈ planeRect (r₁ / 2 - 3 * (r₁ / 16)) (α - r₁ / 2 + 3 * (r₁ / 16))
      (-(r₁ / 16)) (r₁ / 16), 5 * r₁ / 16 ≤ v 0 ∧ v 0 ≤ α - 5 * r₁ / 16 := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2.1]⟩
  rcases lt_or_ge (x 0 - α * (kF : ℕ)) (r₁ / 2 - ρ kF) with hA | hA
  · obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ r₁ / 2 - ρ kF - (x 0 - α * (kF : ℕ)) ∧
        ε ≤ r₁ / 8 ∧ ε ≤ δ - |x 1| :=
      ⟨min (r₁ / 2 - ρ kF - (x 0 - α * (kF : ℕ))) (min (r₁ / 8) (δ - |x 1|)),
        lt_min (by linarith) (lt_min (by linarith) (by linarith)), min_le_left _ _,
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have hzs : ∀ z ∈ ball x ε, z - q ∈ ball (0 : Plane) r₁ ∧
        F (polarStripMap z) = cJ kF (z - q) := by
      intro z hz
      obtain ⟨hz0, -⟩ := planeAbs_lt_of_mem_ball hz
      have hzδ := hVδ ε hε3 z hz
      rw [abs_lt] at hz0
      have hzr : z - q ∈ ball (0 : Plane) r₁ := by
        refine mem_ball_of_abs_add_abs_lt ?_
        change |(z - q) 0 - 0| + |(z - q) 1 - 0| < r₁
        rw [hq0, hq1, sub_zero, sub_zero]
        have : |z 0 - α * (kF : ℕ)| < r₁ / 2 := by
          rw [abs_lt]
          constructor <;> linarith
        linarith
      refine ⟨hzr, ?_⟩
      rw [hFE, hfix z hzδ ?_, hE z]
      · exact hcJe kF _ hzr
      · intro j v hv hv1 m hm
        obtain ⟨hv0, hv0'⟩ := hR₀ v hv
        obtain ⟨hjk, hm0⟩ := fin_eq_of_mul_add_eq hα hnα j kF m (v 0 - (z 0 - α * (kF : ℕ)))
          (by
            rw [abs_lt]
            constructor
            · linarith only [hv0, hv0', hz0.1, hz0.2, hkx, hA, hε1, hε2, hε, hρk, hr₁, hαr]
            · linarith only [hv0, hv0', hz0.1, hz0.2, hkx, hA, hε1, hε2, hε, hρk, hr₁, hαr])
          (by linear_combination hm)
        rw [hjk]
        rw [hjk, hm0, Int.cast_zero, mul_zero, add_zero] at hm
        refine hends kF v (lt_of_lt_of_le hv1 hδkF) (Or.inl ?_)
        linarith only [hm, hz0.2, hε1]
    refine ⟨ball x ε, isOpen_ball, mem_ball_self hε, hVδ ε hε3, (cJ kF).symm, hcJmax kF,
      fun z hz => ?_, ?_⟩
    · rw [(hzs z hz).2]
      exact (cJ kF).map_source (hcJs kF (hzs z hz).1)
    · have hc : ContDiffOn ℝ ∞ (fun z : Plane => z - q) (ball x ε) :=
        (contDiff_id.sub contDiff_const).contDiffOn
      refine contDiffOn_det_congr isOpen_ball (fun z hz => ?_) hc fun z _ => ?_
      · change (cJ kF).symm (F (polarStripMap z)) = z - q
        rw [(hzs z hz).2]
        exact (cJ kF).left_inv (hcJs kF (hzs z hz).1)
      · rw [fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.coe_id, LinearMap.det_id]
        exact one_ne_zero
  rcases lt_or_ge (α - r₁ / 2 + ρ kF) (x 0 - α * (kF : ℕ)) with hB | hB
  · obtain ⟨k', hk'⟩ : ∃ k' : Fin n, (k' : ℕ) = ((kF : ℕ) + 1) % n :=
      ⟨⟨((kF : ℕ) + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by
        have := kF.2
        omega)⟩, rfl⟩
    obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧
        ε ≤ (x 0 - α * (kF : ℕ)) - (α - r₁ / 2 + ρ kF) ∧ ε ≤ r₁ / 8 ∧ ε ≤ δ - |x 1| :=
      ⟨min ((x 0 - α * (kF : ℕ)) - (α - r₁ / 2 + ρ kF)) (min (r₁ / 8) (δ - |x 1|)),
        lt_min (by linarith) (lt_min (by linarith) (by linarith)), min_le_left _ _,
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have hzs : ∀ z ∈ ball x ε, z - q - Plane.mk α 0 ∈ ball (0 : Plane) r₁ ∧
        F (polarStripMap z) = cJ k' (z - q - Plane.mk α 0) := by
      intro z hz
      obtain ⟨hz0, -⟩ := planeAbs_lt_of_mem_ball hz
      have hzδ := hVδ ε hε3 z hz
      rw [abs_lt] at hz0
      have hzr : z - q - Plane.mk α 0 ∈ ball (0 : Plane) r₁ := by
        refine mem_ball_of_abs_add_abs_lt ?_
        change |(z - q) 0 - α - 0| + |(z - q) 1 - 0 - 0| < r₁
        rw [hq0, hq1, sub_zero, sub_zero, sub_zero]
        have : |z 0 - α * (kF : ℕ) - α| < r₁ / 2 := by
          rw [abs_lt]
          constructor <;> linarith
        linarith
      refine ⟨hzr, ?_⟩
      rw [hFE, hfix z hzδ ?_, hE z, hshift kF]
      · have := hcJe k' _ hzr
        rw [hk'] at this
        exact this
      · intro j v hv hv1 m hm
        obtain ⟨hv0, hv0'⟩ := hR₀ v hv
        obtain ⟨hjk, hm0⟩ := fin_eq_of_mul_add_eq hα hnα j kF m (v 0 - (z 0 - α * (kF : ℕ)))
          (by
            rw [abs_lt]
            constructor
            · linarith only [hv0, hv0', hz0.1, hz0.2, hxk, hB, hε1, hε2, hε, hρk, hr₁, hαr]
            · linarith only [hv0, hv0', hz0.1, hz0.2, hxk, hB, hε1, hε2, hε, hρk, hr₁, hαr])
          (by linear_combination hm)
        rw [hjk]
        rw [hjk, hm0, Int.cast_zero, mul_zero, add_zero] at hm
        refine hends kF v (lt_of_lt_of_le hv1 hδkF) (Or.inr ?_)
        linarith only [hm, hz0.1, hε1]
    refine ⟨ball x ε, isOpen_ball, mem_ball_self hε, hVδ ε hε3, (cJ k').symm, hcJmax k',
      fun z hz => ?_, ?_⟩
    · rw [(hzs z hz).2]
      exact (cJ k').map_source (hcJs k' (hzs z hz).1)
    · have hc : ContDiffOn ℝ ∞ (fun z : Plane => z - (q + Plane.mk α 0)) (ball x ε) :=
        (contDiff_id.sub contDiff_const).contDiffOn
      refine contDiffOn_det_congr isOpen_ball (fun z hz => ?_) hc fun z _ => ?_
      · change (cJ k').symm (F (polarStripMap z)) = z - (q + Plane.mk α 0)
        rw [(hzs z hz).2, ← sub_sub]
        exact (cJ k').left_inv (hcJs k' (hzs z hz).1)
      · rw [fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.coe_id, LinearMap.det_id]
        exact one_ne_zero
  obtain ⟨ε, hε, hε1, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ kF ∧ ε ≤ δ - |x 1| :=
    ⟨min (ρ kF) (δ - |x 1|), lt_min hρk (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hzT : ∀ z ∈ ball x ε, z - q ∈ planeOpenRect (r₁ / 2 - 3 * ρ kF)
      (α - r₁ / 2 + 3 * ρ kF) (-δa kF) (δa kF) ∧ z - q ∈ planeRect (r₁ / 2 - 3 * (r₁ / 16))
        (α - r₁ / 2 + 3 * (r₁ / 16)) (-(r₁ / 16)) (r₁ / 16) := by
    intro z hz
    obtain ⟨hz0, -⟩ := planeAbs_lt_of_mem_ball hz
    have hzδ := hVδ ε hε3 z hz
    rw [abs_lt] at hz0 hzδ
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hq0]; linarith
    · rw [hq0]; linarith
    · rw [hq1]; linarith
    · rw [hq1]; linarith
    · rw [hq0]; linarith
    · rw [hq0]; linarith
    · rw [hq1]; linarith
    · rw [hq1]; linarith
  have hform : ∀ z ∈ ball x ε, F (polarStripMap z) = κ kF (h kF (z - q)) := by
    intro z hz
    rw [hFE, hE z, ← hκE kF _ (hzT z hz).2, hAκ kF _ (hzT z hz).2]
  obtain ⟨h1, h2⟩ := contDiffOn_comp_sub_const_of_det (isOpen_planeOpenRect _ _ _ _)
    (hsm kF) (hdet kF) q fun z hz => (hzT z hz).1
  refine ⟨ball x ε, isOpen_ball, mem_ball_self hε, hVδ ε hε3, b kF, hbmax kF,
    fun z hz => ?_, contDiffOn_det_congr isOpen_ball (fun z hz => ?_) h1 h2⟩
  · rw [hform z hz]
    exact hmaps kF _ (hzT z hz).1
  · change b kF (F (polarStripMap z)) = b kF (κ kF (h kF (z - q)))
    rw [hform z hz]

theorem exists_isotopy_smooth_annulus_core {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S] (Φ : OpenPartialHomeomorph Plane S)
    (hΦ : {x : Plane | 1 < ‖x‖ ∧ ‖x‖ < 2} ⊆ Φ.source) :
    ∃ G : ℝ → S ≃ₜ S, Continuous (fun p : ℝ × S => G p.1 p.2) ∧
      Continuous (fun p : ℝ × S => (G p.1).symm p.2) ∧ G 0 = Homeomorph.refl S ∧
      ∃ δ > 0, δ < 1 / 2 ∧ ∃ c : OpenPartialHomeomorph Plane S,
        c.source = {x : Plane | |‖x‖ - 3 / 2| < δ} ∧ (∀ x ∈ c.source, c x = G 1 (Φ x)) ∧
        c.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S := by
  classical
  have hannu : ∀ u : Plane, |u 1| < 1 / 2 → polarStripMap u ∈ Φ.source := by
    intro u hu
    apply hΦ
    change 1 < ‖polarStripMap u‖ ∧ ‖polarStripMap u‖ < 2
    rw [abs_lt] at hu
    rw [norm_polarStripMap, abs_of_pos (by linarith : 0 < 3 / 2 + u 1)]
    exact ⟨by linarith, by linarith⟩
  have hc1 := Schoenflies.Plane.continuous_coord 1
  have hStro : IsOpen {z : Plane | |z 1| < 1 / 2} :=
    isOpen_lt (continuous_abs.comp hc1) continuous_const
  have hEc : ContinuousOn (fun z => Φ (polarStripMap z)) {z : Plane | |z 1| < 1 / 2} :=
    Φ.continuousOn.comp contDiff_polarStripMap.continuous.continuousOn fun z hz => hannu z hz
  have hOo : ∀ x : Plane, IsOpen ({z : Plane | |z 1| < 1 / 2} ∩ (fun z => Φ (polarStripMap z)) ⁻¹'
      (chartAt Plane (Φ (polarStripMap x))).source) := fun x =>
    hEc.isOpen_inter_preimage hStro (chartAt Plane _).open_source
  have hmkc : Continuous (fun t : ℝ => Plane.mk t 0) := by
    have h1 : (fun t : ℝ => Plane.mk t 0) =
        fun t => t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      funext t
      ext i
      fin_cases i <;> simp
    rw [h1]
    exact continuous_id.smul continuous_const
  have hK₀c : IsCompact ((fun t : ℝ => Plane.mk t 0) '' Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image hmkc
  have hK₀O : (fun t : ℝ => Plane.mk t 0) '' Icc 0 (2 * Real.pi) ⊆
      ⋃ x : Plane, {z : Plane | |z 1| < 1 / 2} ∩ (fun z => Φ (polarStripMap z)) ⁻¹'
        (chartAt Plane (Φ (polarStripMap x))).source := by
    rintro _ ⟨t, -, rfl⟩
    refine mem_iUnion.mpr ⟨Plane.mk t 0, ?_, mem_chart_source Plane _⟩
    change |(0 : ℝ)| < 1 / 2
    norm_num
  obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric hK₀c hOo hK₀O
  obtain ⟨n, hn, α, hα, hnα, hα1, hαlam⟩ : ∃ n : ℕ, 0 < n ∧ ∃ α : ℝ, 0 < α ∧
      (n : ℝ) * α = 2 * Real.pi ∧ α < 1 ∧ α * 4 ≤ lam := by
    refine ⟨⌈8 * Real.pi / lam⌉₊ + 9, by omega, 2 * Real.pi / (⌈8 * Real.pi / lam⌉₊ + 9 : ℕ),
      ?_, ?_, ?_, ?_⟩
    · have : (0 : ℝ) < (⌈8 * Real.pi / lam⌉₊ + 9 : ℕ) := by positivity
      positivity
    · have : (0 : ℝ) < (⌈8 * Real.pi / lam⌉₊ + 9 : ℕ) := by positivity
      field_simp
    · have h9 : (9 : ℝ) ≤ (⌈8 * Real.pi / lam⌉₊ + 9 : ℕ) := by
        exact_mod_cast Nat.le_add_left 9 _
      rw [div_lt_one (by linarith)]
      linarith [Real.pi_lt_four]
    · have hnlam : 8 * Real.pi / lam ≤ (⌈8 * Real.pi / lam⌉₊ + 9 : ℕ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ _)
      have hpos : (0 : ℝ) < (⌈8 * Real.pi / lam⌉₊ + 9 : ℕ) := by positivity
      rw [div_le_iff₀ hlam] at hnlam
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      calc 2 * Real.pi * 4 = 8 * Real.pi := by ring
        _ ≤ (⌈8 * Real.pi / lam⌉₊ + 9 : ℕ) * lam := hnlam
        _ = lam * (⌈8 * Real.pi / lam⌉₊ + 9 : ℕ) := mul_comm _ _
  have hαeq : 2 * Real.pi / n = α := by
    rw [← hnα]
    field_simp
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀ : ℝ, r₀ = min (α / 8) (min (lam / 8) (1 / 4)) := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by
    rw [hr₀def]
    exact lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hr₀α : r₀ ≤ α / 8 := by
    rw [hr₀def]
    exact min_le_left _ _
  have hr₀lam : r₀ * 8 ≤ lam := by
    have : r₀ ≤ lam / 8 := by
      rw [hr₀def]
      exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr₀1 : r₀ ≤ 1 / 4 := by
    rw [hr₀def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨J, hJc, hJi, hJ0, hmove, r, hr, hcJ⟩ :=
    exists_isotopy_smooth_polar_junctions Φ hΦ hn hr₀ (by rw [hαeq]; exact hr₀α) hr₀1
  choose cJ hcJmax hcJs hcJe using hcJ
  rw [hαeq] at hcJe
  obtain ⟨r₁, hr₁, hr₁r, hr₁α⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r ∧ r₁ * 8 ≤ α :=
    ⟨min r r₀, lt_min hr hr₀, min_le_left _ _, by linarith [min_le_right r r₀]⟩
  have hcJs' : ∀ k, ball (0 : Plane) r₁ ⊆ (cJ k).source := fun k =>
    (ball_subset_ball hr₁r).trans (hcJs k)
  have hcJe' : ∀ (k : Fin n), ∀ v ∈ ball (0 : Plane) r₁,
      J 1 (Φ (polarStripMap (Plane.mk (α * (k : ℕ)) 0 + v))) = cJ k v := fun k v hv =>
    hcJe k v (ball_subset_ball hr₁r hv)
  have hsuccn : ∀ k : Fin n, ((k : ℕ) + 1) % n < n := fun k => Nat.mod_lt _ hn
  have hcRe : ∀ (k : Fin n), ∀ v ∈ ball (Plane.mk α 0) r₁,
      J 1 (Φ (polarStripMap (Plane.mk (α * (k : ℕ)) 0 + v))) =
        cJ ⟨((k : ℕ) + 1) % n, hsuccn k⟩ (v - Plane.mk α 0) := by
    intro k v hv
    rw [polarStripMap_mk_add_shift hnα k.2 v]
    refine hcJe' ⟨((k : ℕ) + 1) % n, hsuccn k⟩ _ ?_
    rw [mem_ball, dist_eq_norm, sub_zero, ← dist_eq_norm]
    exact hv
  have hcenter : ∀ k : Fin n, Plane.mk (α * (k : ℕ) + α / 2) 0 ∈
      (fun t : ℝ => Plane.mk t 0) '' Icc 0 (2 * Real.pi) := by
    intro k
    refine ⟨α * (k : ℕ) + α / 2, ⟨by positivity, ?_⟩, rfl⟩
    have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
    nlinarith
  have hbex : ∀ k : Fin n, ∃ x' : Plane, ball (Plane.mk (α * (k : ℕ) + α / 2) 0) lam ⊆
      {z : Plane | |z 1| < 1 / 2} ∩ (fun z => Φ (polarStripMap z)) ⁻¹'
        (chartAt Plane (Φ (polarStripMap x'))).source :=
    fun k => hleb _ (hcenter k)
  choose xb hxb using hbex
  have harc := fun k : Fin n => exists_isotopy_smooth_polar_arc Φ hΦ (J 1) (a := α * (k : ℕ))
    hα1 hr₁ hr₁α hr₀lam hαlam hmove (chartAt Plane (Φ (polarStripMap (xb k))))
    (IsManifold.chart_mem_maximalAtlas _) (fun y hy => (hxb k hy).2) (cJ k)
    (cJ ⟨((k : ℕ) + 1) % n, hsuccn k⟩) (hcJmax k) (hcJmax _) (hcJs' k) (hcJs' _) (hcJe' k)
    (hcRe k)
  choose κ hR₀κ hκJ ρ hρ hρr δa hδa hδaW h hhends hhmaps hhsm hhdet G hGc hGi hG0 hGfix hGκ
    using harc
  have hPinj : ∀ a b : Plane, |a 1| < 1 / 2 → |b 1| < 1 / 2 →
      J 1 (Φ (polarStripMap a)) = J 1 (Φ (polarStripMap b)) →
        polarStripMap a = polarStripMap b := fun a b ha hb hab =>
    Φ.injOn (hannu a ha) (hannu b hb) ((J 1).injective hab)
  have hp1 : ∀ (k : ℕ) (v : Plane), (Plane.mk (α * k) 0 + v) 1 = v 1 := fun k v => by
    change 0 + v 1 = v 1
    rw [zero_add]
  have hdisA : Pairwise fun i j => Disjoint (κ i '' planeRect (r₁ / 2 - 3 * (r₁ / 16))
      (α - r₁ / 2 + 3 * (r₁ / 16)) (-(r₁ / 16)) (r₁ / 16)) (κ j '' planeRect
        (r₁ / 2 - 3 * (r₁ / 16)) (α - r₁ / 2 + 3 * (r₁ / 16)) (-(r₁ / 16)) (r₁ / 16)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    apply hij
    have hv1 : |v 1| ≤ r₁ / 16 := abs_le.mpr ⟨hv.2.2.1, hv.2.2.2⟩
    have hw1 : |w 1| ≤ r₁ / 16 := abs_le.mpr ⟨hw.2.2.1, hw.2.2.2⟩
    rw [hκJ i v (hR₀κ i hv), hκJ j w (hR₀κ j hw)] at hwv
    have hPi := hPinj _ _ (by rw [hp1]; linarith) (by rw [hp1]; linarith) hwv
    obtain ⟨-, m, hm⟩ := polarStripMap_eq_polarStripMap
      (by rw [hp1, abs_lt]; constructor <;> linarith [abs_le.mp hw1])
      (by rw [hp1, abs_lt]; constructor <;> linarith [abs_le.mp hv1]) hPi
    change α * (j : ℕ) + w 0 = α * (i : ℕ) + v 0 + 2 * Real.pi * m at hm
    have := fin_eq_of_mul_add_eq hα hnα j i m (w 0 - v 0)
      (by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2.1, hw.1, hw.2.1])
      (by linear_combination hm)
    exact this.1.symm
  obtain ⟨Ga, hGac, hGai, hGaeq, hGafix, hGarefl⟩ :=
    Homeomorph.exists_gluing_family_of_pairwise_disjoint G _ hGc hGi (fun k t => hGfix k t)
      hdisA
  have hGa0 : Ga 0 = Homeomorph.refl S := hGarefl 0 fun k => hG0 k
  let Gt : ℝ → S ≃ₜ S := fun t => (J t).trans (Ga t)
  have hGtc : Continuous (fun q : ℝ × S => Gt q.1 q.2) :=
    hGac.comp (continuous_fst.prodMk hJc)
  have hGti : Continuous (fun q : ℝ × S => (Gt q.1).symm q.2) :=
    hJi.comp (continuous_fst.prodMk hGai)
  have hGt0 : Gt 0 = Homeomorph.refl S := by
    refine Homeomorph.ext fun y => ?_
    change Ga 0 (J 0 y) = y
    rw [hJ0, hGa0]
    rfl
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨δ, hδpos, hδk, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ k, δ ≤ δa k) ∧ δ ≤ r₁ / 8 :=
    ⟨min (Finset.univ.inf' hne δa) (r₁ / 8),
      lt_min ((Finset.lt_inf'_iff hne).mpr fun k _ => hδa k) (by positivity),
      fun k => (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ k)),
      min_le_right _ _⟩
  have hδ12 : δ < 1 / 2 := by linarith
  let F : OpenPartialHomeomorph Plane S := Φ.trans (Gt 1).toOpenPartialHomeomorph
  have hsrc : {x : Plane | |‖x‖ - 3 / 2| < δ} ⊆ F.source := by
    intro x hx
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hΦ ?_, mem_univ _⟩
    have hx' : |‖x‖ - 3 / 2| < δ := hx
    rw [abs_lt] at hx'
    exact ⟨by linarith, by linarith⟩
  have hfix : ∀ z : Plane, |z 1| < δ → (∀ (j : Fin n) (v : Plane),
      v ∈ planeRect (r₁ / 2 - 3 * (r₁ / 16)) (α - r₁ / 2 + 3 * (r₁ / 16)) (-(r₁ / 16))
        (r₁ / 16) → |v 1| < δ → ∀ m : ℤ, α * (j : ℕ) + v 0 = z 0 + 2 * Real.pi * m →
          h j v = v) → Ga 1 (J 1 (Φ (polarStripMap z))) = J 1 (Φ (polarStripMap z)) := by
    intro z hz hyp
    by_cases hin : J 1 (Φ (polarStripMap z)) ∈ ⋃ j, κ j '' planeRect (r₁ / 2 - 3 * (r₁ / 16))
        (α - r₁ / 2 + 3 * (r₁ / 16)) (-(r₁ / 16)) (r₁ / 16)
    · obtain ⟨j, v, hv, hvz⟩ := mem_iUnion.mp hin
      have hvs := hR₀κ j hv
      have hv1 : |v 1| ≤ r₁ / 16 := abs_le.mpr ⟨hv.2.2.1, hv.2.2.2⟩
      have hPi : polarStripMap (Plane.mk (α * (j : ℕ)) 0 + v) = polarStripMap z := by
        rw [hκJ j v hvs] at hvz
        exact hPinj _ _ (by rw [hp1]; linarith) (by linarith) hvz
      obtain ⟨h1, m, hm⟩ := polarStripMap_eq_polarStripMap
        (by rw [hp1, abs_lt]; constructor <;> linarith [abs_le.mp hv1])
        (by rw [abs_lt]; constructor <;> linarith [abs_lt.mp hz]) hPi
      rw [hp1] at h1
      change α * (j : ℕ) + v 0 = z 0 + 2 * Real.pi * m at hm
      rw [← hvz, hGaeq j 1 ⟨v, hv, rfl⟩, hGκ j v hvs, hyp j v hv (by rw [h1]; exact hz) m hm]
    · exact (hGafix 1).1 hin
  have hsm := polarBand_exists_local_chart F (fun z => J 1 (Φ (polarStripMap z))) (Ga 1)
    (fun z => rfl) hα hnα hr₁α hδr cJ hcJmax hcJs' hcJe'
    (fun k v => congrArg (fun y => J 1 (Φ y)) (polarStripMap_mk_add_shift hnα k.2 v))
    (fun k v => κ k v)
    (fun k => chartAt Plane (Φ (polarStripMap (xb k))))
    (fun k => IsManifold.chart_mem_maximalAtlas _) ρ δa (fun k v => h k v) hρ hρr hδk
    hδaW (fun k v hv => hκJ k v (hR₀κ k hv))
    (fun k v hv => hGaeq k 1 ⟨v, hv, rfl⟩ |>.trans (hGκ k v (hR₀κ k hv))) hhends hhmaps hhsm
    hhdet hfix
  have hBo : IsOpen {x : Plane | |‖x‖ - 3 / 2| < δ} :=
    isOpen_lt (continuous_abs.comp (continuous_norm.sub continuous_const)) continuous_const
  refine ⟨Gt, hGtc, hGti, hGt0, δ, hδpos, hδ12, F.restr {x : Plane | |‖x‖ - 3 / 2| < δ}, ?_,
    fun x _ => rfl, symm_restr_polarBand_mem_maximalAtlas F hδ12 hsrc hsm⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ hBo, inter_eq_right.mpr hsrc]

end DifferentialGeometry.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/AnnulusCoreSmoothing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SimplicialFaceSeparation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem disjoint_openSimplex_convexHull_of_not_subset
    (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : ¬s ⊆ t) :
    Disjoint (openSimplex s) (convexHull ℝ (t : Set E)) :=
  disjoint_left.mpr fun _ hxs hxt =>
    hst (face_subset_of_mem_openSimplex_of_mem_convexHull K hs ht hxs hxt)

theorem convexHull_subset_or_disjoint_openSimplex
    (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) ∨
      Disjoint (openSimplex s) (convexHull ℝ (t : Set E)) := by
  by_cases hst : s ⊆ t
  · exact Or.inl (convexHull_mono hst)
  · exact Or.inr (disjoint_openSimplex_convexHull_of_not_subset K hs ht hst)

theorem disjoint_openSimplex_convexHull_of_card_eq
    (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hcard : s.card = t.card) (hne : s ≠ t) :
    Disjoint (openSimplex s) (convexHull ℝ (t : Set E)) :=
  disjoint_openSimplex_convexHull_of_not_subset K hs ht
    (fun hst => hne (Finset.eq_of_subset_of_card_le hst hcard.ge))

theorem disjoint_openSimplex_vertices_of_one_lt_card
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E}
    (hs : s ∈ K.faces) (hcard : 1 < s.card) : Disjoint (openSimplex s) K.vertices := by
  apply disjoint_left.mpr
  intro x hxs hxv
  have hx : x ∈ convexHull ℝ (({x} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (by simp)
  have hsub := face_subset_of_mem_openSimplex_of_mem_convexHull K hs hxv hxs hx
  have h := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at h
  omega

theorem openSimplex_pair_eq_openSegment [DecidableEq E] {p q : E} (hpq : p ≠ q) :
    openSimplex ({p, q} : Finset E) = openSegment ℝ p q := by
  ext x
  constructor
  · rintro ⟨w, hw, hsum, hx⟩
    rw [Finset.sum_pair hpq] at hsum hx
    exact ⟨w p, w q, hw p (by simp), hw q (by simp), hsum, hx⟩
  · rintro ⟨a, b, ha, hb, hab, hx⟩
    refine ⟨fun y => if y = p then a else b, ?_, ?_, ?_⟩
    · intro y hy
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hy :
        y = p ∨ y = q) with rfl | rfl
      · simpa using ha
      · simpa only [ite_eq_right hpq.symm] using hb
    · simpa [Finset.sum_pair hpq, hpq.symm] using hab
    · simpa [Finset.sum_pair hpq, hpq.symm] using hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SimplicialFaceSeparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/SegmentCoordinates.lean ======
section


open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies (Plane)

theorem exists_diffeomorph_lineMap {p q : Plane} (hpq : p ≠ q) :
    ∃ D : Plane ≃ₘ[ℝ] Plane, ∀ t : ℝ,
      D (Plane.mk t 0) = AffineMap.lineMap p q t := by
  let d := q - p
  let L : Plane →L[ℝ] Plane :=
    (EuclideanSpace.proj 0).smulRight d + (EuclideanSpace.proj 1).smulRight (Plane.perp d)
  have hdet : LinearMap.det (L : Plane →ₗ[ℝ] Plane) ≠ 0 := by
    rw [det_eq_planeDet]
    have h0 : L (EuclideanSpace.single 0 1) = d := by simp [L]
    have h1 : L (EuclideanSpace.single 1 1) = Plane.perp d := by simp [L]
    rw [h0, h1, Plane.det_perp_self]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))
  let T : Plane ≃ₘ[ℝ] Plane := {
    toEquiv := Equiv.addRight p
    contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  refine ⟨(L.toContinuousLinearEquivOfDetNeZero hdet).toDiffeomorph.trans T, fun t => ?_⟩
  change (L.toContinuousLinearEquivOfDetNeZero hdet) (Plane.mk t 0) + p = _
  rw [ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply]
  change t • (q - p) + (0 : ℝ) • Plane.perp (q - p) + p = _
  simp only [zero_smul, add_zero, AffineMap.lineMap_apply_module']

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/SegmentCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SurfaceSegmentFamilySmoothing.lean ======
section


open Set Filter Topology Metric
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)

variable {M N ι κ : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace Plane M] [ChartedSpace Plane N]

theorem exists_smooth_finite_segments_preserving_mapsTo [Finite ι] [Finite κ]
    (h : M ≃ₜ N)
    (a : ι → PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) Plane M ∞)
    (b : ι → PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) N Plane ∞)
    (has : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Plane.mk t 0 ∈ (a i).source)
    (hbs : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, h (a i (Plane.mk t 0)) ∈ (b i).source)
    (C : κ → Set M) (V : κ → Set N) (hC : ∀ j, IsClosed (C j))
    (hV : ∀ j, IsOpen (V j)) (hmap : ∀ j, MapsTo h (C j) (V j))
    (hinc : ∀ i j,
      (a i '' ((fun t : ℝ => Plane.mk t 0) '' Icc 0 1)) ⊆ C j ∨
      Disjoint (a i '' ((fun t : ℝ => Plane.mk t 0) '' Ioo 0 1)) (C j))
    (hdisjoint : Pairwise fun i j =>
      Disjoint (a i '' ((fun t : ℝ => Plane.mk t 0) '' Ioo 0 1))
        (a j '' ((fun t : ℝ => Plane.mk t 0) '' Icc 0 1)))
    {P Ω : Set M} (hP : IsClosed P) (hΩ : IsOpen Ω)
    (hlocalP : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h P)
    (h0P : ∀ i, a i (Plane.mk 0 0) ∈ P) (h1P : ∀ i, a i (Plane.mk 1 0) ∈ P)
    (hAΩ : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, a i (Plane.mk t 0) ∈ Ω \ P) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ Ω \ P ∧ ∃ g : M ≃ₜ N,
      EqOn g h Kᶜ ∧ (∀ j, MapsTo g (C j) (V j)) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g (a i (Plane.mk t 0)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let σ : ℝ → Plane := fun t => Plane.mk t 0
  let S (i : ι) := a i '' (σ '' Icc (0 : ℝ) 1)
  let A (i : ι) := a i '' (σ '' Ioo (0 : ℝ) 1)
  have hAS (i : ι) : A i ⊆ S i := image_mono (image_mono Ioo_subset_Icc_self)
  let e : Plane ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hσ : Continuous σ := e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hS (i : ι) : IsCompact (S i) :=
    (isCompact_Icc.image hσ).image_of_continuousOn
      ((a i).toOpenPartialHomeomorph.continuousOn.mono (by
        rintro _ ⟨t, ht, rfl⟩
        exact has i t ht))
  have hmem (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a i (σ t) ∈ S i :=
    ⟨σ t, ⟨t, ht, rfl⟩, rfl⟩
  have step (s : Finset ι) : ∃ K : Set M, IsCompact K ∧ K ⊆ Ω \ P ∧ ∃ g : M ≃ₜ N,
      EqOn g h Kᶜ ∧ (∀ j, MapsTo g (C j) (V j)) ∧
      (∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g (a i (σ t))) ∧
      ∀ i ∉ s, EqOn g h (S i) := by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨∅, isCompact_empty, empty_subset _, h, fun _ _ => rfl, hmap,
          by simp, fun _ _ _ _ => rfl⟩
    | @insert i s hi ih =>
        obtain ⟨K, hK, hKΩ, g, hgout, hgmap, hgsmooth, hgeq⟩ := ih
        have hgP : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g P := by
          intro x
          have hxK : (x : M) ∉ K := fun hx => (hKΩ hx).2 x.property
          apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq (g := h) _ (hlocalP x)
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
          exact hgout hy
        let U := ((Ω \ P) ∩ ⋂ j, if i = j then univ else (S j)ᶜ) ∩
          ⋂ j, if S i ⊆ C j then g ⁻¹' V j else (C j)ᶜ
        have hU : IsOpen U := ((hΩ.sdiff hP).inter (isOpen_iInter_of_finite fun j => by
          split_ifs
          · exact isOpen_univ
          · exact (hS j).isClosed.isOpen_compl)).inter (isOpen_iInter_of_finite fun j => by
            split_ifs
            · exact (hV j).preimage g.continuous
            · exact (hC j).isOpen_compl)
        have hAU : A i ⊆ U := by
          intro x hx
          have hxA := hx
          obtain ⟨v, ⟨t, ht, rfl⟩, rfl⟩ := hx
          refine ⟨⟨hAΩ i t ht, mem_iInter.mpr fun j => ?_⟩,
            mem_iInter.mpr fun j => ?_⟩
          · split_ifs with hij
            · trivial
            · exact fun hxj => disjoint_left.mp (hdisjoint hij) hxA hxj
          · split_ifs with hij
            · exact hgmap j (hij (hAS i hxA))
            · exact fun hxj => disjoint_left.mp ((hinc i j).resolve_left hij) hxA hxj
        have hgbs : ∀ t ∈ Icc (0 : ℝ) 1, g (a i (Plane.mk t 0)) ∈ (b i).source := by
          intro t ht
          rw [hgeq i hi (hmem i t ht)]
          exact hbs i t ht
        obtain ⟨L, hL, hLU, g', hg'out, hg'image, hg'smooth, hg'preserve⟩ :=
          g.exists_smooth_segment_within (a i) (b i) (has i) hgbs
            (hgP ⟨_, h0P i⟩) (hgP ⟨_, h1P i⟩) hU
            (fun t ht => hAU ⟨σ t, ⟨t, ht, rfl⟩, rfl⟩)
        have hLS {j : ι} (hij : i ≠ j) {x : M} (hx : x ∈ S j) : x ∉ L := by
          intro hxL
          have hxU := mem_iInter.mp (hLU hxL).1.2 j
          rw [ite_eq_right hij] at hxU
          exact hxU hx
        refine ⟨K ∪ L, hK.union hL, union_subset hKΩ
          (fun x hx => (hLU hx).1.1), g', ?_, ?_, ?_, ?_⟩
        · intro x hx
          exact (hg'out (fun hxL => hx (Or.inr hxL))).trans
            (hgout (fun hxK => hx (Or.inl hxK)))
        · intro j x hxC
          by_cases hxL : x ∈ L
          · by_cases hij : S i ⊆ C j
            · have hxy : g' x ∈ g '' L := hg'image ▸ mem_image_of_mem g' hxL
              obtain ⟨y, hy, hyx⟩ := hxy
              have hyV := mem_iInter.mp (hLU hy).2 j
              rw [ite_eq_left hij] at hyV
              exact hyx ▸ hyV
            · have hxU := mem_iInter.mp (hLU hxL).2 j
              rw [ite_eq_right hij] at hxU
              exact (hxU hxC).elim
          · rw [hg'out hxL]
            exact hgmap j hxC
        · intro j hj t ht
          rcases Finset.mem_insert.mp hj with hji | hjs
          · subst j
            exact hg'smooth t ht
          · have hij : i ≠ j := fun heq => hi (heq.symm ▸ hjs)
            exact hg'preserve _ (hLS hij (hmem j t ht)) (hgsmooth j hjs t ht)
        · intro j hj x hx
          have hij : i ≠ j := fun heq => hj (heq ▸ Finset.mem_insert_self i s)
          exact (hg'out (hLS hij hx)).trans (hgeq j
            (fun hjs => hj (Finset.mem_insert_of_mem hjs)) hx)
  obtain ⟨K, hK, hKΩ, g, hgout, hgmap, hgsmooth, -⟩ := step Finset.univ
  exact ⟨K, hK, hKΩ, g, hgout, hgmap, fun i => hgsmooth i (Finset.mem_univ i)⟩

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SurfaceSegmentFamilySmoothing.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SurfacePointSmoothingMapsTo.lean ======
section


open Set
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace Plane M] [ChartedSpace Plane N]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] [IsManifold 𝓘(ℝ, Plane) ∞ N]

theorem exists_smooth_at_preserving_mapsTo [Finite ι] (h : M ≃ₜ N)
    (C : ι → Set M) (V : ι → Set N) (hC : ∀ i, IsClosed (C i))
    (hV : ∀ i, IsOpen (V i)) (hmap : ∀ i, MapsTo h (C i) (V i))
    {x : M} {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ ∃ g : M ≃ₜ N,
      EqOn g h Kᶜ ∧ g x = h x ∧ IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g x ∧
      (∀ i, MapsTo g (C i) (V i)) ∧
      ∀ y ∉ K, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h y →
        IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g y := by
  classical
  let W := U ∩ ⋂ i, if x ∈ C i then h ⁻¹' V i else (C i)ᶜ
  have hW : IsOpen W := hU.inter (isOpen_iInter_of_finite fun i => by
    split_ifs
    · exact (hV i).preimage h.continuous
    · exact (hC i).isOpen_compl)
  have hxW : x ∈ W := ⟨hxU, mem_iInter.mpr fun i => by
    split_ifs with hx
    · exact hmap i hx
    · exact hx⟩
  obtain ⟨K, hK, hKW, g, hgout, hgx, hglocal, hgpreserve⟩ := h.exists_smooth_at hW hxW
  have himage : g '' K = h '' K := by
    apply compl_injective
    rw [← g.image_compl, ← h.image_compl]
    exact image_congr fun y hy => hgout hy
  refine ⟨K, hK, hKW.trans inter_subset_left, g, hgout, hgx, hglocal, ?_, hgpreserve⟩
  intro i y hy
  by_cases hyK : y ∈ K
  · have hyV := mem_iInter.mp (hKW hyK).2 i
    by_cases hx : x ∈ C i
    · have hgy : g y ∈ h '' K := himage ▸ mem_image_of_mem g hyK
      obtain ⟨z, hz, hzg⟩ := hgy
      have hzV := mem_iInter.mp (hKW hz).2 i
      rw [ite_eq_left hx] at hzV
      exact hzg ▸ hzV
    · rw [ite_eq_right hx] at hyV
      exact (hyV hy).elim
  · rw [hgout hyK]
    exact hmap i hy

theorem exists_smooth_on_finset_preserving_mapsTo [Finite ι] (h : M ≃ₜ N)
    (C : ι → Set M) (V : ι → Set N) (hC : ∀ i, IsClosed (C i))
    (hV : ∀ i, IsOpen (V i)) (hmap : ∀ i, MapsTo h (C i) (V i))
    (T : Finset M) {U : Set M} (hU : IsOpen U) (hTU : (T : Set M) ⊆ U) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ ∃ g : M ≃ₜ N,
      EqOn g h Kᶜ ∧ EqOn g h (T : Set M) ∧
      IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g (T : Set M) ∧
      ∀ i, MapsTo g (C i) (V i) := by
  classical
  have step : ∀ s : Finset M, s ⊆ T →
      ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ ∃ g : M ≃ₜ N,
        EqOn g h Kᶜ ∧ EqOn g h (T : Set M) ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g (s : Set M) ∧
        ∀ i, MapsTo g (C i) (V i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨∅, isCompact_empty, empty_subset _, h, fun _ _ => rfl, fun _ _ => rfl, ?_,
          hmap⟩
        intro y
        exact False.elim (by simpa using y.property)
    | @insert x s hxs ih =>
        intro hsub
        have hxT : x ∈ T := hsub (Finset.mem_insert_self _ _)
        have hsT : s ⊆ T := fun y hy => hsub (Finset.mem_insert_of_mem hy)
        obtain ⟨K, hK, hKU, g, hgout, hgfix, hgdiff, hgmap⟩ := ih hsT
        let W := U ∩ (T.erase x : Set M)ᶜ
        have hW : IsOpen W := hU.inter (T.erase x).finite_toSet.isClosed.isOpen_compl
        have hxW : x ∈ W := ⟨hTU hxT, by simp⟩
        obtain ⟨L, hL, hLW, g', hg'out, hg'x, hg'diff, hg'map, hg'preserve⟩ :=
          g.exists_smooth_at_preserving_mapsTo C V hC hV hgmap hW hxW
        have hout {y : M} (hyT : y ∈ T) (hyx : y ≠ x) : y ∉ L := by
          intro hyL
          exact (hLW hyL).2 (Finset.mem_erase.mpr ⟨hyx, hyT⟩)
        refine ⟨K ∪ L, hK.union hL, union_subset hKU (hLW.trans inter_subset_left),
          g', ?_, ?_, ?_, hg'map⟩
        · intro y hy
          exact (hg'out (fun hyL => hy (Or.inr hyL))).trans
            (hgout (fun hyK => hy (Or.inl hyK)))
        · intro y hyT
          by_cases hyx : y = x
          · subst y
            exact hg'x.trans (hgfix hxT)
          · exact (hg'out (hout hyT hyx)).trans (hgfix hyT)
        · intro y
          rcases Finset.mem_insert.mp y.property with hyx | hys
          · simpa only [hyx] using hg'diff
          · have hyx : (y : M) ≠ x := by
              intro heq
              apply hxs
              simpa only [heq] using hys
            exact hg'preserve y (hout (hsT hys) hyx) (hgdiff ⟨y, hys⟩)
  exact step T (Finset.Subset.refl T)

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SurfacePointSmoothingMapsTo.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SurfaceSimplicialSkeleton.lean ======
section


open Set Filter Topology
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.PlanarJordan

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace Plane M] [ChartedSpace Plane N]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] [IsManifold 𝓘(ℝ, Plane) ∞ N]

theorem exists_smooth_simplicial_skeleton
    (h : M ≃ₜ N) (a : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) M Plane ∞)
    (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces]
    (hconv : Convex ℝ K.space) (hKa : K.space ⊆ a.target)
    (b : K.faces → PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) N Plane ∞)
    (hb : ∀ s : K.faces, h '' (a.symm '' convexHull ℝ (s.val : Set Plane)) ⊆ (b s).source)
    (hout : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h
      (a.symm '' interior K.space)ᶜ) :
    ∃ L : Set M, IsCompact L ∧ L ⊆ a.symm '' interior K.space ∧ ∃ g : M ≃ₜ N,
      EqOn g h Lᶜ ∧
      (∀ s : K.faces, g '' (a.symm '' convexHull ℝ (s.val : Set Plane)) ⊆ (b s).source) ∧
      (∀ s ∈ K.faces, s.card ≤ 2 → IsLocalDiffeomorphOn
        𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g (a.symm '' convexHull ℝ (s : Set Plane))) := by
  classical
  let Ω := a.symm '' interior K.space
  have hΩ : IsOpen Ω := a.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    isOpen_interior (interior_subset.trans hKa)
  let C (s : K.faces) := a.symm '' convexHull ℝ (s.val : Set Plane)
  have hC (s : K.faces) : IsCompact (C s) :=
    (s.val.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (a.symm.toOpenPartialHomeomorph.continuousOn.mono
        ((K.convexHull_subset_space s.property).trans hKa))
  let P := a.symm '' K.vertices
  have hPfin : P.Finite := by
    apply Set.Finite.image
    rw [K.vertices_eq]
    exact (Set.toFinite K.faces).biUnion fun s _ => s.finite_toSet
  let T := (hPfin.inter_of_left Ω).toFinset
  obtain ⟨L₀, hL₀, hL₀Ω, g₀, hg₀out, -, hg₀T, hg₀map⟩ :=
    h.exists_smooth_on_finset_preserving_mapsTo C (fun s => (b s).source)
      (fun s => (hC s).isClosed) (fun s => (b s).open_source)
      (fun s => mapsTo_iff_image_subset.mpr (hb s)) T hΩ (by
        simp only [T, Set.Finite.coe_toFinset]
        exact inter_subset_right)
  have hg₀ext {x : M} (hx : x ∉ L₀)
      (hh : IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h x) :
      IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g₀ x := by
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq (g := h) _ hh
    filter_upwards [hL₀.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hg₀out hy
  have hg₀P : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g₀ P := by
    intro x
    by_cases hxΩ : (x : M) ∈ Ω
    · exact hg₀T ⟨x, (hPfin.inter_of_left Ω).mem_toFinset.mpr ⟨x.property, hxΩ⟩⟩
    · exact hg₀ext (fun hxL => hxΩ (hL₀Ω hxL)) (hout ⟨x, hxΩ⟩)
  let E := {s : K.faces // s.val.card = 2 ∧ openSimplex s.val ⊆ interior K.space}
  have hpairs (i : E) : ∃ p q : Plane, p ≠ q ∧ i.val.val = {p, q} :=
    Finset.card_eq_two.mp i.property.1
  choose p q hpq hpqs using hpairs
  choose D hD using fun i => exists_diffeomorph_lineMap (hpq i)
  let A (i : E) := (D i).toPartialDiffeomorph.trans a.symm
  let σ : ℝ → Plane := fun t => Plane.mk t 0
  have hA (i : E) (t : ℝ) : A i (σ t) = a.symm (AffineMap.lineMap (p i) (q i) t) := by
    change a.symm (D i (Plane.mk t 0)) = _
    rw [hD]
  have hseg (i : E) : convexHull ℝ (i.val.val : Set Plane) =
      AffineMap.lineMap (p i) (q i) '' Icc (0 : ℝ) 1 := by
    rw [hpqs i]
    simp only [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
  have hopen (i : E) : openSimplex i.val.val =
      AffineMap.lineMap (p i) (q i) '' Ioo (0 : ℝ) 1 := by
    rw [hpqs i]
    exact (openSimplex_pair_eq_openSegment (hpq i)).trans
      (openSegment_eq_image_lineMap ℝ (p i) (q i))
  have hAS (i : E) : A i '' (σ '' Icc (0 : ℝ) 1) = C i.val := by
    rw [image_image, show C i.val = a.symm '' convexHull ℝ (i.val.val : Set Plane) from rfl,
      hseg, image_image]
    exact image_congr fun t _ => hA i t
  have hAO (i : E) : A i '' (σ '' Ioo (0 : ℝ) 1) = a.symm '' openSimplex i.val.val := by
    rw [image_image, hopen, image_image]
    exact image_congr fun t _ => hA i t
  have hhas (i : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : σ t ∈ (A i).source := by
    refine ⟨trivial, ?_⟩
    change D i (σ t) ∈ a.target
    rw [hD]
    apply hKa (K.convexHull_subset_space i.val.property _)
    rw [hseg]
    exact mem_image_of_mem _ ht
  have hmem (i : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : A i (σ t) ∈ C i.val :=
    hAS i ▸ mem_image_of_mem (A i) (mem_image_of_mem σ ht)
  have hdisimage {s t : Set Plane} (hs : s ⊆ a.target) (ht : t ⊆ a.target)
      (hd : Disjoint s t) : Disjoint (a.symm '' s) (a.symm '' t) := by
    apply disjoint_left.mpr
    rintro x ⟨v, hv, hvx⟩ ⟨w, hw, hwx⟩
    have hvw := a.symm.toOpenPartialHomeomorph.injOn (hs hv) (ht hw) (hvx.trans hwx.symm)
    exact disjoint_left.mp hd hv (hvw.symm ▸ hw)
  have hinc (i : E) (s : K.faces) : A i '' (σ '' Icc (0 : ℝ) 1) ⊆ C s ∨
      Disjoint (A i '' (σ '' Ioo (0 : ℝ) 1)) (C s) := by
    rw [hAS, hAO]
    rcases convexHull_subset_or_disjoint_openSimplex K i.val.property s.property with hc | hd
    · exact Or.inl (image_mono hc)
    · exact Or.inr (hdisimage
        ((openSimplex_subset_convexHull _).trans
        ((K.convexHull_subset_space i.val.property).trans hKa))
        ((K.convexHull_subset_space s.property).trans hKa) hd)
  have hdis : Pairwise fun i j : E =>
      Disjoint (A i '' (σ '' Ioo (0 : ℝ) 1)) (A j '' (σ '' Icc (0 : ℝ) 1)) := by
    intro i j hij
    rw [hAO, hAS]
    exact hdisimage
      ((openSimplex_subset_convexHull _).trans
        ((K.convexHull_subset_space i.val.property).trans hKa))
      ((K.convexHull_subset_space j.val.property).trans hKa)
      (disjoint_openSimplex_convexHull_of_card_eq K i.val.property j.val.property
        (i.property.1.trans j.property.1.symm)
        (fun heq => hij (Subtype.ext (Subtype.ext heq))))
  have hends (i : E) : A i (σ 0) ∈ P ∧ A i (σ 1) ∈ P := by
    have hp : p i ∈ K.vertices := K.down_closed i.val.property
      (Finset.singleton_subset_iff.mpr (by rw [hpqs]; simp)) (by simp)
    have hq : q i ∈ K.vertices := K.down_closed i.val.property
      (Finset.singleton_subset_iff.mpr (by rw [hpqs]; simp)) (by simp)
    simpa only [hA, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
      And.intro (mem_image_of_mem a.symm hp) (mem_image_of_mem a.symm hq)
  have hAΩ (i : E) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : A i (σ t) ∈ Ω \ P := by
    have hx : A i (σ t) ∈ a.symm '' openSimplex i.val.val :=
      hAO i ▸ mem_image_of_mem (A i) (mem_image_of_mem σ ht)
    refine ⟨image_mono i.property.2 hx, ?_⟩
    exact fun hxp => disjoint_left.mp (hdisimage
      ((openSimplex_subset_convexHull _).trans
        ((K.convexHull_subset_space i.val.property).trans hKa))
      (K.vertices_subset_space.trans hKa)
      (disjoint_openSimplex_vertices_of_one_lt_card K i.val.property
        (by rw [i.property.1]; norm_num)))
      hx hxp
  obtain ⟨L₁, hL₁, hL₁Ω, g, hgout, hgmap, hgseg⟩ :=
    g₀.exists_smooth_finite_segments_preserving_mapsTo A (fun i => b i.val) hhas
      (fun i t ht => hg₀map i.val (hmem i t ht)) C (fun s => (b s).source)
      (fun s => (hC s).isClosed) (fun s => (b s).open_source) hg₀map hinc hdis
      hPfin.isClosed hΩ hg₀P (fun i => (hends i).1) (fun i => (hends i).2) hAΩ
  have hgext {x : M} (hx : x ∉ L₁)
      (hh : IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g₀ x) :
      IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g x := by
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq (g := g₀) _ hh
    filter_upwards [hL₁.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hgout hy
  have hgP : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g P :=
    fun x => hgext (fun hxL => (hL₁Ω hxL).2 x.property) (hg₀P x)
  have hgΩ : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g Ωᶜ := fun x =>
    hgext (fun hxL => x.property (hL₁Ω hxL).1)
      (hg₀ext (fun hxL => x.property (hL₀Ω hxL)) (hout x))
  refine ⟨L₀ ∪ L₁, hL₀.union hL₁,
    union_subset hL₀Ω (hL₁Ω.trans sdiff_subset), g, ?_,
    fun s => mapsTo_iff_image_subset.mp (hgmap s), ?_⟩
  · intro x hx
    exact (hgout (fun hxL => hx (Or.inr hxL))).trans
      (hg₀out (fun hxL => hx (Or.inl hxL)))
  · intro s hs hcard x
    obtain ⟨v, hv, hvx⟩ := x.property
    have hpos : 0 < s.card := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
    by_cases hs1 : s.card = 1
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hs1
      have hvp : v = p := by simpa using hv
      subst v
      exact hgP ⟨x, hvx ▸ mem_image_of_mem a.symm hs⟩
    · have hs2 : s.card = 2 := by omega
      obtain ⟨p, q, hpq, hspq⟩ := Finset.card_eq_two.mp hs2
      have hopen' : openSimplex s = openSegment ℝ p q := by
        rw [hspq]
        exact openSimplex_pair_eq_openSegment hpq
      have hpK : p ∈ K.space := K.subset_space hs (by rw [hspq]; simp)
      have hqK : q ∈ K.space := K.subset_space hs (by rw [hspq]; simp)
      rcases hconv.openSegment_subset_interior_or_disjoint hpK hqK with hinside | houtside
      · let i : E := ⟨⟨s, hs⟩, hs2, hopen' ▸ hinside⟩
        have hxS : (x : M) ∈ A i '' (σ '' Icc (0 : ℝ) 1) := (hAS i).symm ▸ x.property
        obtain ⟨_, ⟨t, ht, rfl⟩, htx⟩ := hxS
        exact htx ▸ hgseg i t ht
      · by_cases hvopen : v ∈ openSimplex s
        · have hxout : (x : M) ∉ Ω := by
            rintro ⟨w, hw, hwx⟩
            have hvw := a.symm.toOpenPartialHomeomorph.injOn
              (hKa (K.convexHull_subset_space hs hv)) (hKa (interior_subset hw))
              (hvx.trans hwx.symm)
            exact disjoint_left.mp houtside (hopen' ▸ hvopen) (hvw.symm ▸ hw)
          exact hgΩ ⟨x, hxout⟩
        · have hvseg : v ∈ segment ℝ p q := by
            simpa only [hspq, Finset.coe_pair, convexHull_pair] using hv
          have hvnot : v ∉ openSegment ℝ p q := hopen' ▸ hvopen
          have hvpq : v = p ∨ v = q := by
            rw [← insert_endpoints_openSegment] at hvseg
            simpa only [mem_insert_iff, hvnot, or_false] using hvseg
          have hvvertex : v ∈ K.vertices := by
            apply K.down_closed hs
            · apply Finset.singleton_subset_iff.mpr
              rcases hvpq with rfl | rfl <;> rw [hspq] <;> simp
            · simp
          exact hgP ⟨x, hvx ▸ mem_image_of_mem a.symm hvvertex⟩

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SurfaceSimplicialSkeleton.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SurfaceTriangulationSmoothing.lean ======
section


open Set Filter Topology
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PiecewiseLinear

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace Plane M] [ChartedSpace Plane N]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] [IsManifold 𝓘(ℝ, Plane) ∞ N]

theorem exists_diffeomorph_of_planar_triangulation
    (h : M ≃ₜ N) (a : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) M Plane ∞)
    (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces]
    (hconv : Convex ℝ K.space) (hKa : K.space ⊆ a.target)
    (b : K.faces → PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) N Plane ∞)
    (hb : ∀ s : K.faces, h '' (a.symm '' convexHull ℝ (s.val : Set Plane)) ⊆ (b s).source)
    (hout : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h
      (a.symm '' interior K.space)ᶜ) :
    ∃ D : M ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ N, EqOn D h (a.symm '' interior K.space)ᶜ := by
  classical
  obtain ⟨L, hL, hLΩ, g, hgout, hgb, hgskel⟩ :=
    h.exists_smooth_simplicial_skeleton a K hconv hKa b hb hout
  have hgΩ : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g
      (a.symm '' interior K.space)ᶜ := by
    intro x
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq (g := h) _ (hout x)
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds (fun hxL => x.property (hLΩ hxL))] with y hy
    exact hgout hy
  let F := {s : K.faces // s.val.card = 3}
  have hcard (i : F) : i.val.val.card = Module.finrank ℝ Plane + 1 := by
    rw [i.property, finrank_euclideanSpace_fin]
  have hbases (i : F) : ∃ t : AffineBasis (Fin 3) ℝ Plane, range t = (i.val.val : Set Plane) := by
    have htop : affineSpan ℝ (range ((↑) : i.val.val → Plane)) = ⊤ :=
      (K.indep i.val.property).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simpa only [Fintype.card_coe] using hcard i)
    let t : AffineBasis i.val.val ℝ Plane := ⟨Subtype.val, K.indep i.val.property, htop⟩
    let e : i.val.val ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using i.property)
    refine ⟨t.reindex e, ?_⟩
    change range (fun j => ((e.symm j : i.val.val) : Plane)) = (i.val.val : Set Plane)
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (e.symm j).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  choose t ht using hbases
  have hta (i : F) : convexHull ℝ (range (t i)) ⊆ a.target := by
    rw [ht]
    exact (K.convexHull_subset_space i.val.property).trans hKa
  have htb (i : F) : g '' (a.symm '' convexHull ℝ (range (t i))) ⊆ (b i.val).source := by
    rw [ht]
    exact hgb i.val
  have hdis : Pairwise fun i j : F => Disjoint
      (interior (convexHull ℝ (range (t i)))) (interior (convexHull ℝ (range (t j)))) := by
    intro i j hij
    rw [ht, ht, interior_convexHull_eq_openSimplex (K.indep i.val.property) (hcard i),
      interior_convexHull_eq_openSimplex (K.indep j.val.property) (hcard j)]
    exact disjoint_left.mpr fun x hxi hxj => hij (Subtype.ext (Subtype.ext
      (face_eq_of_mem_openSimplex K i.val.property j.val.property hxi hxj)))
  let U := {x | IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g x}
  have hU : IsOpen U := isOpen_setOf_isLocalDiffeomorphAt _ _ _ _
  have hbd (i : F) : a.symm '' frontier (convexHull ℝ (range (t i))) ⊆ U := by
    rw [ht, frontier_convexHull_eq_simplexBoundary (K.indep i.val.property) (hcard i)]
    rintro x ⟨v, hv, rfl⟩
    obtain ⟨s, hs, hvs⟩ := (simplexBoundary i.val.val (K.indep i.val.property)).mem_space_iff.mp hv
    have hsK : s ∈ K.faces := K.down_closed i.val.property hs.1 hs.2.1
    have hlt : s.card < i.val.val.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs.1, hs.2.2⟩)
    have hs2 : s.card ≤ 2 := by rw [i.property] at hlt; omega
    exact hgskel s hsK hs2 ⟨_, v, hvs, rfl⟩
  have houtfaces : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g
      (⋃ i : F, a.symm '' convexHull ℝ (range (t i)))ᶜ := by
    intro x
    by_cases hxΩ : (x : M) ∈ a.symm '' interior K.space
    · obtain ⟨v, hv, hvx⟩ := hxΩ
      obtain ⟨s, hs, hvs⟩ := K.mem_space_iff.mp (interior_subset hv)
      have hle : s.card ≤ 3 := by
        simpa only [finrank_euclideanSpace_fin] using card_le_finrank_succ_of_mem_faces K hs
      by_cases hs3 : s.card = 3
      · let i : F := ⟨⟨s, hs⟩, hs3⟩
        apply False.elim (x.property (mem_iUnion.mpr ⟨i, v, ?_, hvx⟩))
        rw [ht]
        exact hvs
      · exact hgskel s hs (by omega) ⟨x, v, hvs, hvx⟩
    · exact hgΩ ⟨x, hxΩ⟩
  obtain ⟨D, hD⟩ := g.exists_diffeomorph_of_smooth_triangle_boundaries a
    (fun i : F => b i.val) t hta htb hdis hU (fun x => x.property) hbd houtfaces
  refine ⟨D, fun x hx => (hD ?_).trans (hgout (fun hxL => hx (hLΩ hxL)))⟩
  intro hxfaces
  obtain ⟨i, v, hv, hvx⟩ := mem_iUnion.mp hxfaces
  rw [ht] at hv
  exact hx ⟨v, interior_mono (K.convexHull_subset_space i.val.property) hv, hvx⟩

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SurfaceTriangulationSmoothing.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereDiffeomorph.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.PlanarJordan

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  [IsManifold (𝓡 2) ∞ S]

theorem exists_diffeomorph_sphere_eq_at
    (h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ D : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S, D p = h p := by
  classical
  obtain ⟨g, hgp, a, has, hat, R, hR, hlocal, K, hfinite, hspace, hstars⟩ :=
    h.exists_finite_chart_triangulation_sphere p
  let _ : Finite K.faces := hfinite.to_subtype
  choose y hy using fun s : K.faces => hstars s.val s.property
  let b (s : K.faces) := extChartAtPartialDiffeomorph (𝓡 2) ∞ (y s)
  have hb (s : K.faces) : g '' (a.symm '' convexHull ℝ (s.val : Set Plane)) ⊆ (b s).source := by
    apply Subset.trans (image_mono (image_mono ?_)) (hy s)
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces s.property
    intro x hx
    exact mem_iUnion₂.mpr ⟨v, hv, mem_iUnion₂.mpr
      ⟨s.val, ⟨s.property, subset_convexHull ℝ _ hv⟩, hx⟩⟩
  have hconv : Convex ℝ K.space := by
    rw [hspace]
    exact (isHPolytope_planeRect (-R) R (-R) R).convex
  have hKa : K.space ⊆ a.target := by rw [hat]; exact subset_univ _
  have hinterior : interior K.space = planeOpenRect (-R) R (-R) R := by
    rw [hspace, interior_planeRect (by linarith) (by linarith)]
  obtain ⟨D, hD⟩ := g.exists_diffeomorph_of_planar_triangulation a K hconv hKa b hb
    (by simpa only [hinterior] using hlocal)
  refine ⟨D, (hD ?_).trans hgp⟩
  rintro ⟨v, hv, hvp⟩
  have hp : p ∈ a.source := hvp ▸ a.map_target (hKa (interior_subset hv))
  simp only [has, mem_compl_iff, mem_singleton_iff, not_true_eq_false] at hp

theorem nonempty_diffeomorph_sphere
    (h : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) := by
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨D, -⟩ := h.symm.exists_diffeomorph_sphere_eq_at p
  exact ⟨D⟩

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryComplexPLCellAttachmentZero.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem boundaryComplex_space_of_isPLCellAttachmentWith_zero [FiniteDimensional ℝ E]
    {L N' : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite N'.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hN' : IsCombinatorialManifoldWithBoundary 3 N') {C : Set E} {g : (Fin 4 → ℝ) → E}
    (hatt : IsPLCellAttachmentWith 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ∅ L C N'.space g) :
    (boundaryComplex 3 N').space = (boundaryComplex 3 L).space ∪ g '' stdSimplexBoundary 3 := by
  obtain ⟨hP, hBP, hg, hgB, φ, hφ, hφg, hφbd, e, helow, hecell⟩ := hatt
  have hN : N'.space = L.space ∪ C := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨q, hq⟩ := Quot.exists_rep (e.symm ⟨x, hx⟩)
      have hqe : e (Quot.mk (adjunctionRel Subtype.val φ) q) = ⟨x, hx⟩ := by
        rw [hq, e.apply_symm_apply]
      cases q with
      | inl z =>
          have hzx : (e (adjunctionCell Subtype.val φ z) : E) = x := by
            change (e (Quot.mk (adjunctionRel Subtype.val φ) (Sum.inl z)) : E) = x
            exact congrArg Subtype.val hqe
          have hzC : g z ∈ C := hg.bijOn.mapsTo z.property
          right
          rw [← hzx, hecell z]
          exact hzC
      | inr z =>
          have hzx : (e (adjunctionLower φ z) : E) = x := by
            change (e (Quot.mk (adjunctionRel Subtype.val φ) (Sum.inr z)) : E) = x
            exact congrArg Subtype.val hqe
          left
          rw [← hzx, helow z]
          exact z.property
    · rintro x (hx | hx)
      · have hxN := (e (adjunctionLower φ ⟨x, hx⟩)).property
        rwa [helow ⟨x, hx⟩] at hxN
      · obtain ⟨z, hz, hzx⟩ := hg.bijOn.surjOn hx
        have hzN := (e (adjunctionCell Subtype.val φ ⟨z, hz⟩)).property
        rw [hecell ⟨z, hz⟩] at hzN
        rwa [hzx] at hzN
  have hdis : Disjoint L.space C := by
    have hCL : C ∩ L.space = ∅ := by
      simpa using hgB.image_eq.symm
    rw [Set.disjoint_left]
    intro x hxL hxC
    have hx : x ∈ C ∩ L.space := ⟨hxC, hxL⟩
    rw [hCL] at hx
    exact Set.notMem_empty x hx
  have hCpoly : IsPolyhedron C := by
    rw [← hg.image_eq]
    exact hg.isPiecewiseAffineOn.isPolyhedron_image hP.isPolyhedron
  obtain ⟨Q, hQfin, hQspace⟩ := hCpoly.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hQball : IsPLBall 3 Q.space := by
    rw [hQspace]
    exact ⟨g, hg⟩
  have hQ : IsCombinatorialManifoldWithBoundary 3 Q := hQball.isCombinatorialManifoldWithBoundary
  have hNL : L.space ⊆ N'.space := by
    rw [hN]
    exact subset_union_left
  have hNQ : Q.space ⊆ N'.space := by
    rw [hN, hQspace]
    exact subset_union_right
  have hLclosed : IsClosed L.space := (isPolyhedron_space L).isClosed
  have hCclosed : IsClosed C := hCpoly.isClosed
  have hLnhds : ∀ x ∈ L.space, L.space ∈ 𝓝[N'.space] x := by
    intro x hx
    have hxC : x ∉ C := fun hxC => disjoint_left.mp hdis hx hxC
    have hO : Cᶜ ∈ 𝓝 x := hCclosed.isOpen_compl.mem_nhds hxC
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with y hyN hyO
    rw [hN] at hyN
    rcases hyN with hyL | hyC
    · exact hyL
    · exact (hyO hyC).elim
  have hQnhds : ∀ x ∈ Q.space, Q.space ∈ 𝓝[N'.space] x := by
    intro x hx
    have hxL : x ∉ L.space := by
      intro hxL
      exact disjoint_left.mp hdis hxL (by rwa [← hQspace])
    have hO : L.spaceᶜ ∈ 𝓝 x := hLclosed.isOpen_compl.mem_nhds hxL
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with y hyN hyO
    rw [hN] at hyN
    rcases hyN with hyL | hyQ
    · exact (hyO hyL).elim
    · exact hQspace.symm ▸ hyQ
  have hQbd : (boundaryComplex 3 Q).space = g '' stdSimplexBoundary 3 := by
    simpa using (hg.image_stdSimplexBoundary_eq_boundaryComplex (m := 2) Q hQspace).symm
  ext x
  constructor
  · intro hx
    have hxN : x ∈ N'.space := boundaryComplex_space_subset 3 N' hx
    rw [hN] at hxN
    rcases hxN with hxL | hxC
    · left
      exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N' L hN' hL hNL hxL
        (hLnhds x hxL)).mpr hx
    · right
      have hxQ : x ∈ Q.space := by rwa [hQspace]
      have hxQbd := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N' Q hN' hQ hNQ hxQ
        (hQnhds x hxQ)).mpr hx
      rwa [hQbd] at hxQbd
  · rintro (hxL | hxC)
    · have hxLspace : x ∈ L.space := boundaryComplex_space_subset 3 L hxL
      exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N' L hN' hL hNL hxLspace
        (hLnhds x hxLspace)).mp hxL
    · have hxQbd : x ∈ (boundaryComplex 3 Q).space := by rwa [hQbd]
      have hxQ : x ∈ Q.space := boundaryComplex_space_subset 3 Q hxQbd
      exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N' Q hN' hQ hNQ hxQ
        (hQnhds x hxQ)).mp hxQbd

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryComplexPLCellAttachmentZero.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundarySphereComponent.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

theorem nonempty_homeomorph_stdSimplexBoundary_three_sphere :
    Nonempty ({z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hset : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} =
      DifferentialGeometry.Simplex.boundary (Fin (3 + 1)) := by
    ext z
    exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  exact ⟨(Homeomorph.setCongr hset).trans
    (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin 3) ℝ).symm)⟩

theorem isClopen_boundaryManifold_preimage_range_of_isClosedEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} → M)
    (hψ : IsClosedEmbedding ψ) (hψbd : range ψ ⊆ (𝓡∂ 3).boundary M) :
    IsClopen ((fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) ⁻¹' range ψ) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (BoundaryManifold (𝓡∂ 3) M) :=
    BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
  obtain ⟨a₀⟩ := nonempty_homeomorph_stdSimplexBoundary_three_sphere
  let ψ' : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} →
      BoundaryManifold (𝓡∂ 3) M := fun z => ⟨ψ z, hψbd (mem_range_self z)⟩
  have hψ'c : Continuous ψ' := hψ.continuous.subtype_mk _
  have hψ'i : Function.Injective ψ' := fun z w h => hψ.injective (congrArg Subtype.val h)
  have hpre : (fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) ⁻¹' range ψ = range ψ' := by
    ext b
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  refine ⟨hψ.isClosed_range.preimage continuous_subtype_val, ?_⟩
  rw [hpre, isOpen_iff_forall_mem_open]
  rintro _ ⟨z, rfl⟩
  let σ := chartAt (EuclideanSpace ℝ (Fin 2)) (a₀ z)
  let f : σ.target → BoundaryManifold (𝓡∂ 3) M := fun u => ψ' (a₀.symm (σ.symm u))
  have hfc : Continuous f := hψ'c.comp (a₀.symm.continuous.comp
    (σ.continuousOn_symm.comp_continuous continuous_subtype_val fun u => u.2))
  have hfi : Function.Injective f := fun u v h =>
    Subtype.ext (σ.symm.injOn u.2 v.2 (a₀.symm.injective (hψ'i h)))
  refine ⟨range f, ?_, isOpen_range_of_isOpen_of_continuous_injective_real (𝓡 2)
    σ.open_target f hfc hfi, ⟨σ (a₀ z), σ.map_source (mem_chart_source _ _)⟩, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact mem_range_self _
  · change ψ' (a₀.symm (σ.symm (σ (a₀ z)))) = ψ' z
    rw [σ.left_inv (mem_chart_source _ _), Homeomorph.symm_apply_apply]

theorem exists_opens_boundaryManifold_homeomorph_sphere
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} → M)
    (hψ : IsClosedEmbedding ψ) (hψbd : range ψ ⊆ (𝓡∂ 3).boundary M) :
    ∃ W : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ 3) M),
      IsClosed (W : Set (BoundaryManifold (𝓡∂ 3) M)) ∧ CompactSpace W ∧
      (fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) '' W = range ψ ∧
      Nonempty (W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  have hcl := isClopen_boundaryManifold_preimage_range_of_isClosedEmbedding ψ hψ hψbd
  obtain ⟨a₀⟩ := nonempty_homeomorph_stdSimplexBoundary_three_sphere
  let ψ' : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} →
      BoundaryManifold (𝓡∂ 3) M := fun z => ⟨ψ z, hψbd (mem_range_self z)⟩
  have hψ'e : IsEmbedding ψ' := IsEmbedding.subtypeVal.of_comp_iff.mp hψ.isEmbedding
  have hpre : (fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) ⁻¹' range ψ = range ψ' := by
    ext b
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  let W : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ 3) M) := ⟨_, hcl.isOpen⟩
  let hW : W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ((Homeomorph.setCongr hpre).trans hψ'e.toHomeomorph.symm).trans a₀
  refine ⟨W, hcl.isClosed, hW.symm.compactSpace, ?_, ⟨hW⟩⟩
  change (fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) ''
    ((fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) ⁻¹' range ψ) = range ψ
  rw [image_preimage_eq_inter_range, inter_eq_left]
  rintro _ ⟨z, rfl⟩
  exact ⟨ψ' z, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundarySphereComponent.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundarySurfaceEmbedding.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

theorem isSmoothEmbedding_coe_of_boundary_surface_openPartialHomeomorph
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N]
    (F : OpenPartialHomeomorph N (BoundaryManifold (𝓡∂ 3) M)) (hFs : F.source = univ)
    (hF : ContMDiffOn (𝓡 2) (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ F univ)
    (hFi : ContMDiffOn (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡 2) ∞ F.symm F.target) :
    IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (fun x => (F x : M)) := by
  classical
  let _ : Nonempty (HasSmoothBoundary.boundaryH (I := 𝓡∂ 3)) :=
    ⟨(0 : EuclideanSpace ℝ (Fin 2))⟩
  refine ⟨?_, IsEmbedding.subtypeVal.comp (F.isOpenEmbedding hFs).isEmbedding⟩
  apply IsImmersionOfComplement.isImmersion (F := ℝ)
  intro x
  set y := F x with hydef
  let b := chartAt (HasSmoothBoundary.boundaryH (I := 𝓡∂ 3)) y
  have hb : b ∈ IsManifold.maximalAtlas (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞
      (BoundaryManifold (𝓡∂ 3) M) := IsManifold.chart_mem_maximalAtlas y
  have hbeq : b = BoundaryManifold.boundaryChart (I := 𝓡∂ 3) y :=
    BoundaryManifold.defaultBoundaryChart_eq_boundaryChart (I := 𝓡∂ 3) y
  let ψ := chartAt (EuclideanHalfSpace 3) (y : M)
  let α : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2)) := F.trans b
  have hαs : α.source = F.source ∩ F ⁻¹' b.source := OpenPartialHomeomorph.trans_source F b
  have hαt : α.target = b.target ∩ b.symm ⁻¹' F.target := OpenPartialHomeomorph.trans_target F b
  have hxα : x ∈ α.source := by
    rw [hαs]
    exact ⟨hFs ▸ mem_univ x, mem_chart_source _ y⟩
  have hbsm : ContMDiffOn (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3))
      (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ b b.source :=
    contMDiffOn_of_mem_maximalAtlas hb
  have hbsi : ContMDiffOn (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3))
      (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ b.symm b.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hb
  have hαmax : α ∈ IsManifold.maximalAtlas (𝓡 2) ∞ N := by
    refine DifferentialGeometry.OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn α ?_ ?_
    · rw [hαs]
      exact hbsm.comp (hF.mono (subset_univ _)) fun z hz => hz.2
    · rw [hαt]
      exact hFi.comp (hbsi.mono inter_subset_left) fun u hu => hu.2
  have hψmax : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrcM : ∀ p : BoundaryManifold (𝓡∂ 3) M, p ∈ b.source → (p : M) ∈ ψ.source := by
    intro p hp
    rw [hbeq] at hp
    exact hp
  refine IsImmersionAtOfComplement.mk_of_charts (normalFirstEquiv 2) α ψ hxα
    (hsrcM y (mem_chart_source _ y)) hαmax hψmax (fun z hz => ?_) fun u hu => ?_
  · rw [hαs] at hz
    exact hsrcM _ hz.2
  · have hu' : u ∈ α.target := hu.2
    rw [hαt] at hu'
    obtain ⟨hwb, hwF⟩ := hu'
    have hFeq : F (α.symm u) = b.symm u := by
      change F (F.symm (b.symm u)) = _
      rw [F.right_inv hwF]
    have hmemψ : ((b.symm u : BoundaryManifold (𝓡∂ 3) M) : M) ∈ ψ.source :=
      hsrcM _ (b.map_target hwb)
    have hincl := BoundaryManifold.inclH_boundaryChart_apply (I := 𝓡∂ 3) y (b.symm u) hmemψ
    rw [← hbeq, b.right_inv hwb] at hincl
    change (𝓡∂ 3) (ψ ((F (α.symm u)) : M)) = normalFirstEquiv 2 (u, 0)
    rw [hFeq, ← hincl]
    exact inclEuclidean_three_eq_normalFirstEquiv u

theorem isSmoothEmbedding_coe_of_diffeomorph_boundary_opens
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {N : Type*} [TopologicalSpace N] [Nonempty N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N]
    (W : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ 3) M))
    (D : N ≃ₘ⟮𝓡 2, HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)⟯ W) :
    IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (fun x => ((D x : BoundaryManifold (𝓡∂ 3) M) : M)) := by
  classical
  have hne : Nonempty W := ⟨D (Classical.arbitrary N)⟩
  let F : OpenPartialHomeomorph N (BoundaryManifold (𝓡∂ 3) M) :=
    D.toHomeomorph.toOpenPartialHomeomorph.trans (W.openPartialHomeomorphSubtypeCoe hne)
  have hFs : F.source = univ := eq_univ_of_forall fun _ => ⟨trivial, trivial⟩
  have hF : ContMDiffOn (𝓡 2) (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ F univ :=
    (contMDiff_subtype_val.comp D.contMDiff).contMDiffOn
  have hFi : ContMDiffOn (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡 2) ∞ F.symm F.target := by
    intro y hy
    have hyW : y ∈ W := by
      have h := hy.1
      rwa [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] at h
    have hfun : (fun z : W => F.symm z) = D.symm := by
      funext z
      change D.symm ((W.openPartialHomeomorphSubtypeCoe hne).symm z) = D.symm z
      exact congrArg D.symm ((W.openPartialHomeomorphSubtypeCoe hne).left_inv (mem_univ z))
    have h1 : ContMDiffAt (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡 2) ∞
        (fun z : W => F.symm z) ⟨y, hyW⟩ := by
      rw [hfun]
      exact D.symm.contMDiff.contMDiffAt
    exact (contMDiffAt_subtype_iff.mp h1).contMDiffWithinAt
  exact isSmoothEmbedding_coe_of_boundary_surface_openPartialHomeomorph F hFs hF hFi

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundarySurfaceEmbedding.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SmoothAnnulusCollar.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Topology.Manifold (sphereDirection sphereDirection_pos_smul
  norm_smul_sphereDirection contMDiffOn_sphereDirection)

theorem exists_twoHandleCollar_of_isSmoothEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → M)
    (hf : IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ f)
    (hfbd : range f ⊆ (𝓡∂ 3).boundary M) :
    ∃ (a : ℝ) (V : Set M) (θ : M → EuclideanSpace ℝ (Fin 2) × ℝ)
      (Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M),
      0 < a ∧ a ≤ 1 / 2 ∧ IsOpen V ∧ MapsTo θ V (twoHandleCollar a) ∧
      MapsTo Θ (twoHandleCollar a) V ∧ (∀ m ∈ V, Θ (θ m) = m) ∧
      (∀ p ∈ twoHandleCollar a, θ (Θ p) = p) ∧
      (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ),
        Θ ((u : EuclideanSpace ℝ (Fin 2)), s) = f (u, (s + 1) / 2)) ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ θ V ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ (twoHandleCollar a) := by
  classical
  obtain ⟨r, -, -, -, a₀, ha₀, c, hc, hcs, hc0, -, -, Y, -, dc, hdc⟩ :=
    DifferentialGeometry.Manifold.Boundary.exists_definingFunction_sublevel_collar
      (n := 2) (M := M)
  let _ : Fact ((0 : ℝ) < a₀) := ⟨ha₀⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let B := BoundaryManifold (𝓡∂ 3) M
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let fB : S × ℝ → B := fun x => ⟨f x, hfbd ⟨x, rfl⟩⟩
  have hfBs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ fB :=
    (DifferentialGeometry.Manifold.Boundary.contMDiff_boundary_iff le_rfl).mpr hf.contMDiff
  have hfBinj : Function.Injective fB := fun x y h =>
    hf.isEmbedding.injective (congrArg Subtype.val h)
  have hincl : ContMDiff (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡∂ 3) ∞
      (boundaryInclusion (𝓡∂ 3) M) := boundaryInclusion_contMDiff
  have hmf : ∀ x, Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ))
      (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) fB x) := by
    intro x v w hvw
    have h1 := DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
      ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f x (hf.isImmersion.isImmersionAt x)
    have hcomp : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (boundaryInclusion (𝓡∂ 3) M ∘ fB) x =
        (mfderiv (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡∂ 3)
          (boundaryInclusion (𝓡∂ 3) M) (fB x)).comp
          (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) fB x) :=
      mfderiv_comp x ((hincl (fB x)).mdifferentiableAt (by simp))
        ((hfBs x).mdifferentiableAt (by simp))
    change Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3)
      (boundaryInclusion (𝓡∂ 3) M ∘ fB) x) at h1
    rw [hcomp, ContinuousLinearMap.coe_comp] at h1
    exact h1.of_comp hvw
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) =
      Module.finrank ℝ (HasSmoothBoundary.boundaryE (I := 𝓡∂ 3)) := by
    have h := HasSmoothBoundary.finrank_boundaryE_succ (I := 𝓡∂ 3)
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h
    rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, Module.finrank_self]
    omega
  obtain ⟨Vb, Φ, hVb, hΦ, -⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_onto_range_of_injective_immersion
      fB hfBs hfBinj hmf hdim
  obtain ⟨u₀, hu₀⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let s₀ : S := ⟨u₀, hu₀⟩
  let g : B → S × ℝ := fun b => if h : b ∈ Vb then Φ.symm ⟨b, h⟩ else (s₀, 0)
  have hfBV : ∀ x, fB x ∈ Vb := fun x => by
    rw [← SetLike.mem_coe, hVb]
    exact ⟨x, rfl⟩
  have hg : ∀ x, g (fB x) = x := by
    intro x
    have hΦx : Φ x = ⟨fB x, hfBV x⟩ := Subtype.ext (hΦ x)
    simp only [g, dite_eq_left (hfBV x), ← hΦx, Diffeomorph.symm_apply_apply]
  have hgs : ∀ b ∈ Vb, ContMDiffAt (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3))
      ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ g b := by
    intro b hb
    have hres : (fun x : Vb => g x) = Φ.symm := by
      funext x
      simp only [g, dite_eq_left x.2]
    have h := Φ.symm.contMDiff ⟨b, hb⟩
    rw [← hres] at h
    exact contMDiffAt_subtype_iff.mp h
  let a : ℝ := min a₀ (1 / 2)
  have ha : 0 < a := lt_min ha₀ (by norm_num)
  have haa : a ≤ a₀ := min_le_left _ _
  have ha2 : a ≤ 1 / 2 := min_le_right _ _
  let F : B × Icc (0 : ℝ) a₀ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun q => ((1 + (q.2 : ℝ)) • ((g q.1).1 : EuclideanSpace ℝ (Fin 2)), 2 * (g q.1).2 - 1)
  have hFs : ∀ q : B × Icc (0 : ℝ) a₀, q.1 ∈ Vb →
      ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ F q := by
    intro q hq
    have hgq : ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
        ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (fun q : B × Icc (0 : ℝ) a₀ => g q.1) q :=
      (hgs q.1 hq).comp q contMDiffAt_fst
    have h1 : ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1)) 𝓘(ℝ)
        ∞ (fun q : B × Icc (0 : ℝ) a₀ => 1 + (q.2 : ℝ)) q :=
      contMDiffAt_const.add (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt
    have h2 : ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : B × Icc (0 : ℝ) a₀ => ((g q.1).1 : EuclideanSpace ℝ (Fin 2))) q :=
      contMDiff_coe_sphere.contMDiffAt.comp q (contMDiffAt_fst.comp q hgq)
    have h3 : ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1)) 𝓘(ℝ)
        ∞ (fun q : B × Icc (0 : ℝ) a₀ => 2 * (g q.1).2 - 1) q :=
      (contMDiffAt_const.mul (contMDiffAt_snd.comp q hgq)).sub contMDiffAt_const
    exact (h1.smul h2).prodMk_space h3
  let θ : M → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun m => if h : m ∈ Y then F (dc.symm ⟨m, h⟩).val else 0
  let Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M :=
    fun p => c (fB (sphereDirection s₀ p.1, (p.2 + 1) / 2), projIcc 0 a₀ ha₀.le (‖p.1‖ - 1))
  let Vb' : Set B := fB '' (univ ×ˢ Ioo (-(1 / 4)) (5 / 4))
  let V : Set M := c '' {q | q.1 ∈ Vb' ∧ (q.2 : ℝ) < a}
  have hcU : ∀ q : B × Icc (0 : ℝ) a₀, ∀ hq : (q.2 : ℝ) < a₀,
      ∃ hY : c q ∈ Y, dc.symm ⟨c q, hY⟩ = ⟨q, hq⟩ := by
    intro q hq
    have h := hdc ⟨q, hq⟩
    refine ⟨h ▸ (dc ⟨q, hq⟩).2, ?_⟩
    have he : (⟨c q, h ▸ (dc ⟨q, hq⟩).2⟩ : Y) = dc ⟨q, hq⟩ := Subtype.ext h.symm
    rw [he, Diffeomorph.symm_apply_apply]
  have hθc : ∀ q : B × Icc (0 : ℝ) a₀, (q.2 : ℝ) < a₀ → θ (c q) = F q := by
    intro q hq
    obtain ⟨hY, hsymm⟩ := hcU q hq
    simp only [θ, dite_eq_left hY, hsymm]
  have hproj : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, 1 ≤ ‖p.1‖ → ‖p.1‖ < 1 + a →
      (projIcc 0 a₀ ha₀.le (‖p.1‖ - 1) : ℝ) = ‖p.1‖ - 1 := by
    intro p h1 h2
    rw [projIcc_of_mem]
    exact ⟨by linarith, by linarith⟩
  have hp0 : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, 1 ≤ ‖p.1‖ → p.1 ≠ 0 := by
    intro p h1 h0
    rw [h0, norm_zero] at h1
    linarith
  refine ⟨a, V, θ, Θ, ha, ha2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hVb' : IsOpen Vb' := by
      have heq : Vb' = Subtype.val '' (Φ '' (univ ×ˢ Ioo (-(1 / 4)) (5 / 4))) := by
        ext b
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨Φ x, ⟨x, hx, rfl⟩, hΦ x⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, (hΦ x).symm⟩
      rw [heq]
      exact Vb.isOpen.isOpenMap_subtype_val _ (Φ.toHomeomorph.isOpenMap _
        (isOpen_univ.prod isOpen_Ioo))
    have hVeq : V = Subtype.val '' (dc '' {p | p.val.1 ∈ Vb' ∧ (p.val.2 : ℝ) < a}) := by
      ext m
      constructor
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        have hqa : (q.2 : ℝ) < a₀ := lt_of_lt_of_le hq2 haa
        exact ⟨dc ⟨q, hqa⟩, ⟨⟨q, hqa⟩, ⟨hq1, hq2⟩, rfl⟩, hdc _⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p.val, hp, (hdc p).symm⟩
    rw [hVeq]
    exact Y.isOpen.isOpenMap_subtype_val _ (dc.toHomeomorph.isOpenMap _
      ((hVb'.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
          continuous_const)))
  · rintro _ ⟨q, ⟨⟨x, ⟨-, hx⟩, hxq⟩, hq2⟩, rfl⟩
    rw [hθc q (lt_of_lt_of_le hq2 haa)]
    have hgq : g q.1 = x := by rw [← hxq, hg]
    have hq0 : (0 : ℝ) ≤ q.2 := q.2.2.1
    have hn : ‖(F q).1‖ = 1 + (q.2 : ℝ) := by
      simp only [F, hgq, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]
      exact abs_of_nonneg (by linarith)
    refine ⟨by rw [hn]; linarith, by rw [hn]; linarith, ?_⟩
    simp only [F, hgq]
    obtain ⟨h1, h2⟩ := hx
    rw [abs_lt]
    constructor <;> linarith
  · rintro p ⟨h1, h2, h3⟩
    obtain ⟨h3a, h3b⟩ := abs_lt.mp h3
    refine ⟨(fB (sphereDirection s₀ p.1, (p.2 + 1) / 2), projIcc 0 a₀ ha₀.le (‖p.1‖ - 1)),
      ⟨⟨_, ⟨mem_univ _, ?_, ?_⟩, rfl⟩, ?_⟩, rfl⟩
    · linarith
    · linarith
    · rw [hproj p h1 h2]
      linarith
  · rintro _ ⟨q, ⟨⟨x, -, hxq⟩, hq2⟩, rfl⟩
    rw [hθc q (lt_of_lt_of_le hq2 haa)]
    have hgq : g q.1 = x := by rw [← hxq, hg]
    have hq0 : (0 : ℝ) ≤ q.2 := q.2.2.1
    have hpos : (0 : ℝ) < 1 + (q.2 : ℝ) := by linarith
    have hdir : sphereDirection s₀ (F q).1 = x.1 := by
      simp only [F, hgq]
      exact sphereDirection_pos_smul s₀ x.1 hpos
    have hnorm : ‖(F q).1‖ - 1 = (q.2 : ℝ) := by
      simp only [F, hgq, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one,
        abs_of_pos hpos]
      ring
    have hs : ((F q).2 + 1) / 2 = x.2 := by
      simp only [F, hgq]
      ring
    change c (fB (sphereDirection s₀ (F q).1, ((F q).2 + 1) / 2),
      projIcc 0 a₀ ha₀.le (‖(F q).1‖ - 1)) = c q
    rw [hdir, hs, hnorm, projIcc_val, Prod.mk.eta, hxq]
  · rintro p ⟨h1, h2, h3⟩
    have hq : ((fB (sphereDirection s₀ p.1, (p.2 + 1) / 2), projIcc 0 a₀ ha₀.le (‖p.1‖ - 1)) :
        B × Icc (0 : ℝ) a₀).2.val < a₀ := by
      rw [hproj p h1 h2]
      linarith
    change θ (c _) = p
    rw [hθc _ hq]
    simp only [F, hg, hproj p h1 h2]
    rw [show 1 + (‖p.1‖ - 1) = ‖p.1‖ by ring, norm_smul_sphereDirection s₀ (hp0 p h1)]
    ext
    · rfl
    · change 2 * ((p.2 + 1) / 2) - 1 = p.2
      ring
  · intro u s
    have hu : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere u
    have hdir : sphereDirection s₀ (u : EuclideanSpace ℝ (Fin 2)) = u := by
      have h := sphereDirection_pos_smul s₀ u one_pos
      rwa [one_smul] at h
    change c (fB (sphereDirection s₀ (u : EuclideanSpace ℝ (Fin 2)), (s + 1) / 2),
      projIcc 0 a₀ ha₀.le (‖(u : EuclideanSpace ℝ (Fin 2))‖ - 1)) = f (u, (s + 1) / 2)
    rw [hdir, hu, sub_self, projIcc_left]
    exact hc0 (fB (u, (s + 1) / 2))
  · intro m hm
    obtain ⟨q, ⟨⟨x, -, hxq⟩, hq2⟩, rfl⟩ := hm
    have hqa : (q.2 : ℝ) < a₀ := lt_of_lt_of_le hq2 haa
    obtain ⟨hY, hsymm⟩ := hcU q hqa
    have hq1 : q.1 ∈ Vb := by
      rw [← hxq]
      exact hfBV x
    apply ContMDiffAt.contMDiffWithinAt
    have hres : (fun x : Y => θ x) = F ∘ Subtype.val ∘ dc.symm := by
      funext x
      simp only [θ, dite_eq_left x.2, Function.comp_apply]
    have h : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ (fun x : Y => θ x)
        ⟨c q, hY⟩ := by
      rw [hres]
      have hq : (dc.symm ⟨c q, hY⟩).val = q := by rw [hsymm]
      refine ContMDiffAt.comp (I' := (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
        _ ?_ (contMDiff_subtype_val.contMDiffAt.comp _ (dc.symm.contMDiff _))
      rw [Function.comp_apply, hq]
      exact hFs q hq1
    exact contMDiffAt_subtype_iff.mp h
  · have hd1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ (sphereDirection s₀)
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := contMDiffOn_sphereDirection s₀
    have hfst : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1) := contDiff_fst.contMDiff
    have hdir : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 1) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => sphereDirection s₀ p.1) (twoHandleCollar a) :=
      hd1.comp hfst.contMDiffOn fun p hp h0 => hp0 p hp.1 (mem_singleton_iff.mp h0)
    have hsl' : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (p.2 + 1) / 2) :=
      (contDiff_snd.add contDiff_const).div_const 2
    have hsl : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (p.2 + 1) / 2) (twoHandleCollar a) :=
      hsl'.contMDiff.contMDiffOn
    have hnorm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖ - 1) (twoHandleCollar a) := by
      intro p hp
      exact (((contDiffAt_norm ℝ (hp0 p hp.1)).comp p contDiffAt_fst).sub
        contDiffAt_const).contMDiffAt.contMDiffWithinAt
    have hpr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 1) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => projIcc 0 a₀ ha₀.le (‖p.1‖ - 1))
        (twoHandleCollar a) :=
      contMDiffOn_projIcc.comp hnorm fun p hp => ⟨by linarith [hp.1], by linarith [hp.2.1]⟩
    exact hcs.comp_contMDiffOn ((hfBs.comp_contMDiffOn (hdir.prodMk hsl)).prodMk hpr)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SmoothAnnulusCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/IsSmoothHandleStageAdjunctionTwo.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isSmoothHandleStage_adjunction_two
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} → M)
    (hψ : IsClosedEmbedding ψ) (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → M)
    (hf : IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ f)
    (hfbd : range f ⊆ (𝓡∂ 3).boundary M)
    (hrange : range ψ = f '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    IsSmoothHandleStage
      (AdjunctionSpace (Subtype.val : _ → Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \
          ψ '' {z | z.val.val ∈ stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1}) ∪
        adjunctionCell Subtype.val ψ ''
          {z | z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)}) := by
  obtain ⟨a, V, θ, Θ, ha, ha2, hV, hθV, hΘO, hΘθ, hθΘ, hΘf, hθs, hΘs⟩ :=
    exists_twoHandleCollar_of_isSmoothEmbedding f hf hfbd
  obtain ⟨Ext, g, hExt, hExtr, hExt1, hExt2, hg, hExtg⟩ :=
    exists_twoHandle_alignment ψ hψ f hf.isEmbedding hrange
  have hA : CompactSpace {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} := hψ.compactSpace
  have hP : CompactSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) :=
    isCompact_iff_compactSpace.mp ((Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).prod isCompact_Icc)
  have hi : IsClosedEmbedding (Subtype.val : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} → Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) :=
    continuous_subtype_val.isClosedEmbedding Subtype.val_injective
  have hExti : ∀ b, ‖(Ext b).1‖ = 1 ↔ b ∈ range (Subtype.val :
      {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} →
          Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) := by
    intro b
    rw [hExt1, Subtype.range_coe]
    exact ⟨fun h => ⟨h, b.2.2⟩, fun h => h.1⟩
  have hΘi : ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1}, Θ (Ext z.val) = ψ z := by
    intro z
    rw [hExtg z, hΘf, ← hg z]
    congr 1
    exact Prod.ext rfl (by ring)
  have hstage := isSmoothHandleStage_adjunction_of_twoHandleCollar hi hψ hExt hExtr hExti ha
    ha2 hV hθV hΘO hΘθ hθΘ hΘi hθs hΘs
  have hFr : {b : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) |
      |(Ext b).2| = 1} = {z | z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := by
    ext b
    change |(Ext b).2| = 1 ↔ b.val.1 ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∧ b.val.2 ∈ ({0, 1} : Set ℝ)
    rw [hExt2]
    simp only [mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨b.2.1, h⟩, fun h => h.2⟩
  have hRFr : ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1},
      z ∉ {z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} |
          z.val.val ∈ stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1} →
      z.val ∈ {z : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := z.2
    refine ⟨z.val.2.1, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    by_contra hne
    push Not at hne
    exact hz ⟨h1, lt_of_le_of_ne h2 (Ne.symm hne.1), lt_of_le_of_ne h3 hne.2⟩
  rw [adjunctionLower_boundary_sdiff_union_eq hRFr, ← hFr]
  exact hstage

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/IsSmoothHandleStageAdjunctionTwo.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/IsSmoothHandleStageAdjunctionZero.lean ======
section


open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSmoothHandleStage_adjunction_zero
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ (∅ : Set (Fin 4 → ℝ))} → M) :
    IsSmoothHandleStage (AdjunctionSpace (Subtype.val : _ → Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ψ)
      (adjunctionLower ψ '' (𝓡∂ 3).boundary M ∪
        adjunctionCell Subtype.val ψ '' {z | z.val ∈ stdSimplexBoundary 3}) := by
  let q : AdjunctionSpace (Subtype.val : _ → Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ψ ≃ₜ
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ⊕ M) :=
    { toFun := Quot.lift id (by
        intro x y hxy
        rcases hxy with ⟨z, _⟩
        exact (Set.notMem_empty _ z.property).elim)
      invFun := adjunctionMk _ ψ
      left_inv := by
        intro x
        refine Quot.inductionOn x ?_
        intro y
        rfl
      right_inv := by
        intro x
        rfl
      continuous_toFun := continuous_adjunction_lift _ _ (by
        intro x y hxy
        rcases hxy with ⟨z, _⟩
        exact (Set.notMem_empty _ z.property).elim) continuous_id
      continuous_invFun := continuous_adjunctionMk _ _ }
  let c := DifferentialGeometry.Cell.stdSimplexClosedCellHomeomorph 3
  let e := q.trans (Homeomorph.sumCongr c (Homeomorph.refl M))
  let _ : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
    DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2
  let _ : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
    DifferentialGeometry.Topology.Handle.closedCellIsManifold 2
  refine ⟨ClosedCell 3 ⊕ M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e, ?_⟩
  have hq_lower (x : M) : q (adjunctionLower ψ x) = Sum.inr x := rfl
  have hq_cell (x : Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) : q (adjunctionCell Subtype.val ψ x) = Sum.inl x := rfl
  have he_lower (x : M) : e (adjunctionLower ψ x) = Sum.inr x := by
    change (Homeomorph.sumCongr c (Homeomorph.refl M)) (q (adjunctionLower ψ x)) = _
    rw [hq_lower x]
    rfl
  have he_cell (x : Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) :
      e (adjunctionCell Subtype.val ψ x) = Sum.inl (c x) := by
    change (Homeomorph.sumCongr c (Homeomorph.refl M))
      (q (adjunctionCell Subtype.val ψ x)) = _
    rw [hq_cell x]
    rfl
  have hc_boundary (x : Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) :
      ‖((c x : ClosedCell 3).val : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔
        x.val ∈ stdSimplexBoundary 3 := by
    change ‖((DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
      (EuclideanSpace.equiv (Fin 3) ℝ).symm x).val : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ _
    simpa [stdSimplexBoundary, DifferentialGeometry.Simplex.boundary] using
      (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph_mem_sphere_iff
        (e := (EuclideanSpace.equiv (Fin 3) ℝ).symm) x)
  have h_lower : e '' (adjunctionLower ψ '' (𝓡∂ 3).boundary M) =
      Sum.inr '' (𝓡∂ 3).boundary M := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, he_lower z⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨adjunctionLower ψ y, ⟨y, hy, rfl⟩, he_lower y⟩
  have h_cell : e '' (adjunctionCell Subtype.val ψ '' {z | z.val ∈ stdSimplexBoundary 3}) =
      Sum.inl '' {z : ClosedCell 3 | ‖z.val‖ = 1} := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨c z, (hc_boundary z).mpr hz, he_cell z⟩
    · rintro ⟨y, hy, rfl⟩
      let z := c.symm y
      have hcz : c z = y := by
        dsimp [z]
        exact c.apply_symm_apply y
      have hz : z.val ∈ stdSimplexBoundary 3 := (hc_boundary z).mp (by
        rw [hcz]
        exact hy)
      exact ⟨adjunctionCell Subtype.val ψ z, ⟨z, hz, rfl⟩, by
        simpa [hcz] using he_cell z⟩
  rw [Set.image_union, h_lower, h_cell]
  rw [ModelWithCorners.boundary_disjointUnion]
  rw [DifferentialGeometry.Topology.Manifold.closedCell_boundary_eq_sphere 2]
  exact Set.union_comm _ _

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/IsSmoothHandleStageAdjunctionZero.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphereBandChart.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.Manifold

theorem exists_sphereProd_band_openPartialHomeomorph {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 3 / 2) :
    ∃ j : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ)
      (EuclideanSpace ℝ (Fin 2)),
      j.source = univ ∧ j.target = {w | |‖w‖ - 3 / 2| < ε} ∧
      ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ j univ ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ j.symm j.target ∧
      ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
        j '' (univ ×ˢ Icc (0 : ℝ) 1) = {w | 3 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2 + ε * κ} := by
  classical
  let τ : ℝ → ℝ := fun s => (Real.exp s - 1) / (Real.exp s + 1)
  let τi : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u))
  have hτ' : ∀ s, τ s = 1 - 2 / (Real.exp s + 1) := by
    intro s
    have : Real.exp s + 1 ≠ 0 := by positivity
    change (Real.exp s - 1) / (Real.exp s + 1) = _
    field_simp
    ring
  have hτb : ∀ s, -1 < τ s ∧ τ s < 1 := by
    intro s
    have he := Real.exp_pos s
    have h2 : 0 < 2 / (Real.exp s + 1) := by positivity
    have h3 : 2 / (Real.exp s + 1) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    rw [hτ']
    constructor <;> linarith
  have hτmono : StrictMono τ := by
    intro s t hst
    rw [hτ', hτ']
    have h1 := Real.exp_lt_exp.mpr hst
    have : 2 / (Real.exp t + 1) < 2 / (Real.exp s + 1) :=
      div_lt_div_of_pos_left two_pos (by positivity) (by linarith)
    linarith
  have hττi : ∀ u, -1 < u → u < 1 → τ (τi u) = u := by
    intro u h1 h2
    have hpos : 0 < (1 + u) / (1 - u) := div_pos (by linarith) (by linarith)
    change (Real.exp (Real.log ((1 + u) / (1 - u))) - 1) /
      (Real.exp (Real.log ((1 + u) / (1 - u))) + 1) = u
    rw [Real.exp_log hpos]
    have h3 : (1 : ℝ) - u ≠ 0 := by linarith
    field_simp
    ring
  have hτiτ : ∀ s, τi (τ s) = s := by
    intro s
    have he := Real.exp_pos s
    have h1 : (1 + τ s) / (1 - τ s) = Real.exp s := by
      change (1 + (Real.exp s - 1) / (Real.exp s + 1)) /
        (1 - (Real.exp s - 1) / (Real.exp s + 1)) = Real.exp s
      have h2 : Real.exp s + 1 ≠ 0 := by positivity
      field_simp
      ring
    change Real.log ((1 + τ s) / (1 - τ s)) = s
    rw [h1, Real.log_exp]
  have hτc : ContDiff ℝ ∞ τ := by
    have h1 : ContDiff ℝ ∞ Real.exp := Real.contDiff_exp
    exact (h1.sub contDiff_const).div (h1.add contDiff_const) fun s => by positivity
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let T : Set (EuclideanSpace ℝ (Fin 2)) := {w | |‖w‖ - 3 / 2| < ε}
  have hTpos : ∀ w ∈ T, 0 < ‖w‖ := by
    intro w hw
    have : |‖w‖ - 3 / 2| < ε := hw
    rw [abs_lt] at this
    linarith
  have hTu : ∀ w ∈ T, -1 < (‖w‖ - 3 / 2) / ε ∧ (‖w‖ - 3 / 2) / ε < 1 := by
    intro w hw
    have : |‖w‖ - 3 / 2| < ε := hw
    rw [abs_lt] at this
    constructor
    · rw [lt_div_iff₀ hε]
      linarith
    · rw [div_lt_iff₀ hε]
      linarith
  have hrpos : ∀ s, 0 < 3 / 2 + ε * τ s := by
    intro s
    have := hτb s
    nlinarith
  have hnorm : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
      ‖(3 / 2 + ε * τ q.2) • (q.1 : EuclideanSpace ℝ (Fin 2))‖ = 3 / 2 + ε * τ q.2 := by
    intro q
    rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_of_nonneg (hrpos _).le]
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have hscal : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞
      (fun w : EuclideanSpace ℝ (Fin 2) => τi ((‖w‖ - 3 / 2) / ε)) T := by
    refine contMDiffOn_iff_contDiffOn.mpr fun w hw => ?_
    have hw0 : w ≠ 0 := norm_pos_iff.mp (hTpos w hw)
    obtain ⟨hu1, hu2⟩ := hTu w hw
    have hn : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) => (‖w‖ - 3 / 2) / ε) w :=
      ((contDiffAt_norm ℝ hw0).sub contDiffAt_const).div_const ε
    have hq : ContDiffAt ℝ ∞ (fun u : ℝ => (1 + u) / (1 - u)) ((‖w‖ - 3 / 2) / ε) :=
      (contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id)
        (by change (1 : ℝ) - (‖w‖ - 3 / 2) / ε ≠ 0; linarith)
    have hl : ContDiffAt ℝ ∞ Real.log ((1 + (‖w‖ - 3 / 2) / ε) / (1 - (‖w‖ - 3 / 2) / ε)) :=
      Real.contDiffAt_log.mpr (div_pos (by linarith) (by linarith)).ne'
    exact (hl.comp w (hq.comp w hn)).contDiffWithinAt
  have hinvs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun w : EuclideanSpace ℝ (Fin 2) => (sphereDirection v₀ w, τi ((‖w‖ - 3 / 2) / ε))) T :=
    ContMDiffOn.prodMk ((contMDiffOn_sphereDirection v₀).mono fun w hw =>
      norm_pos_iff.mp (hTpos w hw)) hscal
  have hfs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ =>
        (3 / 2 + ε * τ q.2) • (q.1 : EuclideanSpace ℝ (Fin 2))) := by
    have hr : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ => 3 / 2 + ε * τ q.2) :=
      (contDiff_const.add (contDiff_const.mul hτc)).contMDiff.comp contMDiff_snd
    have hz : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ =>
          (q.1 : EuclideanSpace ℝ (Fin 2))) :=
      contMDiff_coe_sphere.comp contMDiff_fst
    exact hr.smul hz
  let j : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ)
      (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun q => (3 / 2 + ε * τ q.2) • (q.1 : EuclideanSpace ℝ (Fin 2))
      invFun := fun w => (sphereDirection v₀ w, τi ((‖w‖ - 3 / 2) / ε))
      source := univ
      target := T
      map_source' := fun q _ => by
        change |‖(3 / 2 + ε * τ q.2) • (q.1 : EuclideanSpace ℝ (Fin 2))‖ - 3 / 2| < ε
        rw [hnorm, add_sub_cancel_left, abs_mul, abs_of_pos hε]
        have h1 : |τ q.2| < 1 := abs_lt.mpr (hτb q.2)
        nlinarith [abs_nonneg (τ q.2)]
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => by
        apply Prod.ext
        · exact sphereDirection_pos_smul v₀ q.1 (hrpos q.2)
        · change τi ((‖(3 / 2 + ε * τ q.2) • (q.1 : EuclideanSpace ℝ (Fin 2))‖ - 3 / 2) / ε) =
            q.2
          rw [hnorm, add_sub_cancel_left, mul_div_cancel_left₀ _ hε.ne', hτiτ]
      right_inv' := fun w hw => by
        change (3 / 2 + ε * τ (τi ((‖w‖ - 3 / 2) / ε))) •
          (sphereDirection v₀ w : EuclideanSpace ℝ (Fin 2)) = w
        rw [hττi _ (hTu w hw).1 (hTu w hw).2, mul_div_cancel₀ _ hε.ne', add_sub_cancel]
        exact norm_smul_sphereDirection v₀ (norm_pos_iff.mp (hTpos w hw))
      open_source := isOpen_univ
      open_target := isOpen_lt (continuous_abs.comp (continuous_norm.sub continuous_const))
        continuous_const
      continuousOn_toFun := hfs.continuous.continuousOn
      continuousOn_invFun := hinvs.continuousOn }
  have hτ0 : τ 0 = 0 := by
    change (Real.exp 0 - 1) / (Real.exp 0 + 1) = 0
    simp
  have hτ1 : 0 < τ 1 := by
    change 0 < (Real.exp 1 - 1) / (Real.exp 1 + 1)
    have := Real.one_lt_exp_iff.mpr one_pos
    exact div_pos (by linarith) (by positivity)
  refine ⟨j, rfl, rfl, hfs.contMDiffOn, hinvs, τ 1, hτ1, (hτb 1).2, ?_⟩
  ext w
  constructor
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩
    change 3 / 2 ≤ ‖(3 / 2 + ε * τ q.2) • (q.1 : EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(3 / 2 + ε * τ q.2) • (q.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 3 / 2 + ε * τ 1
    rw [hnorm]
    have h0 : τ 0 ≤ τ q.2 := hτmono.monotone hq.1
    have h1 : τ q.2 ≤ τ 1 := hτmono.monotone hq.2
    rw [hτ0] at h0
    constructor <;> nlinarith
  · rintro ⟨hw1, hw2⟩
    have hwT : w ∈ T := by
      change |‖w‖ - 3 / 2| < ε
      rw [abs_lt]
      have := (hτb 1).2
      constructor <;> nlinarith
    refine ⟨j.symm w, ⟨mem_univ _, ?_⟩, j.right_inv hwT⟩
    set u := (‖w‖ - 3 / 2) / ε with hudef
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hε.le
    have hu1 : u ≤ τ 1 := by
      rw [hudef, div_le_iff₀ hε]
      linarith
    have hτs : τ (τi u) = u := hττi u (by linarith) (by linarith [(hτb 1).2])
    change 0 ≤ τi u ∧ τi u ≤ 1
    constructor
    · by_contra hn
      have := hτmono (not_le.mp hn)
      rw [hτs, hτ0] at this
      linarith
    · by_contra hn
      have := hτmono (not_le.mp hn)
      rw [hτs] at this
      linarith

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphereBandChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceAnnulusShrink.lean ======
section


open Set Metric Topology Schoenflies

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_localExtension_of_halfAnnulus_embedding
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    (e : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} → S) (he : Continuous e)
    (hinj : Function.Injective e) (u : Plane) (hu : ‖u‖ = 1) :
    ∃ κ : OpenPartialHomeomorph Plane S, u ∈ κ.source ∧
      (∀ v : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, v.val ∈ κ.source → κ v.val = e v) ∧
      ∀ v : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, e v ∈ κ.target → v.val ∈ κ.source := by
  classical
  set L : Set Plane := closedBall 0 1 ∩ closedBall u (1 / 4) with hLdef
  have hLA : ∀ x ∈ L, 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
    intro x hx
    refine ⟨?_, mem_closedBall_zero_iff.mp hx.1⟩
    have h1 := norm_sub_norm_le u x
    have h2 : ‖u - x‖ ≤ 1 / 4 := by
      rw [← dist_eq_norm, dist_comm]
      exact mem_closedBall.mp hx.2
    linarith
  have hLc : Convex ℝ L := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hLb : Bornology.IsBounded L := isBounded_closedBall.subset inter_subset_left
  have hLcl : IsClosed L := isClosed_closedBall.inter isClosed_closedBall
  have hLi : (interior L).Nonempty := by
    refine ⟨(7 / 8 : ℝ) • u, ?_⟩
    have hsub : ball (0 : Plane) 1 ∩ ball u (1 / 4) ⊆ L :=
      inter_subset_inter ball_subset_closedBall ball_subset_closedBall
    refine interior_maximal hsub (isOpen_ball.inter isOpen_ball) ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, hu, Real.norm_of_nonneg (by norm_num)]
      norm_num
    · have h78 : (7 / 8 : ℝ) • u - u = (-(1 / 8) : ℝ) • u := by
        rw [show (-(1 / 8) : ℝ) = 7 / 8 - 1 by norm_num, sub_smul, one_smul]
      rw [mem_ball, dist_eq_norm, h78, norm_smul, hu]
      norm_num
  obtain ⟨Γ, -, hΓc, hΓf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hLc hLi hLb
  rw [hLcl.closure_eq] at hΓc
  have hΓL : ∀ x ∈ L, Γ x ∈ closedBall (0 : Plane) 1 := fun x hx => hΓc ▸ ⟨x, hx, rfl⟩
  have hΓLs : ∀ w ∈ closedBall (0 : Plane) 1, Γ.symm w ∈ L := by
    intro w hw
    rw [← hΓc] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rwa [Γ.symm_apply_apply]
  have huL : u ∈ L := ⟨mem_closedBall_zero_iff.mpr hu.le, mem_closedBall_self (by norm_num)⟩
  have huf : u ∈ frontier L := by
    rw [hLcl.frontier_eq]
    refine ⟨huL, fun hi => ?_⟩
    have h1 : interior L ⊆ ball (0 : Plane) 1 := by
      calc interior L ⊆ interior (closedBall (0 : Plane) 1) := interior_mono inter_subset_left
        _ = ball 0 1 := interior_closedBall _ one_ne_zero
    have := mem_ball_zero_iff.mp (h1 hi)
    rw [hu] at this
    exact lt_irrefl 1 this
  have hΓu : ‖Γ u‖ = 1 := by
    have h : Γ u ∈ Γ '' frontier L := ⟨u, huf, rfl⟩
    rw [hΓf] at h
    exact mem_sphere_zero_iff_norm.mp h
  let eL : closedBall (0 : Plane) 1 → S := fun w => e ⟨Γ.symm w.val, hLA _ (hΓLs w.val w.2)⟩
  have heLc : Continuous eL :=
    he.comp ((Γ.symm.continuous.comp continuous_subtype_val).subtype_mk _)
  have heLi : Function.Injective eL := by
    intro w w' h
    have h1 := congrArg Subtype.val (hinj h)
    exact Subtype.ext (Γ.symm.injective h1)
  obtain ⟨κ', hκ'u, -, hκ'e, hκ'c⟩ := exists_localExtension_of_closedBall_embedding eL heLc
    heLi isOpen_univ (subset_univ _) (Γ u) hΓu
  let κ₁ : OpenPartialHomeomorph Plane S := Γ.toOpenPartialHomeomorph.trans κ'
  have hκ₁s : κ₁.source = Γ ⁻¹' κ'.source := by
    rw [OpenPartialHomeomorph.trans_source]
    simp
  have hκ₁app : ∀ x, κ₁ x = κ' (Γ x) := fun x => rfl
  have hκ₁e : ∀ x (hx : x ∈ L), x ∈ κ₁.source → κ₁ x = e ⟨x, hLA x hx⟩ := by
    intro x hx hxs
    rw [hκ₁app]
    have hΓx : Γ x ∈ κ'.source := by
      rw [hκ₁s] at hxs
      exact hxs
    rw [hκ'e ⟨Γ x, hΓL x hx⟩ hΓx]
    change e ⟨Γ.symm (Γ x), _⟩ = _
    congr 1
    exact Subtype.ext (Γ.symm_apply_apply x)
  have hAc : CompactSpace {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    refine (isCompact_iff_compactSpace (s := {x : Plane | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1})).mp ?_
    exact (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun x hx => mem_closedBall_zero_iff.mpr hx.2
  set K : Set S := e '' {v | 1 / 8 ≤ dist v.val u} with hKdef
  have hKc : IsClosed K := by
    refine (IsCompact.image ?_ he).isClosed
    exact (isClosed_le continuous_const
      (continuous_subtype_val.dist continuous_const)).isCompact
  have hus : u ∈ κ₁.source := by
    rw [hκ₁s]
    exact hκ'u
  have huK : κ₁ u ∉ K := by
    rw [hκ₁e u huL hus]
    rintro ⟨v, hv, hve⟩
    have := hinj hve
    rw [this] at hv
    change 1 / 8 ≤ dist u u at hv
    rw [dist_self] at hv
    norm_num at hv
  set O : Set Plane := ball u (1 / 8) ∩ (κ₁.source ∩ κ₁ ⁻¹' Kᶜ) with hOdef
  have hOo : IsOpen O := isOpen_ball.inter (κ₁.isOpen_inter_preimage hKc.isOpen_compl)
  have huO : u ∈ O := ⟨mem_ball_self (by norm_num), hus, huK⟩
  have hOL : ∀ x ∈ O, ‖x‖ ≤ 1 → x ∈ L := fun x hx h2 =>
    ⟨mem_closedBall_zero_iff.mpr h2, ball_subset_closedBall
      (ball_subset_ball (by norm_num) hx.1)⟩
  let κ := κ₁.restr O
  have hκs : κ.source = O := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hOo]
    exact inter_eq_right.mpr fun x hx => hx.2.1
  have hκapp : ∀ x, κ x = κ₁ x := fun x => rfl
  refine ⟨κ, hκs ▸ huO, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hκs] at hv
    rw [hκapp, hκ₁e v.val (hOL v.val hv v.2.2) hv.2.1]
  · have hy : κ.symm (e v) ∈ κ.source := κ.map_target hv
    have hyv : κ (κ.symm (e v)) = e v := κ.right_inv hv
    rw [hκs] at hy
    rw [hκapp] at hyv
    have hvK : e v ∉ K := by
      rw [← hyv]
      exact hy.2.2
    have hvd : dist v.val u < 1 / 8 := by
      by_contra hn
      exact hvK ⟨v, not_lt.mp hn, rfl⟩
    have hvL : v.val ∈ L := ⟨mem_closedBall_zero_iff.mpr v.2.2,
      mem_closedBall.mpr (by linarith)⟩
    have hvt : eL ⟨Γ v.val, hΓL _ hvL⟩ ∈ κ'.target := by
      have h1 : eL ⟨Γ v.val, hΓL _ hvL⟩ = e v := by
        change e ⟨Γ.symm (Γ v.val), _⟩ = e v
        congr 1
        exact Subtype.ext (Γ.symm_apply_apply _)
      have h2 : κ.symm (e v) ∈ κ₁.source := hy.2.1
      rw [hκ₁s] at h2
      rw [h1, ← hyv, hκ₁app]
      exact κ'.map_source h2
    have hvs : v.val ∈ κ₁.source := by
      rw [hκ₁s]
      exact hκ'c _ hvt
    have hvy : v.val = κ.symm (e v) := by
      refine κ₁.injOn hvs hy.2.1 ?_
      rw [hκ₁e v.val hvL hvs, hyv]
    rw [hκs, hvy]
    exact hy

theorem conjugateMap_halfAnnulus_apply
    {S : Type*} [TopologicalSpace S] {e : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} → S}
    {κ : OpenPartialHomeomorph Plane S}
    (hκe : ∀ v : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, v.val ∈ κ.source → κ v.val = e v)
    (hκc : ∀ v : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, e v ∈ κ.target → v.val ∈ κ.source)
    (σ : Plane ≃ₜ Plane) {C : Set Plane} (hCs : C ⊆ κ.source) (hσ : EqOn σ id Cᶜ)
    (v : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}) (hv : 1 / 2 ≤ ‖σ v.val‖ ∧ ‖σ v.val‖ ≤ 1) :
    κ.symm.conjugateMap σ (e v) = e ⟨σ v.val, hv⟩ := by
  by_cases h : e v ∈ κ.target
  · have hvs := hκc v h
    have hsymm : κ.symm (e v) = v.val := by
      rw [← hκe v hvs, κ.left_inv hvs]
    have hσs : σ v.val ∈ κ.source := by
      by_contra hn
      have hnC : σ v.val ∉ C := fun hc => hn (hCs hc)
      have heq : σ (σ v.val) = σ v.val := hσ hnC
      rw [σ.injective heq] at hn
      exact hn hvs
    rw [κ.symm.conjugateMap_of_mem _ (by rwa [κ.symm_source]), hsymm]
    change κ (σ v.val) = _
    exact hκe ⟨σ v.val, hv⟩ hσs
  · have hvs : v.val ∉ κ.source := fun hs => h (by rw [← hκe v hs]; exact κ.map_source hs)
    have hσv : σ v.val = v.val := hσ (fun hc => hvs (hCs hc))
    rw [κ.symm.conjugateMap_of_notMem _ (by rwa [κ.symm_source])]
    congr 1
    exact Subtype.ext hσv.symm

theorem half_le_norm_radialBandPush {a b : ℝ} {P Q : Plane → ℝ} (ha : 1 / 2 ≤ a)
    (hP : ∀ u, a < P u ∧ P u < b) (hQ : ∀ u, a < Q u ∧ Q u < b) {x : Plane}
    (hx : 1 / 2 ≤ ‖x‖) : 1 / 2 ≤ ‖radialBandPush a b P Q x‖ := by
  rcases le_or_gt ‖x‖ a with hxa | hxa
  · rw [radialBandPush_of_norm_le (fun u => (hP u).1) hxa]
    exact hx
  · rw [norm_radialBandPush (by linarith) hP hQ hxa]
    have := lt_radialProfile (hP (radialBandDirection a x)).1 (hP (radialBandDirection a x)).2
      (hQ (radialBandDirection a x)).1 (hQ (radialBandDirection a x)).2 hxa
    linarith

theorem exists_isotopy_shrink_halfAnnulus_outer
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    (e : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} → S) (he : Continuous e)
    (hinj : Function.Injective e) :
    ∃ s : ℝ, 1 / 2 < s ∧ s < 1 ∧ ∃ G : ℝ → S ≃ₜ S,
      Continuous (fun p : ℝ × S => G p.1 p.2) ∧
      Continuous (fun p : ℝ × S => (G p.1).symm p.2) ∧
      G 0 = Homeomorph.refl S ∧
      G 1 '' range e = e '' {v | ‖v.val‖ ≤ s} := by
  classical
  have hloc : ∀ u : {u : Plane // ‖u‖ = 1}, ∃ κ : OpenPartialHomeomorph Plane S,
      u.val ∈ κ.source ∧
      (∀ v : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, v.val ∈ κ.source → κ v.val = e v) ∧
      ∀ v : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, e v ∈ κ.target → v.val ∈ κ.source :=
    fun u => exists_localExtension_of_halfAnnulus_embedding e he hinj u.val u.2
  choose κ hκu hκe hκc using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : Plane) 1)
    (fun u => (κ u).open_source) (fun x hx => mem_iUnion.mpr
      ⟨⟨x, mem_sphere_zero_iff_norm.mp hx⟩, hκu _⟩)
  set ε : ℝ := min (δ / 4) (1 / 4) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεδ : ε ≤ δ / 4 := min_le_left _ _
  have hε1 : ε ≤ 1 / 4 := min_le_right _ _
  set a : ℝ := 1 - ε with hadef
  set b : ℝ := 1 + ε with hbdef
  set c : ℝ := ε / 2 with hcdef
  have ha : 0 < a := by linarith
  have hc : 0 < c := by linarith
  let β : Plane → Plane → ℝ := fun u y => max 0 (min 1 (2 - 2 * dist y u / ε))
  have hβc : ∀ u, Continuous (β u) := fun u =>
    continuous_const.max (continuous_const.min (continuous_const.sub
      ((continuous_const.mul (continuous_id.dist continuous_const)).div_const _)))
  have hβ01 : ∀ u y, 0 ≤ β u y ∧ β u y ≤ 1 := fun u y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hβone : ∀ u y, dist y u < ε / 2 → β u y = 1 := by
    intro u y h
    have h1 : 2 * dist y u / ε ≤ 1 := by
      rw [div_le_one₀ hε]
      linarith
    have h2 : 1 ≤ 2 - 2 * dist y u / ε := by linarith
    change max 0 (min 1 (2 - 2 * dist y u / ε)) = 1
    rw [min_eq_left h2, max_eq_right zero_le_one]
  have hβpos : ∀ u y, 0 < β u y → dist y u < ε := by
    intro u y h
    by_contra hn
    have hn' : ε ≤ dist y u := not_lt.mp hn
    have h1 : 2 ≤ 2 * dist y u / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have h0 : β u y = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    linarith
  have hrange : ∀ m : ℝ, 0 ≤ m → m ≤ 1 → a < 1 - c * m ∧ 1 - c * m < b := by
    intro m h0 h1
    constructor <;> nlinarith
  have hdist : ∀ x : Plane, a < ‖x‖ → dist x (radialBandDirection a x) = |‖x‖ - 1| := by
    intro x hx
    have hxpos : 0 < ‖x‖ := ha.trans hx
    have hid : ‖x‖ - 1 = (1 - ‖x‖⁻¹) * ‖x‖ := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hxpos.ne']
    rw [radialBandDirection_of_lt hx, dist_eq_norm,
      show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, hid, abs_mul, abs_of_pos hxpos]
  have key : ∀ L : List Plane, (∀ u ∈ L, ‖u‖ = 1) →
      ∃ M : Plane → ℝ, Continuous M ∧ (∀ y, 0 ≤ M y ∧ M y ≤ 1) ∧
        (∀ u ∈ L, ∀ y, β u y ≤ M y) ∧ ∃ G : ℝ → S ≃ₜ S,
          Continuous (fun p : ℝ × S => G p.1 p.2) ∧
          Continuous (fun p : ℝ × S => (G p.1).symm p.2) ∧
          G 0 = Homeomorph.refl S ∧
          G 1 '' range e =
            e '' {v | ‖v.val‖ ≤ 1 - c * M (radialBandDirection a v.val)} := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨fun _ => 0, continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩,
        fun u hu => by simp at hu, fun _ => Homeomorph.refl S, continuous_snd, continuous_snd,
        rfl, ?_⟩
      ext y
      simp only [mem_range, mem_image, Set.mem_ofPred_eq, mul_zero, sub_zero]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨v, v.2.2, rfl⟩
      · rintro ⟨v, -, rfl⟩
        exact ⟨e v, ⟨v, rfl⟩, rfl⟩
    | cons u L ih =>
      intro hL
      have hu : ‖u‖ = 1 := hL u (by simp)
      obtain ⟨M', hM'c, hM'01, hM'β, G', hG'c, hG'ci, hG'0, hG'img⟩ :=
        ih (fun w hw => hL w (by simp [hw]))
      obtain ⟨w, hw⟩ := hleb u (mem_sphere_zero_iff_norm.mpr hu)
      let P : ℝ × Plane → ℝ := fun z => 1 - c * M' z.2
      let Q : ℝ × Plane → ℝ := fun z => 1 - c * max (M' z.2) (max 0 (min 1 z.1) * β u z.2)
      have hQm : ∀ z : ℝ × Plane, 0 ≤ max (M' z.2) (max 0 (min 1 z.1) * β u z.2) ∧
          max (M' z.2) (max 0 (min 1 z.1) * β u z.2) ≤ 1 := by
        intro z
        have h1 : 0 ≤ max 0 (min 1 z.1) := le_max_left _ _
        have h2 : max 0 (min 1 z.1) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        refine ⟨(hM'01 _).1.trans (le_max_left _ _), max_le (hM'01 _).2 ?_⟩
        nlinarith [hβ01 u z.2]
      have hP : ∀ z, a < P z ∧ P z < b := fun z => hrange _ (hM'01 _).1 (hM'01 _).2
      have hQ : ∀ z, a < Q z ∧ Q z < b := fun z => hrange _ (hQm z).1 (hQm z).2
      have hPc : Continuous P :=
        continuous_const.sub (continuous_const.mul (hM'c.comp continuous_snd))
      have hQc : Continuous Q :=
        continuous_const.sub (continuous_const.mul ((hM'c.comp continuous_snd).max
          ((continuous_const.max (continuous_const.min continuous_fst)).fun_mul
            ((hβc u).comp continuous_snd))))
      obtain ⟨σ, hσc, hσci, hσeq⟩ := exists_radialBandPush_family ha hPc hQc hP hQ
      set C : Set Plane := closedBall u (δ / 2) with hCdef
      have hCs : C ⊆ (κ w).source := (closedBall_subset_ball (by linarith)).trans hw
      have hCc : IsCompact C := isCompact_closedBall _ _
      have hfix : ∀ t, EqOn (σ t) id Cᶜ ∧ EqOn (σ t).symm id Cᶜ := by
        intro t
        have hpt : ∀ x : Plane, x ∉ C →
            radialBandPush a b (fun y => P (t, y)) (fun y => Q (t, y)) x = x ∧
            radialBandPush a b (fun y => Q (t, y)) (fun y => P (t, y)) x = x := by
          intro x hx
          rcases le_or_gt ‖x‖ a with hxa | hxa
          · exact ⟨radialBandPush_of_norm_le (fun y => (hP (t, y)).1) hxa,
              radialBandPush_of_norm_le (fun y => (hQ (t, y)).1) hxa⟩
          rcases le_or_gt b ‖x‖ with hxb | hxb
          · exact ⟨radialBandPush_of_le_norm (fun y => (hP (t, y)).2) hxb,
              radialBandPush_of_le_norm (fun y => (hQ (t, y)).2) hxb⟩
          have hβ0 : β u (radialBandDirection a x) = 0 := by
            by_contra hne
            have hlt := hβpos u _ (lt_of_le_of_ne (hβ01 u _).1 (Ne.symm hne))
            apply hx
            rw [mem_closedBall]
            have h1 := hdist x hxa
            have h2 : |‖x‖ - 1| < ε := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
            calc dist x u ≤ dist x (radialBandDirection a x) +
                  dist (radialBandDirection a x) u := dist_triangle _ _ _
              _ ≤ δ / 2 := by rw [h1]; linarith
          have hPQ : P (t, radialBandDirection a x) = Q (t, radialBandDirection a x) := by
            change 1 - c * M' (radialBandDirection a x) = 1 - c * max (M' (radialBandDirection a x))
              (max 0 (min 1 t) * β u (radialBandDirection a x))
            rw [hβ0, mul_zero, max_eq_left (hM'01 _).1]
          exact ⟨radialBandPush_of_eq hPQ, radialBandPush_of_eq hPQ.symm⟩
        exact ⟨fun x hx => by rw [(hσeq t x).1]; exact (hpt x hx).1,
          fun x hx => by rw [(hσeq t x).2]; exact (hpt x hx).2⟩
      obtain ⟨J, hJc, hJci, hJeq, hJfix⟩ := (κ w).symm.exists_conjugate_homeomorph_family σ
        hσc hσci hCc (by rw [OpenPartialHomeomorph.symm_target]; exact hCs) hfix
      let G : ℝ → S ≃ₜ S := fun t => (G' t).trans (J t)
      have hGc : Continuous (fun p : ℝ × S => G p.1 p.2) :=
        hJc.comp (continuous_fst.prodMk hG'c)
      have hGci : Continuous (fun p : ℝ × S => (G p.1).symm p.2) :=
        hG'ci.comp (continuous_fst.prodMk hJci)
      have hσ0 : ∀ x, σ 0 x = x := by
        intro x
        rw [(hσeq 0 x).1]
        apply radialBandPush_of_eq
        change 1 - c * M' _ = 1 - c * max (M' _) (max 0 (min 1 0) * β u _)
        rw [min_eq_right zero_le_one, max_self, zero_mul, max_eq_left (hM'01 _).1]
      have hG0 : G 0 = Homeomorph.refl S := by
        ext y
        change J 0 (G' 0 y) = y
        rw [hG'0, (hJeq 0 _).1]
        change (κ w).symm.conjugateMap (σ 0) y = y
        by_cases hy : y ∈ (κ w).symm.source
        · rw [(κ w).symm.conjugateMap_of_mem _ hy, hσ0]
          exact (κ w).symm.left_inv hy
        · exact (κ w).symm.conjugateMap_of_notMem _ hy
      have hQ1 : ∀ y, Q (1, y) = 1 - c * max (M' y) (β u y) := by
        intro y
        change 1 - c * max (M' y) (max 0 (min 1 1) * β u y) = _
        rw [min_self, max_eq_right zero_le_one, one_mul]
      have hJ1 : ∀ v : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1},
          ∀ hv : 1 / 2 ≤ ‖σ 1 v.val‖ ∧ ‖σ 1 v.val‖ ≤ 1,
          J 1 (e v) = e ⟨σ 1 v.val, hv⟩ := by
        intro v hv
        rw [(hJeq 1 _).1]
        exact conjugateMap_halfAnnulus_apply (hκe w) (hκc w) (σ 1) hCs (hfix 1).1 v hv
      refine ⟨fun y => max (M' y) (β u y), hM'c.max (hβc u), fun y =>
        ⟨(hM'01 y).1.trans (le_max_left _ _), max_le (hM'01 y).2 (hβ01 u y).2⟩, ?_, G, hGc,
        hGci, hG0, ?_⟩
      · intro u' hu' y
        rcases List.mem_cons.mp hu' with rfl | hu'
        · exact le_max_right _ _
        · exact (hM'β u' hu' y).trans (le_max_left _ _)
      have himg : G 1 '' range e = J 1 '' (G' 1 '' range e) := by
        rw [← image_comp]
        rfl
      rw [himg, hG'img]
      ext y
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have hle : Q (1, radialBandDirection a v.val) ≤ P (1, radialBandDirection a v.val) := by
          rw [hQ1]
          change _ ≤ 1 - c * M' _
          nlinarith [le_max_left (M' (radialBandDirection a v.val))
            (β u (radialBandDirection a v.val))]
        have hnorm : ‖σ 1 v.val‖ ≤ ‖v.val‖ := by
          rw [(hσeq 1 _).1]
          exact norm_radialBandPush_le_norm ha (fun y => hP (1, y)) (fun y => hQ (1, y)) hle
        have hv1 : 1 / 2 ≤ ‖σ 1 v.val‖ ∧ ‖σ 1 v.val‖ ≤ 1 := by
          refine ⟨?_, hnorm.trans v.2.2⟩
          rw [(hσeq 1 _).1]
          exact half_le_norm_radialBandPush (by linarith) (fun y => hP (1, y))
            (fun y => hQ (1, y)) v.2.1
        refine ⟨⟨σ 1 v.val, hv1⟩, ?_, (hJ1 v hv1).symm⟩
        change ‖σ 1 v.val‖ ≤ 1 - c * max (M' (radialBandDirection a (σ 1 v.val)))
          (β u (radialBandDirection a (σ 1 v.val)))
        rw [(hσeq 1 _).1, radialBandDirection_radialBandPush ha (fun y => hP (1, y))
          (fun y => hQ (1, y)), ← hQ1]
        exact norm_radialBandPush_le ha (fun y => hP (1, y)) (fun y => hQ (1, y)) hv
      · rintro ⟨v', hv', rfl⟩
        have hv'Q : ‖v'.val‖ ≤ Q (1, radialBandDirection a v'.val) :=
          le_of_le_of_eq hv' (hQ1 _).symm
        have hxn : ‖(σ 1).symm v'.val‖ ≤ 1 - c * M' (radialBandDirection a v'.val) := by
          rw [(hσeq 1 _).2]
          exact norm_radialBandPush_le ha (fun y => hQ (1, y)) (fun y => hP (1, y)) hv'Q
        have hxd : radialBandDirection a ((σ 1).symm v'.val) =
            radialBandDirection a v'.val := by
          rw [(hσeq 1 _).2]
          exact radialBandDirection_radialBandPush ha (fun y => hQ (1, y)) (fun y => hP (1, y)) _
        have hx1 : 1 / 2 ≤ ‖(σ 1).symm v'.val‖ ∧ ‖(σ 1).symm v'.val‖ ≤ 1 := by
          refine ⟨?_, hxn.trans (by nlinarith [hM'01 (radialBandDirection a v'.val)])⟩
          rw [(hσeq 1 _).2]
          exact half_le_norm_radialBandPush (by linarith) (fun y => hQ (1, y))
            (fun y => hP (1, y)) v'.2.1
        have hσx : σ 1 ((σ 1).symm v'.val) = v'.val := (σ 1).apply_symm_apply _
        refine ⟨e ⟨(σ 1).symm v'.val, hx1⟩, ⟨⟨(σ 1).symm v'.val, hx1⟩, ?_, rfl⟩, ?_⟩
        · change ‖(σ 1).symm v'.val‖ ≤ 1 - c * M' (radialBandDirection a ((σ 1).symm v'.val))
          rw [hxd]
          exact hxn
        · have hv1 : 1 / 2 ≤ ‖σ 1 ((σ 1).symm v'.val)‖ ∧ ‖σ 1 ((σ 1).symm v'.val)‖ ≤ 1 := by
            rw [hσx]
            exact v'.2
          rw [hJ1 ⟨(σ 1).symm v'.val, hx1⟩ hv1]
          congr 1
          exact Subtype.ext hσx
  obtain ⟨T, hTs, hTf, hTcov⟩ :=
    finite_cover_balls_of_compact (isCompact_sphere (0 : Plane) 1) (half_pos hε)
  obtain ⟨M, -, hM01, hMβ, G, hGc, hGci, hG0, hGimg⟩ := key hTf.toFinset.toList (by
    intro u hu
    rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hu
    exact mem_sphere_zero_iff_norm.mp (hTs hu))
  refine ⟨1 - c, by linarith, by linarith, G, hGc, hGci, hG0, ?_⟩
  rw [hGimg]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv
    rcases le_or_gt ‖v.val‖ a with hva | hva
    · linarith
    · have hn1 : ‖radialBandDirection a v.val‖ = 1 := by
        rw [radialBandDirection_of_lt hva, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (ha.trans hva).ne']
      obtain ⟨u, huT, hud⟩ := mem_iUnion₂.mp (hTcov (mem_sphere_zero_iff_norm.mpr hn1))
      have hM1 : M (radialBandDirection a v.val) = 1 := by
        refine le_antisymm (hM01 _).2 ?_
        calc (1 : ℝ) = β u (radialBandDirection a v.val) :=
              (hβone u _ (mem_ball.mp hud)).symm
          _ ≤ M (radialBandDirection a v.val) := hMβ u (by simpa using huT) _
      rw [hM1, mul_one] at hv
      exact hv
  · intro hv
    have := (hM01 (radialBandDirection a v.val)).2
    nlinarith

theorem exists_isotopy_shrink_halfAnnulus
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    (e : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} → S) (he : Continuous e)
    (hinj : Function.Injective e) :
    ∃ a b : ℝ, 1 / 2 < a ∧ a < b ∧ b < 1 ∧ ∃ G : ℝ → S ≃ₜ S,
      Continuous (fun p : ℝ × S => G p.1 p.2) ∧
      Continuous (fun p : ℝ × S => (G p.1).symm p.2) ∧ G 0 = Homeomorph.refl S ∧
      G 1 '' range e = e '' {v | a ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ b} := by
  obtain ⟨s₁, hs₁, hs₁', G₁, hG₁c, hG₁i, hG₁0, hG₁img⟩ :=
    exists_isotopy_shrink_halfAnnulus_outer e he hinj
  set ℓ : ℝ → ℝ := fun r => s₁ - (s₁ - 1 / 2) * (2 * r - 1) with hℓ
  have hℓA : ∀ r, 1 / 2 ≤ r → r ≤ 1 → 1 / 2 ≤ ℓ r ∧ ℓ r ≤ s₁ := by
    intro r h1 h2
    constructor
    · change 1 / 2 ≤ s₁ - (s₁ - 1 / 2) * (2 * r - 1)
      nlinarith
    · change s₁ - (s₁ - 1 / 2) * (2 * r - 1) ≤ s₁
      nlinarith
  have hnorm : ∀ x : Plane, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → ‖(ℓ ‖x‖ / ‖x‖) • x‖ = ℓ ‖x‖ := by
    intro x h1 h2
    have hx : 0 < ‖x‖ := by linarith
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [(hℓA _ h1 h2).1]) hx.le),
      div_mul_cancel₀ _ hx.ne']
  let e₂ : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} → S := fun v =>
    e ⟨(ℓ ‖v.val‖ / ‖v.val‖) • v.val, by
      rw [hnorm _ v.2.1 v.2.2]
      exact ⟨(hℓA _ v.2.1 v.2.2).1, (hℓA _ v.2.1 v.2.2).2.trans hs₁'.le⟩⟩
  have he₂c : Continuous e₂ := by
    refine he.comp (Continuous.subtype_mk ?_ _)
    have hn : Continuous fun v : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} => ‖v.val‖ :=
      continuous_norm.comp continuous_subtype_val
    have hℓc : Continuous ℓ := continuous_const.sub (continuous_const.mul
      ((continuous_const.mul continuous_id).sub continuous_const))
    exact ((hℓc.comp hn).div hn fun v => by linarith [v.2.1]).smul continuous_subtype_val
  have hℓinj : ∀ r r', ℓ r = ℓ r' → r = r' := by
    intro r r' h
    change s₁ - (s₁ - 1 / 2) * (2 * r - 1) = s₁ - (s₁ - 1 / 2) * (2 * r' - 1) at h
    have h2 : (s₁ - 1 / 2) * (r - r') = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  have he₂i : Function.Injective e₂ := by
    intro v w h
    have h1 := congrArg Subtype.val (hinj h)
    change (ℓ ‖v.val‖ / ‖v.val‖) • v.val = (ℓ ‖w.val‖ / ‖w.val‖) • w.val at h1
    have hn := congrArg norm h1
    rw [hnorm _ v.2.1 v.2.2, hnorm _ w.2.1 w.2.2] at hn
    have hvw := hℓinj _ _ hn
    rw [hvw] at h1
    have hne : ℓ ‖w.val‖ / ‖w.val‖ ≠ 0 := by
      have := (hℓA _ w.2.1 w.2.2).1
      have : 0 < ‖w.val‖ := by linarith [w.2.1]
      positivity
    exact Subtype.ext (smul_right_injective Plane hne h1)
  have himg : ∀ s, 1 / 2 ≤ s → s ≤ 1 →
      e₂ '' {v | ‖v.val‖ ≤ s} = e '' {w | ℓ s ≤ ‖w.val‖ ∧ ‖w.val‖ ≤ s₁} := by
    intro s hs hs'
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨_, ?_, rfl⟩
      change ℓ s ≤ ‖(ℓ ‖v.val‖ / ‖v.val‖) • v.val‖ ∧ ‖(ℓ ‖v.val‖ / ‖v.val‖) • v.val‖ ≤ s₁
      rw [hnorm _ v.2.1 v.2.2]
      refine ⟨?_, (hℓA _ v.2.1 v.2.2).2⟩
      change s₁ - (s₁ - 1 / 2) * (2 * s - 1) ≤ s₁ - (s₁ - 1 / 2) * (2 * ‖v.val‖ - 1)
      have hv' : ‖v.val‖ ≤ s := hv
      nlinarith
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      have hwpos : 0 < ‖w.val‖ := by linarith [w.2.1]
      set r : ℝ := 1 / 2 + (s₁ - ‖w.val‖) / (2 * (s₁ - 1 / 2)) with hrdef
      have hden : 0 < 2 * (s₁ - 1 / 2) := by linarith
      have hℓr : ℓ r = ‖w.val‖ := by
        change s₁ - (s₁ - 1 / 2) * (2 * (1 / 2 + (s₁ - ‖w.val‖) / (2 * (s₁ - 1 / 2))) - 1) = _
        have hne : s₁ - 1 / 2 ≠ 0 := by linarith
        have h2 : 2 * (1 / 2 + (s₁ - ‖w.val‖) / (2 * (s₁ - 1 / 2))) - 1 =
            (s₁ - ‖w.val‖) / (s₁ - 1 / 2) := by
          field_simp
          ring
        rw [h2, mul_div_cancel₀ _ hne]
        ring
      have hr1 : 1 / 2 ≤ r := by
        have : 0 ≤ (s₁ - ‖w.val‖) / (2 * (s₁ - 1 / 2)) := div_nonneg (by linarith) hden.le
        linarith
      have hrs : r ≤ s := by
        have h1 : ℓ s ≤ ℓ r := by rw [hℓr]; exact hw1
        change s₁ - (s₁ - 1 / 2) * (2 * s - 1) ≤ s₁ - (s₁ - 1 / 2) * (2 * r - 1) at h1
        nlinarith
      have hrpos : 0 < r := by linarith
      have hvn : ‖(r / ‖w.val‖) • w.val‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrpos.le hwpos.le),
          div_mul_cancel₀ _ hwpos.ne']
      refine ⟨⟨(r / ‖w.val‖) • w.val, by rw [hvn]; exact ⟨hr1, hrs.trans hs'⟩⟩, ?_, ?_⟩
      · change ‖(r / ‖w.val‖) • w.val‖ ≤ s
        rw [hvn]
        exact hrs
      · change e ⟨(ℓ ‖(r / ‖w.val‖) • w.val‖ / ‖(r / ‖w.val‖) • w.val‖) •
          (r / ‖w.val‖) • w.val, _⟩ = e w
        congr 1
        apply Subtype.ext
        change (ℓ ‖(r / ‖w.val‖) • w.val‖ / ‖(r / ‖w.val‖) • w.val‖) •
          (r / ‖w.val‖) • w.val = w.val
        rw [hvn, hℓr, smul_smul]
        have : ‖w.val‖ / r * (r / ‖w.val‖) = 1 := by field_simp
        rw [this, one_smul]
  have hrange : range e₂ = e '' {v | ‖v.val‖ ≤ s₁} := by
    have h1 : range e₂ = e₂ '' {v | ‖v.val‖ ≤ 1} := by
      rw [← image_univ]
      congr 1
      ext v
      simp only [mem_univ, true_iff]
      exact v.2.2
    rw [h1, himg 1 (by norm_num) le_rfl]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq]
    have hℓ1 : ℓ 1 = 1 / 2 := by
      change s₁ - (s₁ - 1 / 2) * (2 * 1 - 1) = 1 / 2
      ring
    rw [hℓ1]
    exact ⟨fun h => h.2, fun h => ⟨v.2.1, h⟩⟩
  obtain ⟨s₂, hs₂, hs₂', G₂, hG₂c, hG₂i, hG₂0, hG₂img⟩ :=
    exists_isotopy_shrink_halfAnnulus_outer e₂ he₂c he₂i
  refine ⟨ℓ s₂, s₁, ?_, ?_, hs₁', fun t => (G₁ t).trans (G₂ t),
    hG₂c.comp (continuous_fst.prodMk hG₁c), hG₁i.comp (continuous_fst.prodMk hG₂i), ?_, ?_⟩
  · change 1 / 2 < s₁ - (s₁ - 1 / 2) * (2 * s₂ - 1)
    nlinarith
  · change s₁ - (s₁ - 1 / 2) * (2 * s₂ - 1) < s₁
    nlinarith
  · refine Homeomorph.ext fun y => ?_
    change G₂ 0 (G₁ 0 y) = y
    rw [hG₁0, hG₂0]
    rfl
  · have hcomp : ((fun t => (G₁ t).trans (G₂ t)) 1 : S ≃ₜ S) '' range e =
        G₂ 1 '' (G₁ 1 '' range e) := by
      rw [← image_comp]
      rfl
    rw [hcomp, hG₁img, ← hrange, hG₂img, himg s₂ hs₂.le hs₂'.le]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceAnnulusShrink.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SmoothAnnulusTaming.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_homeomorph_smooth_annulus_of_isClosedEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} → M)
    (hψ : IsClosedEmbedding ψ) (hψbd : range ψ ⊆ (𝓡∂ 3).boundary M) :
    ∃ θ : M ≃ₜ M, θ '' (𝓡∂ 3).boundary M = (𝓡∂ 3).boundary M ∧
      ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → M,
        IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ f ∧
        range f ⊆ (𝓡∂ 3).boundary M ∧
        θ '' range ψ = f '' (univ ×ˢ Icc (0 : ℝ) 1) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (BoundaryManifold (𝓡∂ 3) M) :=
    BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (BoundaryManifold (𝓡∂ 3) M) :=
    BoundaryManifold.isManifold (I := 𝓡∂ 3)
  obtain ⟨e, hec, hei, herange⟩ := exists_halfAnnulus_param_of_isClosedEmbedding ψ hψ hψbd
  obtain ⟨a, b, ha, hab, hb, Gs, hGsc, hGsi, hGs0, hGsimg⟩ :=
    exists_isotopy_shrink_halfAnnulus e hec hei
  obtain ⟨Φ, hΦs, hΦe⟩ := exists_openPartialHomeomorph_of_halfAnnulus_embedding e hec hei
  have hΦsub : {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖ ∧ ‖x‖ < 2} ⊆ Φ.source := by
    rw [hΦs]
  obtain ⟨Gc, hGcc, hGci, hGc0, δ, hδ, hδ2, c, hcs, hce, hcmax⟩ :=
    DifferentialGeometry.Manifold.exists_isotopy_smooth_annulus_core Φ hΦsub
  obtain ⟨j, hjs, hjt, hjsm, hjsi, κ, hκ, hκ1, hjimg⟩ :=
    exists_sphereProd_band_openPartialHomeomorph (ε := δ / 2) (by positivity) (by linarith)
  have hq2 : 3 / 2 + δ / 2 * κ < 2 := by nlinarith
  obtain ⟨J, hJc, hJi, hJ0, hJimg⟩ := exists_isotopy_radial_of_annulus_chart Φ hΦsub
    (r₁ := 2 * a) (r₂ := 2 * b) (q₁ := 3 / 2) (q₂ := 3 / 2 + δ / 2 * κ) (by linarith)
    (by linarith) (by linarith) (by norm_num) (by nlinarith) hq2
  let G : ℝ → BoundaryManifold (𝓡∂ 3) M ≃ₜ BoundaryManifold (𝓡∂ 3) M :=
    fun t => ((Gs t).trans (J t)).trans (Gc t)
  have hGc : Continuous (fun p : ℝ × BoundaryManifold (𝓡∂ 3) M => G p.1 p.2) :=
    hGcc.comp (continuous_fst.prodMk (hJc.comp (continuous_fst.prodMk hGsc)))
  have hGi : Continuous (fun p : ℝ × BoundaryManifold (𝓡∂ 3) M => (G p.1).symm p.2) :=
    hGsi.comp (continuous_fst.prodMk (hJi.comp (continuous_fst.prodMk hGci)))
  have hG0 : G 0 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun y => ?_
    change Gc 0 (J 0 (Gs 0 y)) = y
    rw [hGs0, hJ0, hGc0]
    rfl
  obtain ⟨θ, hθbd, hθ⟩ := exists_homeomorph_of_boundary_isotopy G hGc hGi hG0
  have hjc : ∀ w ∈ j.target, w ∈ c.source := by
    intro w hw
    rw [hjt] at hw
    rw [hcs]
    change |‖w‖ - 3 / 2| < δ
    have : |‖w‖ - 3 / 2| < δ / 2 := hw
    linarith
  let Fm := j.trans c
  have hFs : Fm.source = univ := by
    rw [OpenPartialHomeomorph.trans_source, hjs, univ_inter]
    exact eq_univ_of_forall fun q => hjc _ (j.map_source (hjs ▸ mem_univ q))
  have hcsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ c
      c.source := by
    have := contMDiffOn_symm_of_mem_maximalAtlas hcmax
    rwa [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_target] at this
  have hcsi : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      c.symm c.target := contMDiffOn_of_mem_maximalAtlas hcmax
  have hF : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞
      Fm univ :=
    hcsm.comp hjsm fun q _ => hjc _ (j.map_source (hjs ▸ mem_univ q))
  have hFi : ContMDiffOn (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      Fm.symm Fm.target := by
    have hsub : Fm.target ⊆ c.target ∩ c.symm ⁻¹' j.target := by
      intro y hy
      rw [OpenPartialHomeomorph.trans_target] at hy
      exact hy
    exact hjsi.comp (hcsi.mono fun y hy => (hsub hy).1) fun y hy => (hsub hy).2
  refine ⟨θ, hθbd, fun x => (Fm x : M),
    isSmoothEmbedding_coe_of_boundary_openPartialHomeomorph Fm hFs hF hFi, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (Fm x).2
  · have h1 : θ '' range ψ =
        (fun y : BoundaryManifold (𝓡∂ 3) M => (y : M)) '' (G 1 '' range e) := by
      rw [← herange, ← image_comp, ← image_comp]
      exact image_congr fun y _ => hθ y
    have h2 : G 1 '' range e = Gc 1 '' (J 1 '' (Gs 1 '' range e)) := by
      rw [← image_comp, ← image_comp]
      rfl
    have h3 : e '' {v | a ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ b} =
        Φ '' {x : EuclideanSpace ℝ (Fin 2) | 2 * a ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * b} := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨(2 : ℝ) • v.val, ?_, hΦe v (by linarith [hv.1]) (by linarith [hv.2])⟩
        change 2 * a ≤ ‖(2 : ℝ) • v.val‖ ∧ ‖(2 : ℝ) • v.val‖ ≤ 2 * b
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      · rintro ⟨x, hx, rfl⟩
        have hxn : ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          ring
        let v : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
          ⟨(1 / 2 : ℝ) • x, by rw [hxn]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
        refine ⟨v, ?_, ?_⟩
        · change a ≤ ‖(1 / 2 : ℝ) • x‖ ∧ ‖(1 / 2 : ℝ) • x‖ ≤ b
          rw [hxn]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · have h4 := hΦe v (by change 1 / 2 < ‖(1 / 2 : ℝ) • x‖; rw [hxn]; linarith [hx.1])
            (by change ‖(1 / 2 : ℝ) • x‖ < 1; rw [hxn]; linarith [hx.2])
          have h5 : (2 : ℝ) • v.val = x := by
            change (2 : ℝ) • (1 / 2 : ℝ) • x = x
            rw [smul_smul]
            norm_num
          rw [h5] at h4
          exact h4.symm
    have h6 : Gc 1 '' (Φ '' {x : EuclideanSpace ℝ (Fin 2) |
        3 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2 + δ / 2 * κ}) = c '' {x : EuclideanSpace ℝ (Fin 2) |
          3 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2 + δ / 2 * κ} := by
      rw [← image_comp]
      refine image_congr fun x hx => ?_
      have hxc : x ∈ c.source := by
        rw [hcs]
        change |‖x‖ - 3 / 2| < δ
        rw [abs_lt]
        constructor <;> nlinarith [hx.1, hx.2]
      exact (hce x hxc).symm
    have h7 : c '' {x : EuclideanSpace ℝ (Fin 2) | 3 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2 + δ / 2 * κ} =
        Fm '' (univ ×ˢ Icc (0 : ℝ) 1) := by
      rw [← hjimg, ← image_comp]
      rfl
    rw [h1, h2, hGsimg, h3, hJimg, h6, h7, ← image_comp]
    rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SmoothAnnulusTaming.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceDiskMove.lean ======
section


open Set Metric Topology Schoenflies

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.PlanarJordan

theorem exists_openPartialHomeomorph_ball_of_closedBall_embedding
    {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
    (e : closedBall (0 : Plane) 1 → S) (he : Continuous e) (hinj : Function.Injective e) :
    ∃ κ : OpenPartialHomeomorph Plane S, κ.source = ball 0 1 ∧
      ∀ v : closedBall (0 : Plane) 1, v.val ∈ ball (0 : Plane) 1 → κ v.val = e v := by
  classical
  let F : Plane → S := fun x =>
    if hx : x ∈ closedBall (0 : Plane) 1 then e ⟨x, hx⟩
    else e ⟨0, mem_closedBall_self zero_le_one⟩
  have hFv : ∀ v : closedBall (0 : Plane) 1, F v.val = e v := fun v => dite_eq_left v.2
  have hFc : ContinuousOn F (ball (0 : Plane) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (ball (0 : Plane) 1).domRestrict F =
        e ∘ (fun x : ball (0 : Plane) 1 => (⟨x.val, ball_subset_closedBall x.2⟩ :
          closedBall (0 : Plane) 1)) := by
      funext x
      exact hFv ⟨x.val, ball_subset_closedBall x.2⟩
    rw [h]
    exact he.comp (continuous_subtype_val.subtype_mk _)
  have hFinj : InjOn F (ball (0 : Plane) 1) := by
    intro x hx y hy hxy
    have h := hinj ((hFv ⟨x, ball_subset_closedBall hx⟩).symm.trans
      (hxy.trans (hFv ⟨y, ball_subset_closedBall hy⟩)))
    exact congrArg (fun w : closedBall (0 : Plane) 1 => w.val) h
  let e₀ := hFinj.toPartialEquiv F (ball (0 : Plane) 1)
  have hopen : IsOpenMap ((ball (0 : Plane) 1).domRestrict F) := by
    intro V hV
    have hV' : IsOpen (Subtype.val '' V) := isOpen_ball.isOpenMap_subtype_val V hV
    have hVb : Subtype.val '' V ⊆ ball (0 : Plane) 1 := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have himage : (ball (0 : Plane) 1).domRestrict F '' V = F '' (Subtype.val '' V) := by
      rw [← image_comp]
      rfl
    rw [himage]
    exact isOpen_image_of_continuousOn_injOn (E := Plane) hV' (hFc.mono hVb) (hFinj.mono hVb)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e₀ hFc hopen isOpen_ball, rfl,
    fun v _ => hFv v⟩

theorem exists_isotopy_closedBall_embedding_onto
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    (e : closedBall (0 : Plane) 1 → S) (he : Continuous e) (hinj : Function.Injective e)
    {W : Set S} (hW : IsOpen W) (hDW : range e ⊆ W) :
    ∃ O : Set S, IsOpen O ∧ O.Nonempty ∧ O ⊆ W ∧
      ∀ g : closedBall (0 : Plane) 1 → S, Continuous g → Function.Injective g → range g ⊆ O →
        ∃ G : ℝ → S ≃ₜ S, Continuous (fun p : ℝ × S => G p.1 p.2) ∧
          Continuous (fun p : ℝ × S => (G p.1).symm p.2) ∧ G 0 = Homeomorph.refl S ∧
          (∃ K : Set S, IsCompact K ∧ K ⊆ W ∧ ∀ t, EqOn (G t) id Kᶜ) ∧
          G 1 '' range e = range g := by
  classical
  obtain ⟨s, hs0, hs1, G₁, hG₁c, hG₁ci, hG₁0, ⟨K₁, hK₁c, hK₁W, hK₁fix⟩, hG₁img⟩ :=
    exists_isotopy_shrink_closedBall_embedding e he hinj hW hDW
  obtain ⟨κ, hκs, hκe⟩ := exists_openPartialHomeomorph_ball_of_closedBall_embedding e he hinj
  have hκt : κ.target ⊆ range e := by
    intro y hy
    have hx := κ.map_target hy
    rw [hκs] at hx
    exact ⟨⟨κ.symm y, ball_subset_closedBall hx⟩,
      (hκe ⟨κ.symm y, ball_subset_closedBall hx⟩ hx).symm.trans (κ.right_inv hy)⟩
  have hsub : ball (0 : Plane) s ⊆ κ.source := by
    rw [hκs]
    exact ball_subset_ball hs1.le
  refine ⟨κ '' ball 0 s, κ.isOpen_image_of_subset_source isOpen_ball hsub,
    ⟨κ 0, 0, mem_ball_self hs0, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hDW (hκt (κ.map_source (hsub hx)))
  intro g hg hginj hgO
  have hgt : ∀ v, g v ∈ κ.target := by
    intro v
    obtain ⟨x, hx, hxe⟩ := hgO ⟨v, rfl⟩
    rw [← hxe]
    exact κ.map_source (hsub hx)
  let g' : closedBall (0 : Plane) 1 → Plane := fun v => κ.symm (g v)
  have hg'c : Continuous g' := κ.continuousOn_symm.comp_continuous hg hgt
  have hg'inj : Function.Injective g' := fun v w h => hginj (κ.symm.injOn (hgt v) (hgt w) h)
  have hg'ball : ∀ v, g' v ∈ ball (0 : Plane) s := by
    intro v
    obtain ⟨x, hx, hxe⟩ := hgO ⟨v, rfl⟩
    change κ.symm (g v) ∈ _
    rw [← hxe, κ.left_inv (hsub hx)]
    exact hx
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_extending_closedBall_embedding g' hg'c hg'inj
  have hΦB : Φ '' closedBall (0 : Plane) 1 = range g' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hΦ ⟨x, hx⟩).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.2, hΦ v⟩
  have hΨ : (Homeomorph.smulOfNeZero s hs0.ne' : Plane ≃ₜ Plane) '' closedBall (0 : Plane) 1 =
      closedBall 0 s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      change ‖s • x‖ ≤ s
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      nlinarith [norm_nonneg x]
    · intro hy
      refine ⟨s⁻¹ • y, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le,
          inv_mul_le_iff₀ hs0, mul_one]
        exact mem_closedBall_zero_iff.mp hy
      · change s • s⁻¹ • y = y
        rw [smul_inv_smul₀ hs0.ne']
  let φ₁ : closedBall (0 : Plane) s ≃ₜ closedBall (0 : Plane) 1 :=
    (((Homeomorph.smulOfNeZero s hs0.ne' : Plane ≃ₜ Plane).image
      (closedBall (0 : Plane) 1)).trans (Homeomorph.setCongr hΨ)).symm
  let φ₂ : (Φ '' closedBall (0 : Plane) 1 : Set Plane) ≃ₜ closedBall (0 : Plane) 1 :=
    (Φ.image (closedBall (0 : Plane) 1)).symm
  have hC₁ := closure_inside_frontier_eq_of_homeomorphClosedBall φ₁
  have hC₂ := closure_inside_frontier_eq_of_homeomorphClosedBall φ₂
  set t₁ : ℝ := (1 + s) / 2 with ht₁
  have hU₁ : closedBall (0 : Plane) s ⊆ ball 0 t₁ := closedBall_subset_ball (by linarith)
  have hU₂ : Φ '' closedBall (0 : Plane) 1 ⊆ ball 0 t₁ := by
    rw [hΦB]
    rintro _ ⟨v, rfl⟩
    exact ball_subset_ball (by linarith) (hg'ball v)
  obtain ⟨m, hm, hmfix⟩ := Homeomorph.exists_image_closed_region_eqOn_compl
    (isJordanCurve_frontier_of_homeomorphClosedBall φ₁)
    (isJordanCurve_frontier_of_homeomorphClosedBall φ₂) isOpen_ball
    (convex_ball (0 : Plane) t₁).isPreconnected (by rw [hC₁]; exact hU₁) (by rw [hC₂]; exact hU₂)
  rw [hC₁, hC₂] at hm
  obtain ⟨H, hHc, hHci, hH0, hH1, hHfix, -, -⟩ := m.alexander_trick (R := t₁) (by linarith) hmfix
  have hHfix' : ∀ p, EqOn (H p) id (closedBall (0 : Plane) t₁)ᶜ ∧
      EqOn (H p).symm id (closedBall (0 : Plane) t₁)ᶜ := fun p =>
    ⟨(hHfix p).1.mono (compl_subset_compl.mpr ball_subset_closedBall),
      (hHfix p).2.mono (compl_subset_compl.mpr ball_subset_closedBall)⟩
  have hCs : closedBall (0 : Plane) t₁ ⊆ κ.source := by
    rw [hκs]
    exact closedBall_subset_ball (by linarith)
  obtain ⟨J, hJc, hJci, hJeq, hJfix⟩ := κ.symm.exists_conjugate_homeomorph_family H hHc hHci
    (isCompact_closedBall _ _) (by rw [OpenPartialHomeomorph.symm_target]; exact hCs) hHfix'
  let G : ℝ → S ≃ₜ S := fun t => (G₁ t).trans (J t)
  have hGc : Continuous (fun p : ℝ × S => G p.1 p.2) :=
    hJc.comp (continuous_fst.prodMk hG₁c)
  have hGci : Continuous (fun p : ℝ × S => (G p.1).symm p.2) :=
    hG₁ci.comp (continuous_fst.prodMk hJci)
  have hG0 : G 0 = Homeomorph.refl S := by
    ext y
    change J 0 (G₁ 0 y) = y
    rw [hG₁0, (hJeq 0 _).1, hH0]
    change κ.symm.conjugateMap (Homeomorph.refl Plane) y = y
    by_cases hy : y ∈ κ.symm.source
    · rw [κ.symm.conjugateMap_of_mem _ hy]
      exact κ.symm.left_inv hy
    · exact κ.symm.conjugateMap_of_notMem _ hy
  have hKc : IsCompact (K₁ ∪ κ '' closedBall (0 : Plane) t₁) :=
    hK₁c.union ((isCompact_closedBall _ _).image_of_continuousOn (κ.continuousOn.mono hCs))
  have hKW : K₁ ∪ κ '' closedBall (0 : Plane) t₁ ⊆ W := union_subset hK₁W (by
    rintro _ ⟨x, hx, rfl⟩
    exact hDW (hκt (κ.map_source (hCs hx))))
  have hKfix : ∀ t, EqOn (G t) id (K₁ ∪ κ '' closedBall (0 : Plane) t₁)ᶜ := by
    intro t y hy
    rw [mem_compl_iff, mem_union, not_or] at hy
    have hyC : y ∉ κ.symm.symm '' closedBall (0 : Plane) t₁ := by
      rw [OpenPartialHomeomorph.symm_symm]
      exact hy.2
    change J t (G₁ t y) = y
    rw [hK₁fix t hy.1]
    exact (hJfix t).1 hyC
  refine ⟨G, hGc, hGci, hG0, ⟨_, hKc, hKW, hKfix⟩, ?_⟩
  have himg : G 1 '' range e = J 1 '' (G₁ 1 '' range e) := by
    rw [← image_comp]
    rfl
  have hD : e '' {v : closedBall (0 : Plane) 1 | ‖v.val‖ ≤ s} = κ '' closedBall 0 s := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.val, mem_closedBall_zero_iff.mpr hv,
        hκe v (mem_ball_zero_iff.mpr (lt_of_le_of_lt hv hs1))⟩
    · rintro ⟨x, hx, rfl⟩
      have hx1 : x ∈ closedBall (0 : Plane) 1 := closedBall_subset_closedBall hs1.le hx
      exact ⟨⟨x, hx1⟩, mem_closedBall_zero_iff.mp hx, (hκe ⟨x, hx1⟩
        (mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx) hs1))).symm⟩
  have hJκ : ∀ x ∈ ball (0 : Plane) 1, J 1 (κ x) = κ (m x) := by
    intro x hx
    have hxs : x ∈ κ.source := by
      rw [hκs]
      exact hx
    rw [(hJeq 1 _).1, κ.symm.conjugateMap_of_mem _ (κ.map_source hxs), κ.left_inv hxs, hH1]
    rfl
  rw [himg, hG₁img, hD]
  calc J 1 '' (κ '' closedBall (0 : Plane) s) = κ '' (m '' closedBall (0 : Plane) s) := by
        rw [← image_comp, ← image_comp]
        exact image_congr fun x hx => hJκ x (closedBall_subset_ball (by linarith) hx)
    _ = κ '' range g' := by rw [hm, hΦB]
    _ = range g := by
        rw [← range_comp]
        exact congrArg range (funext fun v => κ.right_inv (hgt v))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceDiskMove.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SmoothBoundaryDisksTaming.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_homeomorph_smooth_disks_of_isClosedEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} → M)
    (hψ : IsClosedEmbedding ψ) (hψbd : range ψ ⊆ (𝓡∂ 3).boundary M) :
    ∃ θ : M ≃ₜ M, θ '' (𝓡∂ 3).boundary M = (𝓡∂ 3).boundary M ∧
      ∃ f : Fin 2 → EuclideanSpace ℝ (Fin 2) → M,
        (∀ j, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (f j)) ∧
        (∀ j, range (f j) ⊆ (𝓡∂ 3).boundary M) ∧
        Disjoint (range (f 0)) (range (f 1)) ∧
        θ '' range ψ = ⋃ j, f j '' Metric.closedBall 0 1 := by
  classical
  have hBc : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (BoundaryManifold (𝓡∂ 3) M) :=
    BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
  have hdisk : ∀ c : ℝ, (c = 0 ∨ c = 1) →
      ∃ d : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
        Continuous d ∧ Function.Injective d ∧ range d = ψ '' {z | z.val.val.2 = c} := by
    intro c hc
    have hcI : c ∈ Icc (0 : ℝ) 1 := by
      rcases hc with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hc2 : c ∈ ({0, 1} : Set ℝ) := by
      rcases hc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hp2 : ∀ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (prismBallHomeomorph.symm (w, ⟨c, hcI⟩)).val.2 = c := fun w =>
      congrArg (fun x => (x.2 : ℝ)) (prismBallHomeomorph.apply_symm_apply (w, ⟨c, hcI⟩))
    let z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
          z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := fun w =>
      ⟨prismBallHomeomorph.symm (w, ⟨c, hcI⟩),
        (prismBallHomeomorph.symm (w, ⟨c, hcI⟩)).2.1, by rw [hp2 w]; exact hc2⟩
    have hzc : Continuous z :=
      (prismBallHomeomorph.symm.continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _
    refine ⟨fun w => ψ (z w), hψ.continuous.comp hzc, fun w w' h => ?_, ?_⟩
    · have h1 : z w = z w' := hψ.injective h
      have h2 := congrArg (fun q : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
          z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} => (prismBallHomeomorph q.val).1) h1
      simpa only [z, Homeomorph.apply_symm_apply] using h2
    · ext y
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨z w, hp2 w, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨(prismBallHomeomorph q.val).1, congrArg ψ (Subtype.ext ?_)⟩
        change prismBallHomeomorph.symm ((prismBallHomeomorph q.val).1, ⟨c, hcI⟩) = q.val
        have hpq : prismBallHomeomorph q.val = ((prismBallHomeomorph q.val).1, ⟨c, hcI⟩) :=
          Prod.ext rfl (Subtype.ext hq)
        rw [← hpq, Homeomorph.symm_apply_apply]
  obtain ⟨d₀, hd₀c, hd₀i, hd₀r⟩ := hdisk 0 (Or.inl rfl)
  obtain ⟨d₁, hd₁c, hd₁i, hd₁r⟩ := hdisk 1 (Or.inr rfl)
  have hrange : range ψ = range d₀ ∪ range d₁ := by
    rw [hd₀r, hd₁r, ← image_union, ← image_univ]
    congr 1
    ext z
    simp only [mem_univ, mem_union, Set.mem_ofPred_eq, true_iff]
    exact z.2.2
  have hdisj : Disjoint (range d₀) (range d₁) := by
    rw [hd₀r, hd₁r, disjoint_image_iff hψ.injective, Set.disjoint_left]
    intro z h0 h1
    have h0' : z.val.val.2 = 0 := h0
    have h1' : z.val.val.2 = 1 := h1
    rw [h0'] at h1'
    exact zero_ne_one h1'
  have hmem₀ : ∀ w, d₀ w ∈ (𝓡∂ 3).boundary M := fun w =>
    hψbd (by rw [hrange]; exact Or.inl ⟨w, rfl⟩)
  have hmem₁ : ∀ w, d₁ w ∈ (𝓡∂ 3).boundary M := fun w =>
    hψbd (by rw [hrange]; exact Or.inr ⟨w, rfl⟩)
  let e₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → BoundaryManifold (𝓡∂ 3) M :=
    fun w => ⟨d₀ w, hmem₀ w⟩
  let e₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → BoundaryManifold (𝓡∂ 3) M :=
    fun w => ⟨d₁ w, hmem₁ w⟩
  have he₀c : Continuous e₀ := hd₀c.subtype_mk _
  have he₁c : Continuous e₁ := hd₁c.subtype_mk _
  have he₀i : Function.Injective e₀ := fun w w' h => hd₀i (congrArg Subtype.val h)
  have he₁i : Function.Injective e₁ := fun w w' h => hd₁i (congrArg Subtype.val h)
  have hdisjB : Disjoint (range e₀) (range e₁) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
    exact Set.disjoint_left.mp hdisj ⟨w, rfl⟩ ⟨w', congrArg Subtype.val hw'⟩
  obtain ⟨W₀, W₁, hW₀, hW₁, hK₀W, hK₁W, hWW⟩ :=
    SeparatedNhds.of_isCompact_isCompact (isCompact_range he₀c) (isCompact_range he₁c) hdisjB
  obtain ⟨O₀, hO₀, hO₀ne, hO₀W, hmove₀⟩ :=
    exists_isotopy_closedBall_embedding_onto e₀ he₀c he₀i hW₀ hK₀W
  obtain ⟨O₁, hO₁, hO₁ne, hO₁W, hmove₁⟩ :=
    exists_isotopy_closedBall_embedding_onto e₁ he₁c he₁i hW₁ hK₁W
  have hsmooth : ∀ O : Set (BoundaryManifold (𝓡∂ 3) M), IsOpen O → O.Nonempty →
      ∃ f : EuclideanSpace ℝ (Fin 2) → M, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f ∧
        range f ⊆ (𝓡∂ 3).boundary M ∧
        ∀ w (h : f w ∈ (𝓡∂ 3).boundary M), (⟨f w, h⟩ : BoundaryManifold (𝓡∂ 3) M) ∈ O := by
    rintro O hO ⟨b, hb⟩
    obtain ⟨t, ht, hOt⟩ := isOpen_induced_iff.mp hO
    rw [← hOt] at hb
    obtain ⟨f, hf, hfbd, hft⟩ := exists_isSmoothEmbedding_plane_boundary_subset ht b.2 hb
    refine ⟨f, hf, hfbd, fun w h => ?_⟩
    rw [← hOt]
    exact hft ⟨w, rfl⟩
  obtain ⟨f₀, hf₀, hf₀bd, hf₀O⟩ := hsmooth O₀ hO₀ hO₀ne
  obtain ⟨f₁, hf₁, hf₁bd, hf₁O⟩ := hsmooth O₁ hO₁ hO₁ne
  let g₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → BoundaryManifold (𝓡∂ 3) M :=
    fun w => ⟨f₀ w.val, hf₀bd ⟨w.val, rfl⟩⟩
  let g₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → BoundaryManifold (𝓡∂ 3) M :=
    fun w => ⟨f₁ w.val, hf₁bd ⟨w.val, rfl⟩⟩
  have hg₀c : Continuous g₀ :=
    (hf₀.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _
  have hg₁c : Continuous g₁ :=
    (hf₁.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _
  have hg₀i : Function.Injective g₀ := fun w w' h =>
    Subtype.ext (hf₀.isEmbedding.injective (congrArg Subtype.val h))
  have hg₁i : Function.Injective g₁ := fun w w' h =>
    Subtype.ext (hf₁.isEmbedding.injective (congrArg Subtype.val h))
  have hg₀O : range g₀ ⊆ O₀ := by
    rintro _ ⟨w, rfl⟩
    exact hf₀O w.val _
  have hg₁O : range g₁ ⊆ O₁ := by
    rintro _ ⟨w, rfl⟩
    exact hf₁O w.val _
  obtain ⟨G₀, hG₀c, hG₀ci, hG₀0, ⟨K₀, -, hK₀W₀, hK₀fix⟩, hG₀img⟩ := hmove₀ g₀ hg₀c hg₀i hg₀O
  obtain ⟨G₁, hG₁c, hG₁ci, hG₁0, ⟨K₁, -, hK₁W₁, hK₁fix⟩, hG₁img⟩ := hmove₁ g₁ hg₁c hg₁i hg₁O
  let G : ℝ → BoundaryManifold (𝓡∂ 3) M ≃ₜ BoundaryManifold (𝓡∂ 3) M :=
    fun t => (G₀ t).trans (G₁ t)
  have hGc : Continuous (fun p : ℝ × BoundaryManifold (𝓡∂ 3) M => G p.1 p.2) :=
    hG₁c.comp (continuous_fst.prodMk hG₀c)
  have hGci : Continuous (fun p : ℝ × BoundaryManifold (𝓡∂ 3) M => (G p.1).symm p.2) :=
    hG₀ci.comp (continuous_fst.prodMk hG₁ci)
  have hG0 : G 0 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun y => ?_
    change G₁ 0 (G₀ 0 y) = y
    rw [hG₀0, hG₁0]
    rfl
  obtain ⟨θ, hθbd, hθ⟩ := exists_homeomorph_of_boundary_isotopy G hGc hGci hG0
  have hGimg : ∀ s : Set (BoundaryManifold (𝓡∂ 3) M), G 1 '' s = G₁ 1 '' (G₀ 1 '' s) := by
    intro s
    rw [← image_comp]
    rfl
  have hG1₀ : G 1 '' range e₀ = range g₀ := by
    rw [hGimg, hG₀img]
    refine EqOn.image_eq_self fun y hy => hK₁fix 1 fun hyK => ?_
    exact Set.disjoint_left.mp hWW (hO₀W (hg₀O hy)) (hK₁W₁ hyK)
  have hG1₁ : G 1 '' range e₁ = range g₁ := by
    have hfix : EqOn (G₀ 1) id (range e₁) := fun y hy => hK₀fix 1 fun hyK =>
      Set.disjoint_left.mp hWW (hK₀W₀ hyK) (hK₁W hy)
    rw [hGimg, hfix.image_eq_self, hG₁img]
  let ι : BoundaryManifold (𝓡∂ 3) M → M := fun b => b.val
  have hθimg : ∀ s : Set (BoundaryManifold (𝓡∂ 3) M),
      θ '' (ι '' s) = ι '' (G 1 '' s) := by
    intro s
    rw [← image_comp, ← image_comp]
    exact image_congr fun b _ => hθ b
  have hrange' : range ψ = ι '' (range e₀ ∪ range e₁) := by
    rw [hrange, image_union, ← range_comp, ← range_comp]
    rfl
  have hgv : ∀ (f : EuclideanSpace ℝ (Fin 2) → M)
      (g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → BoundaryManifold (𝓡∂ 3) M),
      (∀ w, ι (g w) = f w.val) → ι '' range g = f '' Metric.closedBall 0 1 := by
    intro f g hg
    rw [← range_comp]
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.val, w.2, (hg w).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, hg ⟨x, hx⟩⟩
  refine ⟨θ, hθbd, ![f₀, f₁], Fin.forall_fin_two.mpr ⟨hf₀, hf₁⟩,
    Fin.forall_fin_two.mpr ⟨hf₀bd, hf₁bd⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
    have h0 : (⟨f₀ w, hf₀bd ⟨w, rfl⟩⟩ : BoundaryManifold (𝓡∂ 3) M) ∈ O₀ := hf₀O w _
    have h1 : (⟨f₁ w', hf₁bd ⟨w', rfl⟩⟩ : BoundaryManifold (𝓡∂ 3) M) ∈ O₁ := hf₁O w' _
    have heq : (⟨f₁ w', hf₁bd ⟨w', rfl⟩⟩ : BoundaryManifold (𝓡∂ 3) M) =
        ⟨f₀ w, hf₀bd ⟨w, rfl⟩⟩ := Subtype.ext hw'
    rw [heq] at h1
    exact Set.disjoint_left.mp hWW (hO₀W h0) (hO₁W h1)
  · rw [hrange', hθimg, image_union, hG1₀, hG1₁, image_union,
      hgv f₀ g₀ (fun _ => rfl), hgv f₁ g₁ (fun _ => rfl)]
    ext y
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SmoothBoundaryDisksTaming.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RelativeBoundaryGluing.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
private theorem boundaryComplex_space_eq_of_isPLBall_of_subset {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsPLBall n K.space) (hL : IsPLBall n L.space)
    (hsub : (boundaryComplex n K).space ⊆ (boundaryComplex n L).space) :
    (boundaryComplex n K).space = (boundaryComplex n L).space := by
  cases n with
  | zero =>
    have hempty (A : Geometry.SimplicialComplex ℝ E) : (boundaryComplex 0 A).space = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨s, ⟨-, t, ht, -, hcard, -⟩, -⟩ := (boundaryComplex 0 A).mem_space_iff.mp hx
      have := Finset.card_pos.mpr (A.nonempty_of_mem_faces ht)
      omega
    rw [hempty K, hempty L]
  | succ n =>
    have hBK := isPLSphere_boundaryComplex_space_of_isPLBall K hK
    have hBL := isPLSphere_boundaryComplex_space_of_isPLBall L hL
    cases n with
    | zero =>
      obtain ⟨a, b, hab, hAB⟩ := isPLSphere_zero_iff.mp hBK
      obtain ⟨c, d, -, hCD⟩ := isPLSphere_zero_iff.mp hBL
      rw [hAB, hCD] at hsub ⊢
      have ha := hsub (mem_insert a {b})
      have hb := hsub (mem_insert_of_mem a (mem_singleton b))
      simp only [mem_insert_iff, mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rfl
      · exact pair_comm _ _
      · exact (hab rfl).elim
    | succ n => exact eq_of_subset_of_isPLSphere hBK hBL hsub

open Classical in
private theorem not_mem_boundaryComplex_unionComplex_of_boundary_mem_nhdsWithin {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (h : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)))
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hU : IsCombinatorialManifoldWithBoundary (n + 1) (unionComplex K L h))
    (hIK : K.space ∩ L.space ⊆ (boundaryComplex (n + 1) K).space)
    (hIL : K.space ∩ L.space ⊆ (boundaryComplex (n + 1) L).space)
    {x : E} (hxL : {x} ∈ (boundaryComplex (n + 1) L).faces)
    (hnhds : K.space ∈ 𝓝[(boundaryComplex (n + 1) L).space] x) :
    x ∉ (boundaryComplex (n + 1) (unionComplex K L h)).space := by
  classical
  let I := restrict K L.space
  let KL := SimplicialComplex.geometricLink K {x}
  let LL := SimplicialComplex.geometricLink L {x}
  let _ : Finite KL.faces :=
    (Set.toFinite K.faces |>.subset (geometricLink_faces_subset K {x})).to_subtype
  let _ : Finite LL.faces :=
    (Set.toFinite L.faces |>.subset (geometricLink_faces_subset L {x})).to_subtype
  let _ : Finite (unionComplex K L h).faces :=
    (unionComplex_faces_finite K L h (Set.toFinite K.faces) (Set.toFinite L.faces)).to_subtype
  have hIKU : K.faces ⊆ (unionComplex K L h).faces := fun _ hs => Or.inl hs
  have hILU : L.faces ⊆ (unionComplex K L h).faces := fun _ hs => Or.inr hs
  have hIspace : I.space = K.space ∩ L.space :=
    restrict_space_eq_inter_of_faces_subset (unionComplex K L h) K L hIKU hILU
  have hIfaces {s : Finset E} : s ∈ I.faces ↔ s ∈ K.faces ∧ s ∈ L.faces :=
    mem_restrict_faces_iff_of_faces_subset (unionComplex K L h) K L hIKU hILU
  have hxLb : x ∈ (boundaryComplex (n + 1) L).space :=
    (boundaryComplex (n + 1) L).subset_space hxL (Finset.mem_singleton_self x)
  have hxK : x ∈ K.space := mem_of_mem_nhdsWithin hxLb hnhds
  have hKface : {x} ∈ K.faces := by
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hxK
    have hxLface := boundaryComplex_faces_subset (n + 1) L hxL
    have hxinter := h s hs {x} hxLface ⟨hxs, by simp⟩
    have hxmem : x ∈ s := by
      by_contra hn
      have he : (s : Set E) ∩ (({x} : Finset E) : Set E) = ∅ := by simp [hn]
      rw [he, convexHull_empty] at hxinter
      exact hxinter
    exact K.down_closed hs (Finset.singleton_subset_iff.mpr hxmem) (Finset.singleton_nonempty x)
  have hIx : {x} ∈ I.faces := hIfaces.mpr
    ⟨hKface, boundaryComplex_faces_subset (n + 1) L hxL⟩
  have hface (A : Geometry.SimplicialComplex ℝ E)
      (hIA : I.faces ⊆ A.faces)
      (hi : I.space ⊆ (boundaryComplex (n + 1) A).space) :
      I.faces ⊆ (boundaryComplex (n + 1) A).faces := by
    intro s hs
    have hp := centroid_mem_openSimplex_of_mem_faces A s (hIA hs)
    exact mem_faces_of_mem_openSimplex_of_mem_space
      (boundaryComplex_faces_subset (n + 1) A) (hIA hs) hp
      (hi (I.convexHull_subset_space hs (openSimplex_subset_convexHull s hp)))
  have hIKface : I.faces ⊆ (boundaryComplex (n + 1) K).faces :=
    hface K (fun _ hs => (hIfaces.mp hs).1) (by rw [hIspace]; exact hIK)
  have hILface : I.faces ⊆ (boundaryComplex (n + 1) L).faces :=
    hface L (fun _ hs => (hIfaces.mp hs).2) (by rw [hIspace]; exact hIL)
  have hKball : IsPLBall n KL.space := by
    simpa [KL] using ((hK.mem_boundaryComplex_faces_iff K).mp (hIKface hIx)).2.2
  have hLball : IsPLBall n LL.space := by
    simpa [LL] using ((hL.mem_boundaryComplex_faces_iff L).mp hxL).2.2
  have hlinkCompat : ∀ s ∈ KL.faces, ∀ t ∈ LL.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    intro s hs t ht
    exact h s (geometricLink_faces_subset K {x} hs) t (geometricLink_faces_subset L {x} ht)
  have hinter : KL.space ∩ LL.space = (SimplicialComplex.geometricLink I {x}).space := by
    rw [geometricLink_restrict_space_of_faces_subset (unionComplex K L h) K L hIKU hILU]
    exact (restrict_space_eq_inter_of_faces_subset
      (SimplicialComplex.geometricLink (unionComplex K L h) {x}) KL LL
      (fun _ hs => ⟨hs.1, hs.2.1, Or.inl hs.2.2⟩)
      (fun _ hs => ⟨hs.1, hs.2.1, Or.inr hs.2.2⟩)).symm
  have hlinkSub (A : Geometry.SimplicialComplex ℝ E)
      (hIA : I.faces ⊆ (boundaryComplex (n + 1) A).faces) :
      (SimplicialComplex.geometricLink I {x}).space ⊆
        (boundaryComplex n (SimplicialComplex.geometricLink A {x})).space := by
    rw [← geometricLink_boundaryComplex]
    exact space_mono_of_faces_subset fun _ hs => ⟨hs.1, hs.2.1, hIA hs.2.2⟩
  have hILnhds : I.space ∈ 𝓝[(boundaryComplex (n + 1) L).space] x := by
    rw [hIspace]
    exact Filter.inter_mem hnhds
      (Filter.mem_of_superset self_mem_nhdsWithin (boundaryComplex_space_subset (n + 1) L))
  have hlinkEq := geometricLink_eq_of_space_mem_nhdsWithin hILface hILnhds
  have hmeetL : KL.space ∩ LL.space = (boundaryComplex n LL).space := by
    rw [hinter, hlinkEq, geometricLink_boundaryComplex]
  have hboundSub : (boundaryComplex n LL).space ⊆ (boundaryComplex n KL).space := by
    rw [← hmeetL, hinter]
    exact hlinkSub K hIKface
  have hmeetK : KL.space ∩ LL.space = (boundaryComplex n KL).space :=
    hmeetL.trans (boundaryComplex_space_eq_of_isPLBall_of_subset LL KL hLball hKball hboundSub)
  have hS : IsPLSphere n (SimplicialComplex.geometricLink (unionComplex K L h) {x}).space := by
    have heq : SimplicialComplex.geometricLink (unionComplex K L h) {x} =
        unionComplex KL LL hlinkCompat := by
      ext s
      simp only [mem_geometricLink_faces_iff, mem_unionComplex_faces_iff, KL, LL]
      tauto
    rw [heq, unionComplex_space]
    exact isPLSphere_union_of_isPLBall KL LL hKball hLball hmeetK hmeetL
  intro hxU
  have hball := (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision
    (unionComplex K L h) (unionComplex K L h) hU (IsSubdivision.refl _)
    (show {x} ∈ (unionComplex K L h).faces from Or.inl hKface)).mpr hxU
  exact hball.not_isPLSphere hS

open Classical in
theorem not_mem_boundaryComplex_of_boundary_mem_nhdsWithin {n : ℕ}
    (K L N : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite L.faces] [Finite N.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hN : IsCombinatorialManifoldWithBoundary (n + 1) N)
    (hNspace : N.space = K.space ∪ L.space)
    (hIK : K.space ∩ L.space ⊆ (boundaryComplex (n + 1) K).space)
    (hIL : K.space ∩ L.space ⊆ (boundaryComplex (n + 1) L).space)
    {x : E} (hxL : x ∈ (boundaryComplex (n + 1) L).space)
    (hnhds : K.space ∈ 𝓝[(boundaryComplex (n + 1) L).space] x) :
    x ∉ (boundaryComplex (n + 1) N).space := by
  classical
  have hKN : K.space ⊆ N.space := hNspace.symm ▸ subset_union_left
  have hLN : L.space ⊆ N.space := hNspace.symm ▸ subset_union_right
  have hxN := hLN (boundaryComplex_space_subset (n + 1) L hxL)
  obtain ⟨T₀, hT₀, hT₀fin, hxT₀⟩ := exists_isSubdivision_singleton_mem N hxN
  let _ : Finite T₀.faces := hT₀fin.to_subtype
  obtain ⟨T₁, hT₁, hT₁fin, hT₁K⟩ := exists_isSubdivision_restrict_isSubdivision T₀ K
    (hT₀.space_eq.symm ▸ hKN)
  let _ : Finite T₁.faces := hT₁fin.to_subtype
  obtain ⟨T₂, hT₂, hT₂fin, hT₂L⟩ := exists_isSubdivision_restrict_isSubdivision T₁ L
    ((hT₁.trans hT₀).space_eq.symm ▸ hLN)
  let _ : Finite T₂.faces := hT₂fin.to_subtype
  let A := restrict T₂ K.space
  let B := restrict T₂ L.space
  let _ : Finite A.faces := (restrict_faces_finite T₂ K.space).to_subtype
  let _ : Finite B.faces := (restrict_faces_finite T₂ L.space).to_subtype
  have hA : IsSubdivision A K := by
    have ha := (hT₂.restrict (restrict T₁ K.space) (restrict_faces_subset T₁ K.space)).trans hT₁K
    rwa [hT₁K.space_eq] at ha
  have hB : IsSubdivision B L := hT₂L
  have hAm := hK.of_isSubdivision hA
  have hBm := hL.of_isSubdivision hB
  have hcompat : ∀ s ∈ A.faces, ∀ t ∈ B.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) :=
    fun _ hs _ ht => T₂.inter_subset_convexHull hs.1 ht.1
  let U := unionComplex A B hcompat
  let _ : Finite U.faces :=
    (unionComplex_faces_finite A B hcompat (Set.toFinite A.faces) (Set.toFinite B.faces)).to_subtype
  have hUspace : U.space = N.space := by
    rw [unionComplex_space, hA.space_eq, hB.space_eq, hNspace]
  have hid : IsPLHomeomorphOn (id : E → E) N.space U.space := by
    rw [hUspace]
    exact (isPolyhedron_space N).isPLHomeomorphOn_id
  have hUm := hN.of_isPLHomeomorphOn hid
  have hUbd : (boundaryComplex (n + 1) U).space = (boundaryComplex (n + 1) N).space := by
    simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn N U hN hid
  have hAbd := boundaryComplex_space_of_isSubdivision K A hK hA
  have hBbd := boundaryComplex_space_of_isSubdivision L B hL hB
  have hxB : {x} ∈ B.faces :=
    ⟨hT₂.singleton_mem (hT₁.singleton_mem hxT₀), by
      simpa using boundaryComplex_space_subset (n + 1) L hxL⟩
  have hxBdB : {x} ∈ (boundaryComplex (n + 1) B).faces :=
    mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset (n + 1) B) hxB
      (mem_openSimplex_singleton x) (hBbd.symm ▸ hxL)
  rw [← hUbd]
  exact not_mem_boundaryComplex_unionComplex_of_boundary_mem_nhdsWithin A B hcompat hAm hBm
    hUm (by rwa [hA.space_eq, hB.space_eq, hAbd])
    (by rwa [hA.space_eq, hB.space_eq, hBbd]) hxBdB
    (by rwa [hA.space_eq, hBbd])

open Classical in
theorem boundaryComplex_space_of_relative_gluing {n : ℕ}
    (K L N : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite L.faces] [Finite N.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hN : IsCombinatorialManifoldWithBoundary (n + 1) N)
    (hNspace : N.space = K.space ∪ L.space) {B F : Set E}
    (hB : K.space ∩ L.space = B)
    (hBK : B ⊆ (boundaryComplex (n + 1) K).space)
    (hBL : (boundaryComplex (n + 1) L).space = B ∪ F)
    (hF : IsClosed F) (hFdense : F ⊆ closure (F \ B)) :
    (boundaryComplex (n + 1) N).space =
      ((boundaryComplex (n + 1) K).space \ (B \ F)) ∪ F := by
  classical
  let _ : Finite (boundaryComplex (n + 1) N).faces :=
    (boundaryComplex_faces_finite (n + 1) N).to_subtype
  have hKN : K.space ⊆ N.space := hNspace.symm ▸ subset_union_left
  have hLN : L.space ⊆ N.space := hNspace.symm ▸ subset_union_right
  have hBbdL : B ⊆ (boundaryComplex (n + 1) L).space := hBL.symm ▸ subset_union_left
  have hFbdL : F ⊆ (boundaryComplex (n + 1) L).space := hBL.symm ▸ subset_union_right
  have hFsubL := hFbdL.trans (boundaryComplex_space_subset (n + 1) L)
  have hoff (A D : Geometry.SimplicialComplex ℝ E) [Finite A.faces] [Finite D.faces]
      (hA : IsCombinatorialManifoldWithBoundary (n + 1) A)
      (hAN : A.space ⊆ N.space) (hunion : N.space = A.space ∪ D.space)
      {x : E} (hxA : x ∈ A.space) (hxD : x ∉ D.space) :
      x ∈ (boundaryComplex (n + 1) A).space ↔ x ∈ (boundaryComplex (n + 1) N).space := by
    apply mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N A hN hA hAN hxA
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isPolyhedron_space D).isClosed.isOpen_compl.mem_nhds hxD)]
      with y hyN hyD
    exact (hunion ▸ hyN).resolve_right hyD
  have hFbdN : F ⊆ (boundaryComplex (n + 1) N).space := by
    apply hFdense.trans
    apply closure_minimal
    · rintro x ⟨hxF, hxB⟩
      have hxK : x ∉ K.space := fun hx => hxB (hB ▸ ⟨hx, hFsubL hxF⟩)
      exact (hoff L K hL hLN (by rw [hNspace, union_comm]) (hFsubL hxF) hxK).mp (hFbdL hxF)
    · exact (isPolyhedron_space (boundaryComplex (n + 1) N)).isClosed
  have hcancel : Disjoint (B \ F) (boundaryComplex (n + 1) N).space := by
    rw [disjoint_left]
    rintro x ⟨hxB, hxF⟩
    apply not_mem_boundaryComplex_of_boundary_mem_nhdsWithin K L N hK hL hN hNspace
      (hB.subset.trans hBK) (hB.subset.trans hBbdL) (hBbdL hxB)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hF.isOpen_compl.mem_nhds hxF)] with y hyL hyF
    have hyB := (hBL ▸ hyL).resolve_right hyF
    exact (hB.symm ▸ hyB).1
  ext x
  constructor
  · intro hx
    have hxN := boundaryComplex_space_subset (n + 1) N hx
    by_cases hxF : x ∈ F
    · exact Or.inr hxF
    · have hxB : x ∉ B := fun h => disjoint_left.mp hcancel ⟨h, hxF⟩ hx
      have hxL : x ∉ L.space := by
        intro hxL
        have hxK : x ∉ K.space := fun hxK => hxB (hB ▸ ⟨hxK, hxL⟩)
        have hxBdL := (hoff L K hL hLN (by rw [hNspace, union_comm]) hxL hxK).mpr hx
        exact hxB ((hBL ▸ hxBdL).resolve_right hxF)
      have hxK : x ∈ K.space := (hNspace ▸ hxN).resolve_right hxL
      exact Or.inl ⟨(hoff K L hK hKN hNspace hxK hxL).mpr hx, fun h => hxB h.1⟩
  · rintro (⟨hxK, hxBF⟩ | hxF)
    · by_cases hxF : x ∈ F
      · exact hFbdN hxF
      · have hxL : x ∉ L.space := fun hxL => hxBF
          ⟨hB ▸ ⟨boundaryComplex_space_subset (n + 1) K hxK, hxL⟩, hxF⟩
        exact (hoff K L hK hKN hNspace
          (boundaryComplex_space_subset (n + 1) K hxK) hxL).mp hxK
    · exact hFbdN hxF

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsPLCellAttachmentWith.boundaryComplex_space {n : ℕ}
    {P B V : Set F} {K N : Geometry.SimplicialComplex ℝ E}
    [Finite K.faces] [Finite N.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hN : IsCombinatorialManifoldWithBoundary (n + 1) N) {C : Set E} {g : F → E}
    (hatt : IsPLCellAttachmentWith (n + 1) P B K C N.space g)
    (Q : Geometry.SimplicialComplex ℝ F) [Finite Q.faces] (hQspace : Q.space = P)
    (hQboundary : (boundaryComplex (n + 1) Q).space = B ∪ V)
    (hV : IsClosed V) (hVdense : V ⊆ closure (V \ B)) :
    (boundaryComplex (n + 1) N).space =
      ((boundaryComplex (n + 1) K).space \ g '' (B \ V)) ∪ g '' V := by
  classical
  obtain ⟨hP, hBP, hg, hgB, φ, -, hφg, hφbd, e, helow, hecell⟩ := hatt
  have hNspace : N.space = K.space ∪ C := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨q, hq⟩ := Quot.exists_rep (e.symm ⟨x, hx⟩)
      have hqe : e (Quot.mk (adjunctionRel Subtype.val φ) q) = ⟨x, hx⟩ := by
        rw [hq, e.apply_symm_apply]
      cases q with
      | inl z =>
        have heq : (e (adjunctionCell Subtype.val φ z) : E) = x := congrArg Subtype.val hqe
        exact Or.inr (heq ▸ hecell z ▸ hg.bijOn.mapsTo z.property)
      | inr z =>
        have heq : (e (adjunctionLower φ z) : E) = x := congrArg Subtype.val hqe
        exact Or.inl (heq ▸ helow z ▸ z.property)
    · rintro x (hx | hx)
      · have hxN := (e (adjunctionLower φ ⟨x, hx⟩)).property
        rwa [helow ⟨x, hx⟩] at hxN
      · obtain ⟨z, hz, rfl⟩ := hg.bijOn.surjOn hx
        have hzN := (e (adjunctionCell Subtype.val φ ⟨z, hz⟩)).property
        rwa [hecell ⟨z, hz⟩] at hzN
  have hBboundary : g '' B ⊆ (boundaryComplex (n + 1) K).space := by
    rintro x ⟨z, hz, rfl⟩
    have hh := hφbd ⟨⟨z, hBP hz⟩, hz⟩
    rwa [hφg ⟨⟨z, hBP hz⟩, hz⟩] at hh
  have hCball : IsPLBall (n + 1) C := hP.of_isPLHomeomorphOn hg
  obtain ⟨L, hLfin, hLspace⟩ := hCball.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hLball : IsPLBall (n + 1) L.space := hLspace.symm ▸ hCball
  have hQball : IsPLBall (n + 1) Q.space := hQspace.symm ▸ hP
  have hgQL : IsPLHomeomorphOn g Q.space L.space := by rwa [hQspace, hLspace]
  have hLboundary : (boundaryComplex (n + 1) L).space = g '' B ∪ g '' V := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn Q L hQball.isCombinatorialManifoldWithBoundary
      hgQL, hQboundary, image_union]
  have hVP : V ⊆ P := by
    rw [← hQspace]
    exact (hQboundary.symm ▸ subset_union_right).trans (boundaryComplex_space_subset (n + 1) Q)
  have himageDiff (X Y : Set F) (hX : X ⊆ P) (hY : Y ⊆ P) :
      g '' (X \ Y) = g '' X \ g '' Y := by
    rw [(hg.bijOn.injOn.mono hX).image_sdiff, hg.bijOn.injOn.image_inter hX hY]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hVclosed : IsClosed (g '' V) :=
    ((hP.isPolyhedron.isCompact.of_isClosed_subset hV hVP).image_of_continuousOn
      (hg.isPiecewiseAffineOn.continuousOn.mono hVP)).isClosed
  have hVimageDense : g '' V ⊆ closure (g '' V \ g '' B) := by
    rw [← himageDiff V B hVP hBP,
      ← hg.image_closure hP.isPolyhedron.isCompact (sdiff_subset.trans hVP)]
    exact image_mono hVdense
  rw [himageDiff B V hBP hVP]
  exact boundaryComplex_space_of_relative_gluing K L N hK
    hLball.isCombinatorialManifoldWithBoundary hN (by rwa [hLspace])
    (by rw [hLspace, inter_comm]; exact hgB.image_eq.symm) hBboundary
    hLboundary hVclosed hVimageDense

end General

private theorem isClosed_stdSimplexBoundary (n : ℕ) : IsClosed (stdSimplexBoundary n) := by
  have hc : IsClosed (⋃ i : Fin (n + 1), {x : Fin (n + 1) → ℝ | x i = 0}) :=
    isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  convert (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin (n + 1))).isClosed.inter hc using 1
  ext x
  simp [stdSimplexBoundary]

open Classical in
private theorem boundaryComplex_space_stdSimplex_prism
    [d : DecidableEq ((Fin 3 → ℝ) × ℝ)]
    (Q : Geometry.SimplicialComplex ℝ ((Fin 3 → ℝ) × ℝ)) [Finite Q.faces]
    (hQspace : Q.space = Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) :
    (boundaryComplex 3 Q).space =
      Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪
        stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
  classical
  let _ : DecidableEq (Fin 3 → ℝ) := Classical.decEq _
  obtain ⟨D, hDfin, hDspace⟩ := (isPLBall_stdSimplex 2).isPolyhedron.exists_simplicialComplex
  let _ : Finite D.faces := hDfin.to_subtype
  have hDball : IsPLBall 2 D.space := hDspace.symm ▸ isPLBall_stdSimplex 2
  have hid := (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  have hDbd : (boundaryComplex 2 D).space = stdSimplexBoundary 2 := by
    simpa only [image_id] using (hid.image_stdSimplexBoundary_eq_boundaryComplex D hDspace).symm
  have hQ : Q.space = D.space ×ˢ Icc (0 : ℝ) 1 := by rwa [hDspace]
  rw [boundaryComplex_space_prism D hDball (by norm_num : (0 : ℝ) < 1) Q hQ,
    hDspace, hDbd]

private theorem stdSimplex_prism_ends_sdiff_side :
    (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) \
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ ({0, 1} : Set ℝ) := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨hx, ht⟩, hn⟩
    refine ⟨⟨hx, fun hJ => hn ⟨hJ, ?_⟩⟩, ht⟩
    rcases ht with rfl | rfl <;> norm_num
  · rintro ⟨⟨hx, hn⟩, ht⟩
    exact ⟨⟨hx, ht⟩, fun h => hn h.1⟩

private theorem stdSimplex_prism_side_sdiff_ends :
    (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) \
        (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) =
      stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1 := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨hx, ht⟩, hn⟩
    have ht0 : t ≠ 0 := fun h => hn ⟨hx.1, Or.inl h⟩
    have ht1 : t ≠ 1 := fun h => hn ⟨hx.1, Or.inr h⟩
    exact ⟨hx, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  · rintro ⟨hx, ht⟩
    refine ⟨⟨hx, ht.1.le, ht.2.le⟩, ?_⟩
    rintro ⟨-, ht0 | ht1⟩
    · exact ht.1.ne ht0.symm
    · exact ht.2.ne ht1

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem boundaryComplex_space_of_isPLCellAttachmentWith_one [FiniteDimensional ℝ E]
    {L N' : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite N'.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hN' : IsCombinatorialManifoldWithBoundary 3 N') {C : Set E} {g : (Fin 3 → ℝ) × ℝ → E}
    (hatt : IsPLCellAttachmentWith 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) L C N'.space g) :
    (boundaryComplex 3 N').space =
      ((boundaryComplex 3 L).space \
          g '' ((Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ ({0, 1} : Set ℝ))) ∪
        g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  classical
  let _ : DecidableEq ((Fin 3 → ℝ) × ℝ) := Classical.decEq _
  obtain ⟨Q, hQfin, hQspace⟩ := hatt.1.isPolyhedron.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hclosed : IsClosed (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    (isClosed_stdSimplexBoundary 2).prod isClosed_Icc
  have hdense : stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 ⊆
      closure ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) \
        (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ))) := by
    rw [stdSimplex_prism_side_sdiff_ends, closure_prod_eq,
      (isClosed_stdSimplexBoundary 2).closure_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have h := hatt.boundaryComplex_space hL hN' Q hQspace
    (boundaryComplex_space_stdSimplex_prism Q hQspace) hclosed hdense
  rwa [stdSimplex_prism_ends_sdiff_side] at h

open Classical in
theorem boundaryComplex_space_of_isPLCellAttachmentWith_two [FiniteDimensional ℝ E]
    {L N' : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite N'.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hN' : IsCombinatorialManifoldWithBoundary 3 N') {C : Set E} {g : (Fin 3 → ℝ) × ℝ → E}
    (hatt : IsPLCellAttachmentWith 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) L C N'.space g) :
    (boundaryComplex 3 N').space =
      ((boundaryComplex 3 L).space \ g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) ∪
        g '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) := by
  classical
  let _ : DecidableEq ((Fin 3 → ℝ) × ℝ) := Classical.decEq _
  obtain ⟨Q, hQfin, hQspace⟩ := hatt.1.isPolyhedron.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hZclosed : IsClosed ({0, 1} : Set ℝ) :=
    (Set.Finite.insert 0 (finite_singleton 1)).isClosed
  have hclosed : IsClosed (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) :=
    (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).isClosed.prod hZclosed
  have hdense : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ⊆
      closure ((Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) \
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) := by
    have hid := (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
    have hcl : closure (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) =
        Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := by
      simpa only [image_id] using hid.closure_sdiff_image_stdSimplexBoundary
    rw [stdSimplex_prism_ends_sdiff_side, closure_prod_eq, hcl, hZclosed.closure_eq]
  have hQbd : (boundaryComplex 3 Q).space =
      stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 ∪
        Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) := by
    rw [boundaryComplex_space_stdSimplex_prism Q hQspace, union_comm]
  have h := hatt.boundaryComplex_space hL hN' Q hQspace hQbd hclosed hdense
  rwa [stdSimplex_prism_side_sdiff_ends] at h

open Classical in
theorem boundaryComplex_space_of_isPLCellAttachmentWith_three [FiniteDimensional ℝ E]
    {L N' : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite N'.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hN' : IsCombinatorialManifoldWithBoundary 3 N') {C : Set E} {g : (Fin 4 → ℝ) → E}
    (hatt : IsPLCellAttachmentWith 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) (stdSimplexBoundary 3) L C
      N'.space g) :
    (boundaryComplex 3 N').space = (boundaryComplex 3 L).space \ g '' stdSimplexBoundary 3 := by
  classical
  let _ : DecidableEq (Fin 4 → ℝ) := Classical.decEq _
  obtain ⟨Q, hQfin, hQspace⟩ := hatt.1.isPolyhedron.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hid := (isPLBall_stdSimplex 3).isPolyhedron.isPLHomeomorphOn_id
  have hQbd : (boundaryComplex 3 Q).space = stdSimplexBoundary 3 ∪ ∅ := by
    simpa only [image_id, union_empty] using
      (hid.image_stdSimplexBoundary_eq_boundaryComplex Q hQspace).symm
  have h := hatt.boundaryComplex_space hL hN' Q hQspace hQbd isClosed_empty (empty_subset _)
  simpa only [sdiff_empty, image_empty, union_empty] using h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RelativeBoundaryGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLSmoothingCompact.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.SimplicialComplex (geometricFacePrefix)

universe u

def PLSmoothingCompact (n : ℕ) : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X),
    (letI := C; HasGroupoid X (plGroupoid n)) →
    ∃ C' : ChartedSpace (EuclideanSpace ℝ (Fin n)) X,
      letI := C'
      IsManifold (𝓡 n) ∞ X

def PLSmoothingModelCompact (n : ℕ) : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X),
    (letI := C; HasGroupoid X (plGroupoid n)) →
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N),
      IsManifold (𝓡 n) ∞ N ∧ Nonempty (X ≃ₜ N)

theorem plSmoothingCompact_of_plSmoothingModelCompact {n : ℕ}
    (h : PLSmoothingModelCompact.{u} n) : PLSmoothingCompact.{u} n := by
  intro X _ _ _ _ C hC
  obtain ⟨N, _, _, hN, ⟨e⟩⟩ := h C hC
  exact ⟨DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace e,
    DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback (I := 𝓡 n) (n := ∞) e⟩

theorem exists_isManifold_of_plApproximation_of_plSmoothingCompact {n : ℕ} {X : Type u}
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (hA : PLApproximation.{u} n) (hB : PLSmoothingCompact.{u} n) :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X,
      letI := C
      IsManifold (𝓡 n) ∞ X := by
  have hsc : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (H := EuclideanSpace ℝ (Fin n)) (M := X)
  obtain ⟨C, hC⟩ := exists_chartedSpace_hasGroupoid_plGroupoid_of_plApproximation (X := X) hA
  exact hB C hC

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section SphereRecognition

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

theorem nonempty_diffeomorph_sphere_of_homeomorph_sphere
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (h : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) := by
  let _ := (inferInstance : CompactSpace S)
  exact h.nonempty_diffeomorph_sphere

theorem exists_isSmoothEmbedding_sphere_of_isClosedEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ stdSimplexBoundary 3} → M)
    (hψ : IsClosedEmbedding ψ) (hψbd : range ψ ⊆ (𝓡∂ 3).boundary M) :
    ∃ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M,
      IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ d ∧ range d = range ψ := by
  obtain ⟨W, -, hWc, hWimg, ⟨h⟩⟩ := exists_opens_boundaryManifold_homeomorph_sphere ψ hψ hψbd
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (BoundaryManifold (𝓡∂ 3) M) :=
    BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
  let _ : IsManifold (𝓡 2) ∞ (BoundaryManifold (𝓡∂ 3) M) :=
    BoundaryManifold.isManifold (I := 𝓡∂ 3)
  obtain ⟨D⟩ := nonempty_diffeomorph_sphere_of_homeomorph_sphere (S := W) h
  have _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  refine ⟨fun x => ((D x : BoundaryManifold (𝓡∂ 3) M) : M),
    isSmoothEmbedding_coe_of_diffeomorph_boundary_opens W D, ?_⟩
  rw [← hWimg]
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨D x, (D x).2, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨D.symm ⟨q, hq⟩, ?_⟩
    change (((D (D.symm ⟨q, hq⟩)) : BoundaryManifold (𝓡∂ 3) M) : M) = q
    rw [D.apply_symm_apply]

end SphereRecognition

theorem isSmoothHandleStage_of_attachment
    {P B R Fr : Set F} (hRB : R ⊆ B) (hBR : B \ R ⊆ Fr) (hFrP : Fr ⊆ P) (hBP : B ⊆ P)
    {L : Geometry.SimplicialComplex ℝ E} {C N' : Set E} {g : F → E}
    (hg : IsPLHomeomorphOn g P C) (hgB : IsPLHomeomorphOn g B (C ∩ L.space))
    {S T : Set E} (hSL : S ⊆ L.space) (hT : T = (S \ g '' R) ∪ g '' Fr)
    (φ : {z : P | z.val ∈ B} → L.space) (hφg : ∀ z, (φ z : E) = g z.val.val)
    (e : AdjunctionSpace (Subtype.val : {z : P | z.val ∈ B} → P) φ ≃ₜ N')
    (helow : ∀ x, (e (adjunctionLower φ x) : E) = x)
    (hecell : ∀ z, (e (adjunctionCell Subtype.val φ z) : E) = g z.val)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (h : L.space ≃ₜ M) (hbd : h '' (Subtype.val ⁻¹' S) = (𝓡∂ 3).boundary M)
    (θ : M ≃ₜ M) (hθ : θ '' (𝓡∂ 3).boundary M = (𝓡∂ 3).boundary M)
    (ψ : {z : P | z.val ∈ B} → M) (hψ : ∀ z, ψ z = θ (h (φ z)))
    (hstage : IsSmoothHandleStage
      (AdjunctionSpace (Subtype.val : {z : P | z.val ∈ B} → P) ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ ψ '' {z | z.val.val ∈ R}) ∪
        adjunctionCell Subtype.val ψ '' {z : P | z.val ∈ Fr})) :
    IsSmoothHandleStage N' (Subtype.val ⁻¹' T) := by
  have hgim : g '' B = C ∩ L.space := hgB.bijOn.image_eq
  have hmemB : ∀ w ∈ P, g w ∈ L.space → w ∈ B := by
    intro w hw hwL
    have hw' : g w ∈ g '' B := by
      rw [hgim]
      exact ⟨hg.bijOn.mapsTo hw, hwL⟩
    obtain ⟨b, hb, hbw⟩ := hw'
    rwa [← hg.bijOn.injOn (hBP hb) hw hbw]
  have hθmem : ∀ {x}, x ∈ (𝓡∂ 3).boundary M → θ x ∈ (𝓡∂ 3).boundary M := by
    intro x hx
    rw [← hθ]
    exact ⟨x, hx, rfl⟩
  have hθmem' : ∀ {x}, θ x ∈ (𝓡∂ 3).boundary M → x ∈ (𝓡∂ 3).boundary M := by
    intro x hx
    rw [← hθ] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rwa [← θ.injective hyx]
  have hS : ∀ x : L.space, x.val ∈ S ↔ h x ∈ (𝓡∂ 3).boundary M := by
    intro x
    rw [← hbd]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x', hx', hxx⟩
      rwa [← h.injective hxx]
  let adjH := adjunctionHomeomorph (Subtype.val : {z : P | z.val ∈ B} → P) φ
    (Subtype.val : {z : P | z.val ∈ B} → P) ψ (Equiv.refl _) (Homeomorph.refl P) (h.trans θ)
    (fun _ => rfl) (fun u => (hψ u).symm)
  let E' : N' ≃ₜ AdjunctionSpace (Subtype.val : {z : P | z.val ∈ B} → P) ψ := e.symm.trans adjH
  have hE'lower : ∀ x, E' (e (adjunctionLower φ x)) = adjunctionLower ψ (θ (h x)) := by
    intro x
    change adjH (e.symm (e (adjunctionLower φ x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hE'cell : ∀ z,
      E' (e (adjunctionCell Subtype.val φ z)) = adjunctionCell Subtype.val ψ z := by
    intro z
    change adjH (e.symm (e (adjunctionCell Subtype.val φ z))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have key : adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ ψ '' {z | z.val.val ∈ R}) ∪
      adjunctionCell Subtype.val ψ '' {z | z.val ∈ Fr} = E' '' (Subtype.val ⁻¹' T) := by
    apply Subset.antisymm
    · rintro p (⟨m, ⟨hm, hmR⟩, rfl⟩ | ⟨z, hz, rfl⟩)
      · have hθhx : θ (h (h.symm (θ.symm m))) = m := by simp
        refine ⟨e (adjunctionLower φ (h.symm (θ.symm m))), ?_, ?_⟩
        · change (e (adjunctionLower φ (h.symm (θ.symm m)))).val ∈ T
          rw [helow, hT]
          refine Or.inl ⟨?_, ?_⟩
          · exact (hS _).mpr (hθmem' (by rw [hθhx]; exact hm))
          · rintro ⟨r, hr, hrx⟩
            apply hmR
            refine ⟨⟨⟨r, hBP (hRB hr)⟩, hRB hr⟩, hr, ?_⟩
            have hφu : φ ⟨⟨r, hBP (hRB hr)⟩, hRB hr⟩ = h.symm (θ.symm m) := by
              apply Subtype.ext
              rw [hφg]
              exact hrx
            rw [hψ, hφu, hθhx]
        · rw [hE'lower, hθhx]
      · refine ⟨e (adjunctionCell Subtype.val φ z), ?_, hE'cell z⟩
        change (e (adjunctionCell Subtype.val φ z)).val ∈ T
        rw [hecell, hT]
        exact Or.inr ⟨z.val, hz, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hq : ∀ q : AdjunctionSpace (Subtype.val : {z : P | z.val ∈ B} → P) φ,
          (e q).val ∈ T →
          E' (e q) ∈ adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ ψ '' {z | z.val.val ∈ R}) ∪
            adjunctionCell Subtype.val ψ '' {z | z.val ∈ Fr} := by
        intro q hqT
        induction q using Quot.ind with
        | mk s =>
          cases s with
          | inl z =>
            change (e (adjunctionCell Subtype.val φ z)).val ∈ T at hqT
            change E' (e (adjunctionCell Subtype.val φ z)) ∈ _
            rw [hE'cell]
            rw [hecell, hT] at hqT
            refine Or.inr ⟨z, ?_, rfl⟩
            change z.val ∈ Fr
            rcases hqT with ⟨hzS, hzR⟩ | ⟨w, hw, hwz⟩
            · have hzB : z.val ∈ B := hmemB z.val z.property (hSL hzS)
              exact hBR ⟨hzB, fun hr => hzR ⟨z.val, hr, rfl⟩⟩
            · have hwz' : w = z.val := hg.bijOn.injOn (hFrP hw) z.property hwz
              rw [← hwz']
              exact hw
          | inr x =>
            change (e (adjunctionLower φ x)).val ∈ T at hqT
            change E' (e (adjunctionLower φ x)) ∈ _
            rw [hE'lower]
            rw [helow, hT] at hqT
            rcases hqT with ⟨hxS, hxR⟩ | ⟨w, hw, hwx⟩
            · refine Or.inl ⟨θ (h x), ⟨hθmem ((hS x).mp hxS), ?_⟩, rfl⟩
              rintro ⟨u, hu, hux⟩
              rw [hψ] at hux
              exact hxR ⟨u.val.val, hu,
                (hφg u).symm.trans (congrArg Subtype.val (h.injective (θ.injective hux)))⟩
            · have hwB : w ∈ B := hmemB w (hFrP hw) (by rw [hwx]; exact x.property)
              have hφu : φ ⟨⟨w, hBP hwB⟩, hwB⟩ = x := by
                apply Subtype.ext
                rw [hφg]
                exact hwx
              refine Or.inr ⟨(⟨⟨w, hBP hwB⟩, hwB⟩ : {z : P | z.val ∈ B}).val, hw, ?_⟩
              rw [adjunction_coherence, hψ, hφu]
      have hq' := hq (e.symm y) (by rw [Homeomorph.apply_symm_apply]; exact hy)
      rwa [Homeomorph.apply_symm_apply] at hq'
  have hfinal := hstage.transport E'.symm
  have hUU : E'.symm '' (E' '' (Subtype.val ⁻¹' T)) = Subtype.val ⁻¹' T :=
    E'.toEquiv.symm_image_image _
  rw [key, hUU] at hfinal
  exact hfinal

open Classical in
theorem isSmoothHandleStage_step [FiniteDimensional ℝ E]
    {L N' : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite N'.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L)
    (hN' : IsCombinatorialManifoldWithBoundary 3 N') {C : Set E} (k : Fin 4)
    (hatt : IsPLThreeHandleAttachment k L C N'.space)
    (hstage : IsSmoothHandleStage L.space (Subtype.val ⁻¹' (boundaryComplex 3 L).space)) :
    IsSmoothHandleStage N'.space (Subtype.val ⁻¹' (boundaryComplex 3 N').space) := by
  obtain ⟨M, iT, iC, hM, hT2, hc, h, hbd⟩ := hstage
  have hrefl : (Homeomorph.refl M) '' (𝓡∂ 3).boundary M = (𝓡∂ 3).boundary M := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hSL : (boundaryComplex 3 L).space ⊆ L.space := boundaryComplex_space_subset 3 L
  fin_cases k
  · change IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ∅ L C N'.space at hatt
    obtain ⟨g, hg⟩ := hatt.exists_isPLCellAttachmentWith
    have hT := boundaryComplex_space_of_isPLCellAttachmentWith_zero hL hN' hg
    obtain ⟨-, hBP, hgP, hgB, φ, -, hφg, -, e, helow, hecell⟩ := hg
    refine isSmoothHandleStage_of_attachment (R := ∅) (Fr := stdSimplexBoundary 3) Subset.rfl
      (fun _ hx => absurd hx.1 (Set.notMem_empty _)) (fun _ hx => hx.1) hBP hgP hgB hSL ?_ φ
      hφg e helow hecell h hbd (Homeomorph.refl M) hrefl (fun z => h (φ z)) (fun _ => rfl) ?_
    · rw [hT, Set.image_empty, Set.sdiff_empty]
    · have hR : (fun z => h (φ z)) '' {z | z.val.val ∈ (∅ : Set (Fin 4 → ℝ))} = ∅ := by
        ext p
        simp
      rw [hR, Set.sdiff_empty]
      exact isSmoothHandleStage_adjunction_zero _
  · change IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)) L C N'.space at hatt
    obtain ⟨g, hg⟩ := hatt.exists_isPLCellAttachmentWith
    have hT := boundaryComplex_space_of_isPLCellAttachmentWith_one hL hN' hg
    obtain ⟨-, hBP, hgP, hgB, φ, hφemb, hφg, hφbd, e, helow, hecell⟩ := hg
    have hψ₀ : IsClosedEmbedding (fun z => h (φ z)) := h.isClosedEmbedding.comp hφemb
    have hψ₀bd : range (fun z => h (φ z)) ⊆ (𝓡∂ 3).boundary M := by
      rintro _ ⟨z, rfl⟩
      rw [← hbd]
      exact ⟨φ z, hφbd z, rfl⟩
    obtain ⟨θ, hθ, f, hf, hfbd, hdisj, hrange⟩ :=
      exists_homeomorph_smooth_disks_of_isClosedEmbedding _ hψ₀ hψ₀bd
    have hψ : IsClosedEmbedding (fun z => θ (h (φ z))) := θ.isClosedEmbedding.comp hψ₀
    have hrange' : range (fun z => θ (h (φ z))) = ⋃ j, f j '' Metric.closedBall 0 1 := by
      rw [← hrange, ← Set.range_comp']
    refine isSmoothHandleStage_of_attachment
      (R := (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ ({0, 1} : Set ℝ))
      (Fr := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
      (Set.prod_mono Set.sdiff_subset Subset.rfl) ?_ (Set.prod_mono (fun _ hx => hx.1) Subset.rfl)
      hBP hgP hgB hSL hT φ hφg e helow hecell h hbd θ hθ (fun z => θ (h (φ z))) (fun _ => rfl)
      (isSmoothHandleStage_adjunction_one _ hψ f hf hfbd hdisj hrange')
    rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hnot⟩
    refine ⟨?_, ?_⟩
    · by_contra hxb
      exact hnot ⟨⟨hx, hxb⟩, ht⟩
    · rcases ht with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
  · change IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1)
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) L C N'.space at hatt
    obtain ⟨g, hg⟩ := hatt.exists_isPLCellAttachmentWith
    have hT := boundaryComplex_space_of_isPLCellAttachmentWith_two hL hN' hg
    obtain ⟨-, hBP, hgP, hgB, φ, hφemb, hφg, hφbd, e, helow, hecell⟩ := hg
    have hψ₀ : IsClosedEmbedding (fun z => h (φ z)) := h.isClosedEmbedding.comp hφemb
    have hψ₀bd : range (fun z => h (φ z)) ⊆ (𝓡∂ 3).boundary M := by
      rintro _ ⟨z, rfl⟩
      rw [← hbd]
      exact ⟨φ z, hφbd z, rfl⟩
    obtain ⟨θ, hθ, f, hf, hfbd, hrange⟩ :=
      exists_homeomorph_smooth_annulus_of_isClosedEmbedding _ hψ₀ hψ₀bd
    have hψ : IsClosedEmbedding (fun z => θ (h (φ z))) := θ.isClosedEmbedding.comp hψ₀
    have hrange' : range (fun z => θ (h (φ z))) = f '' (univ ×ˢ Icc (0 : ℝ) 1) := by
      rw [← hrange, ← Set.range_comp']
    refine isSmoothHandleStage_of_attachment
      (R := stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)
      (Fr := Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ))
      (Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self) ?_ ?_
      hBP hgP hgB hSL hT φ hφg e helow hecell h hbd θ hθ (fun z => θ (h (φ z))) (fun _ => rfl)
      (isSmoothHandleStage_adjunction_two _ hψ f hf hfbd hrange')
    · rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hnot⟩
      refine ⟨hx.1, ?_⟩
      by_contra htn
      apply hnot
      refine ⟨hx, ?_⟩
      have h0 : t ≠ 0 := fun h0 => htn (Or.inl h0)
      have h1 : t ≠ 1 := fun h1 => htn (Or.inr h1)
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
    · rintro ⟨x, t⟩ ⟨hx, ht⟩
      refine ⟨hx, ?_⟩
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
  · change IsPLCellAttachment 3 (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) (stdSimplexBoundary 3) L C N'.space
      at hatt
    obtain ⟨g, hg⟩ := hatt.exists_isPLCellAttachmentWith
    have hT := boundaryComplex_space_of_isPLCellAttachmentWith_three hL hN' hg
    obtain ⟨-, hBP, hgP, hgB, φ, hφemb, hφg, hφbd, e, helow, hecell⟩ := hg
    have hψ₀ : IsClosedEmbedding (fun z => h (φ z)) := h.isClosedEmbedding.comp hφemb
    have hψ₀bd : range (fun z => h (φ z)) ⊆ (𝓡∂ 3).boundary M := by
      rintro _ ⟨z, rfl⟩
      rw [← hbd]
      exact ⟨φ z, hφbd z, rfl⟩
    obtain ⟨d, hd, hrange⟩ := exists_isSmoothEmbedding_sphere_of_isClosedEmbedding _ hψ₀ hψ₀bd
    have hdbd : range d ⊆ (𝓡∂ 3).boundary M := by
      rw [hrange]
      exact hψ₀bd
    refine isSmoothHandleStage_of_attachment (R := stdSimplexBoundary 3) (Fr := ∅) Subset.rfl
      (fun _ hx => (hx.2 hx.1).elim) (Set.empty_subset _) hBP hgP hgB hSL ?_ φ hφg e helow
      hecell h hbd (Homeomorph.refl M) hrefl (fun z => h (φ z)) (fun _ => rfl) ?_
    · rw [hT, Set.image_empty, Set.union_empty]
    · have hR : (fun z => h (φ z)) '' {z | z.val.val ∈ stdSimplexBoundary 3} =
          range (fun z => h (φ z)) := by
        rw [← Set.image_univ]
        congr 1
        exact Set.eq_univ_of_forall fun z => z.property
      have hFr : adjunctionCell Subtype.val (fun z => h (φ z)) ''
          {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) | z.val ∈ (∅ : Set (Fin 4 → ℝ))} = ∅ := by
        ext p
        simp
      rw [hR, hFr, Set.union_empty]
      exact isSmoothHandleStage_adjunction_three _ hψ₀ d hd hdbd hrange

open Classical in
theorem exists_boundarylessManifold_of_isCombinatorialManifold_three [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M),
      IsManifold (𝓡∂ 3) ∞ M ∧ BoundarylessManifold (𝓡∂ 3) M ∧ Nonempty (K.space ≃ₜ M) := by
  obtain ⟨m, e, he, k, -, -, hzero, hlast, -, hman, hstep⟩ :=
    exists_pl_three_handle_filtration K hK
  let N : ℕ → Geometry.SimplicialComplex ℝ E :=
    fun i => derivedNeighborhood K (geometricFacePrefix K e he i)
  have hzero' : (N 0).space = ∅ := hzero
  have hlast' : (N m).space = K.space := hlast
  have hman' : ∀ i, IsCombinatorialManifoldWithBoundary 3 (N i) := hman
  have hstep' : ∀ i : Fin m, IsPLThreeHandleAttachment (k i) (N i.val)
      (derivedNeighborhoodCell K (e i).val).space (N (i.val + 1)).space := hstep
  have hfin : ∀ i, Finite (N i).faces := fun i => (derivedNeighborhood_faces_finite _ _).to_subtype
  have hind : ∀ i, i ≤ m →
      IsSmoothHandleStage (N i).space (Subtype.val ⁻¹' (boundaryComplex 3 (N i)).space) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : IsEmpty (N 0).space := ⟨fun x => Set.notMem_empty x.val (hzero' ▸ x.property)⟩
      exact isSmoothHandleStage_of_isEmpty _ _
    | succ i ih =>
      intro hi
      have := hfin i
      have := hfin (i + 1)
      exact isSmoothHandleStage_step (hman' i) (hman' (i + 1)) (k ⟨i, hi⟩) (hstep' ⟨i, hi⟩)
        (ih (Nat.le_of_succ_le hi))
  obtain ⟨M, iT, iC, hM, -, -, h, hbd⟩ := hind m le_rfl
  have := hfin m
  have hbdempty : (boundaryComplex 3 (N m)).space = ∅ := by
    have h1 : (boundaryComplex 3 (N m)).space = id '' (boundaryComplex 3 K).space :=
      boundaryComplex_space_of_isPLHomeomorphOn (n := 2) K (N m)
        hK.isCombinatorialManifoldWithBoundary (f := id)
        (by rw [hlast']; exact (isPolyhedron_space K).isPLHomeomorphOn_id)
    have h2 : (boundaryComplex 3 K).faces = ∅ := hK.boundaryComplex_faces_eq_empty K
    rw [h1, Set.image_id, Geometry.SimplicialComplex.space, h2]
    simp
  have hbdM : (𝓡∂ 3).boundary M = ∅ := by
    rw [← hbd, hbdempty, Set.preimage_empty, Set.image_empty]
  exact ⟨M, iT, iC, hM, ModelWithCorners.Boundaryless.of_boundary_eq_empty hbdM,
    ⟨(Homeomorph.setCongr hlast'.symm).trans h⟩⟩

theorem plSmoothingModelCompact_three : PLSmoothingModelCompact.{u} 3 := by
  intro X _ _ _ _ C hC
  let _ := C
  by_cases hX : Nonempty X
  · obtain ⟨T, hT⟩ := plManifoldTriangulation 3 C hC
    have : Finite T.complex.faces := T.finite_faces
    obtain ⟨M, iT, iC, hM, hbl, ⟨h⟩⟩ :=
      exists_boundarylessManifold_of_isCombinatorialManifold_three T.complex hT
    let iC' : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
      DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 3) ∞ (M := M)
    have hM' : IsManifold (𝓡 3) ∞ M :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 3) ∞ (M := M)
    refine ⟨ULift.{u} M, inferInstance,
      DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
        (Homeomorph.ulift : ULift.{u} M ≃ₜ M),
      DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback (I := 𝓡 3) (n := ∞) _,
      ⟨?_⟩⟩
    have e₀ : T.complex.space ≃ₜ X := T.toPieceIn.homeomorph.trans (Homeomorph.Set.univ X)
    exact e₀.symm.trans (h.trans Homeomorph.ulift.symm)
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨X, inferInstance, C, IsManifold.empty _, ⟨Homeomorph.refl X⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLSmoothingCompact.lean ======
