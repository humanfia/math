-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/HalfSpaceCircleOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskTraceChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/BallPairBoundaryOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/CircleOrientationParity.lean, DifferentialGeometry/Topology/PiecewiseLinear/CellPairBoundaryOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/ChartCircleOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarSubdiskOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/MarkedSphereOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/MarkedCellOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PlanarDiskOrientation
import Submission.DG.Topology.LocalDegree.BoundaryTraceOrientationAt
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskPlaneChart
import Submission.DG.Topology.PiecewiseLinear.BallUnionMeetingDisk
import Submission.DG.Topology.PiecewiseLinear.BallMarkedExtension
import Submission.DG.Topology.PiecewiseLinear.BallRegularClosed
import Submission.DG.Topology.PiecewiseLinear.CirclePositiveConjugation
import Mathlib.Data.ZMod.Basic
import Submission.DG.Topology.PiecewiseLinear.ChartImagePLCell
import Submission.DG.Topology.PiecewiseLinear.ChartTameNestedCells
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphTopology
import Submission.DG.Topology.PiecewiseLinear.MarkedSphereBoundaryExtension
import Submission.DG.Topology.PiecewiseLinear.IsPLHomeomorphIntoMonoOfIsPLCellOn

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HalfSpaceCircleOrientation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPLCirclePositive_iff_halfspace_orientationParity_eq_zero_at
    {P : Set Plane} (hP : IsPLBall 2 P) {f : Plane → Plane}
    (hf : ContinuousOn f P) (hfi : InjOn f P)
    (hB : MapsTo f (interior P) (interior P)) (hS : BijOn f (frontier P) (frontier P))
    {x : Plane} (hx : x ∈ interior P)
    {F : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hF : ContinuousOn F U) (hFi : InjOn F U) (hUx : euclideanProductPoint 1 x 0 ∈ U)
    (htrace : ∀ y ∈ U, (euclideanProductChart 1 y).2 = 0 →
      F y = euclideanProductPoint 1 (f (euclideanProductChart 1 y).1) 0)
    (hpos : ∀ y ∈ U, 0 < (euclideanProductChart 1 y).2 →
      0 < (euclideanProductChart 1 (F y)).2)
    (hneg : ∀ y ∈ U, (euclideanProductChart 1 y).2 < 0 →
      (euclideanProductChart 1 (F y)).2 < 0) :
    IsPLCirclePositive (frontier P) f ↔
      embeddingOrientationParity hU hF hFi ⟨euclideanProductPoint 1 x 0, hUx⟩ = 0 := by
  have hsign := embeddingOrientationParity_eq_of_boundary_trace_at isOpen_interior hU
    (hf.mono interior_subset) (hfi.mono interior_subset) hF hFi hx hUx htrace hpos hneg
  exact (isPLCirclePositive_frontier_iff_orientationParity_eq_zero hP hf hfi hB hS hx).trans
    (by rw [hsign])

theorem isPLCirclePositive_iff_halfspace_orientationParity_eq_zero
    {P : Set Plane} (hP : IsPLBall 2 P) {f : Plane → Plane}
    (hf : ContinuousOn f P) (hfi : InjOn f P)
    (hB : MapsTo f (interior P) (interior P)) (hS : BijOn f (frontier P) (frontier P))
    (hP0 : (0 : Plane) ∈ interior P)
    {F : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hF : ContinuousOn F U) (hFi : InjOn F U) (hU0 : (0 : E3) ∈ U)
    (htrace : ∀ y ∈ U, (euclideanProductChart 1 y).2 = 0 →
      F y = euclideanProductPoint 1 (f (euclideanProductChart 1 y).1) 0)
    (hpos : ∀ y ∈ U, 0 < (euclideanProductChart 1 y).2 →
      0 < (euclideanProductChart 1 (F y)).2)
    (hneg : ∀ y ∈ U, (euclideanProductChart 1 y).2 < 0 →
      (euclideanProductChart 1 (F y)).2 < 0) :
    IsPLCirclePositive (frontier P) f ↔
      embeddingOrientationParity hU hF hFi ⟨0, hU0⟩ = 0 := by
  have hzero : euclideanProductPoint 1 (0 : Plane) 0 = 0 := by simp [euclideanProductPoint]
  have hpoint : euclideanProductPoint 1 (0 : Plane) 0 ∈ U := hzero.symm ▸ hU0
  simpa only [hzero] using isPLCirclePositive_iff_halfspace_orientationParity_eq_zero_at
    hP hf hfi hB hS hP0 hU hF hFi hpoint htrace hpos hneg

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HalfSpaceCircleOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskTraceChart.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem IsPLBall.exists_boundary_disk_trace_chart
    {Y D : Set E3} (hY : IsPLBall 3 Y) (hD : IsPLBall 2 D) (hDY : D ⊆ frontier Y) :
    ∃ (A : Set Plane) (p : E3 → Plane) (c : OpenPartialHomeomorph E3 (Plane × ℝ)),
      IsPLBall 2 A ∧ IsPLHomeomorphOn p D A ∧ D ⊆ c.source ∧
      (∀ x, p x = (c x).1) ∧
      (∀ x ∈ c.source, x ∈ frontier Y ↔ (c x).2 = 0) ∧
      ∀ x ∈ c.source, x ∈ Y ↔ 0 ≤ (c x).2 := by
  obtain ⟨c, hDc, -, hc, -, hcfr, hcY⟩ :=
    hY.exists_openPartialHomeomorph_boundary_disk_plane hD hDY isOpen_univ (subset_univ D)
  let p : E3 → Plane := fun x => (c x).1
  have hcp : IsPiecewiseAffineOn c D := hc.mono_of_isPolyhedron hD.isPolyhedron hDc
  have hp : IsPiecewiseAffineOn p D := by
    have h := (isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ Plane ℝ).toAffineMap
      isOpen_univ).comp hcp
    rw [preimage_univ, inter_univ] at h
    exact h.congr fun _ _ => rfl
  have hpi : InjOn p D := by
    intro x hx y hy hxy
    apply c.injOn (hDc hx) (hDc hy)
    exact Prod.ext hxy (((hcfr x (hDc hx)).mp (hDY hx)).trans
      ((hcfr y (hDc hy)).mp (hDY hy)).symm)
  have hpl : IsPLHomeomorphOn p D (p '' D) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hD.isPolyhedron hp hpi.bijOn_image
  exact ⟨p '' D, p, c, hD.of_isPLHomeomorphOn hpl, hpl, hDc, fun _ => rfl, hcfr, hcY⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskTraceChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BallPairBoundaryOrientation.lean ======
section


open Set Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem isPLCirclePositive_iff_orientationParity_eq_zero_of_ball_pair
    {P Q D : Set E3} (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q)
    {r : (Fin 3 → ℝ) → E3} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : P ∩ Q = D) (hDP : D ⊆ frontier P) (hDQ : D ⊆ frontier Q)
    {K : E3 → E3} (hK : IsPLHomeomorphOn K (P ∪ Q) (P ∪ Q))
    (hKP : K '' P = P) (hKQ : K '' Q = Q) {z : E3} (hz : z ∈ interior (P ∪ Q)) :
    IsPLCirclePositive (r '' stdSimplexBoundary 2) K ↔
      embeddingOrientationParity isOpen_interior
        (hK.isPiecewiseAffineOn.continuousOn.mono interior_subset)
        (hK.bijOn.injOn.mono interior_subset) ⟨z, hz⟩ = 0 := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hDU : D ⊆ P ∪ Q := fun _ hx => Or.inl (hP.isPolyhedron.isClosed.frontier_subset (hDP hx))
  have hKD : K '' D = D := by
    rw [← hmeet, hK.bijOn.injOn.image_inter subset_union_left subset_union_right, hKP, hKQ]
  have hKdisk : IsPLHomeomorphOn K D D := by
    have h := hK.restrict hD.isPolyhedron hDU
    rwa [hKD] at h
  have hKball : IsPLHomeomorphOn K P P := by
    have h := hK.restrict hP.isPolyhedron subset_union_left
    rwa [hKP] at h
  have hKfr : K '' frontier P = frontier P :=
    hKball.image_frontier rfl hP.isPolyhedron.isClosed hP.isPolyhedron.isClosed
  let J := r '' stdSimplexBoundary 2
  have hJD : J ⊆ D := image_subset_iff.mpr fun _ hx => hr.bijOn.mapsTo hx.1
  have hKJ : K '' J = J := by
    simpa only [J, image_comp] using (hr.trans hKdisk).image_stdSimplexBoundary_congr hr
  have hKo : K '' (D \ J) = D \ J := by
    rw [hKdisk.bijOn.injOn.image_sdiff_subset hJD, hKD, hKJ]
  have hKmem {T : Set E3} (hTU : T ⊆ P ∪ Q) (hKT : K '' T = T)
      {x : E3} (hx : x ∈ P ∪ Q) : K x ∈ T ↔ x ∈ T := by
    constructor
    · intro h
      obtain ⟨y, hy, he⟩ := hKT.symm ▸ h
      exact hK.bijOn.injOn (hTU hy) hx he ▸ hy
    · intro h
      exact hKT ▸ mem_image_of_mem K h
  have hBo : IsPLBall 3 (P ∪ Q) := isPLBall_union_of_inter_isPLBall_two hP hQ
    (hmeet.symm ▸ hD) (hmeet.symm ▸ hDP) (hmeet.symm ▸ hDQ)
  have hDo : D \ J ⊆ interior (P ∪ Q) :=
    sdiff_subset_interior_union_of_inter_eq hP hQ hr hmeet hDP hDQ
  have hDc := hr.isConnected_sdiff_image_stdSimplexBoundary
  obtain ⟨y, hy⟩ := hDc.nonempty
  have hyO := hDo hy
  have hKy : K y ∈ D \ J := hKo ▸ mem_image_of_mem K hy
  obtain ⟨A, p, c, hA, hp, hDcsource, hpc, hcfr, hcP⟩ :=
    hP.exists_boundary_disk_trace_chart hD hDP
  let C : OpenPartialHomeomorph E3 E3 :=
    c ≫ₕ (euclideanProductChart 1).symm.toContinuousLinearEquiv.toHomeomorph.toOpenPartialHomeomorph
  have hcoord (x : E3) : euclideanProductChart 1 (C x) = c x :=
    (euclideanProductChart 1).apply_symm_apply (c x)
  have hDC : D ⊆ C.source := fun _ hx => ⟨hDcsource hx, mem_univ _⟩
  have hCval {x : E3} (hx : x ∈ D) : C x = euclideanProductPoint 1 (p x) 0 := by
    apply (euclideanProductChart 1).injective
    change euclideanProductChart 1 (C x) =
      euclideanProductChart 1 ((euclideanProductChart 1).symm (p x, 0))
    rw [hcoord, (euclideanProductChart 1).apply_symm_apply]
    exact Prod.ext (hpc x).symm ((hcfr x (hDcsource hx)).mp (hDP hx))
  have hpJ : p '' J = frontier A := by
    simpa only [J, image_comp] using (hr.trans hp).image_stdSimplexBoundary
  have hpo : p '' (D \ J) = interior A := by
    rw [hp.bijOn.injOn.image_sdiff_subset hJD, hp.image_eq, hpJ, self_sdiff_frontier]
  let f := p ∘ K ∘ Function.invFunOn p D
  have hf : IsPLHomeomorphOn f A A := (hp.symm.trans hKdisk).trans hp
  have hfB : MapsTo f (interior A) (interior A) :=
    fun _ hx => (hf.image_interior rfl) ▸ mem_image_of_mem f hx
  have hffr : f '' frontier A = frontier A :=
    hf.image_frontier rfl hA.isPolyhedron.isClosed hA.isPolyhedron.isClosed
  have hfS : BijOn f (frontier A) (frontier A) :=
    ⟨fun _ hx => hffr ▸ mem_image_of_mem f hx,
      hf.bijOn.injOn.mono hA.isPolyhedron.isClosed.frontier_subset, hffr.ge⟩
  obtain ⟨H, hHs, -, hH⟩ := exists_openPartialHomeomorph_of_continuousOn_injOn
    (E := E3) isOpen_interior (hK.isPiecewiseAffineOn.continuousOn.mono interior_subset)
      (hK.bijOn.injOn.mono interior_subset)
  let F := C.symm ≫ₕ (H ≫ₕ C)
  have hCy : C y ∈ F.source := by
    refine ⟨C.map_source (hDC hy.1), ?_⟩
    change C.symm (C y) ∈ (H ≫ₕ C).source
    rw [C.left_inv (hDC hy.1)]
    exact ⟨by change y ∈ H.source; rw [hHs]; exact hyO,
      by change H y ∈ C.source; rw [hH]; exact hDC hKy.1⟩
  have hpoint : euclideanProductPoint 1 (p y) 0 ∈ F.source := hCval hy.1 ▸ hCy
  have hnormal (v : E3) (hv : v ∈ F.source) :
      (0 ≤ (euclideanProductChart 1 (F v)).2 ↔ 0 ≤ (euclideanProductChart 1 v).2) ∧
      ((euclideanProductChart 1 (F v)).2 = 0 ↔ (euclideanProductChart 1 v).2 = 0) := by
    let x := C.symm v
    have hxc : x ∈ c.source := (C.map_target hv.1).1
    have hKxc : K x ∈ c.source := by
      have h : H x ∈ c.source := hv.2.2.1
      rwa [hH] at h
    have hxU : x ∈ P ∪ Q := interior_subset (hHs ▸ hv.2.1)
    have hin : euclideanProductChart 1 v = c x := by rw [← C.right_inv hv.1, hcoord]
    have hout : euclideanProductChart 1 (F v) = c (K x) := by
      change euclideanProductChart 1 (C (H x)) = _
      rw [hcoord, hH]
    rw [hin, hout, ← hcP _ hKxc, ← hcP _ hxc, ← hcfr _ hKxc, ← hcfr _ hxc]
    exact ⟨hKmem subset_union_left hKP hxU,
      hKmem (hP.isPolyhedron.isClosed.frontier_subset.trans subset_union_left) hKfr hxU⟩
  have htrace : ∀ v ∈ F.source, (euclideanProductChart 1 v).2 = 0 →
      F v = euclideanProductPoint 1 (f (euclideanProductChart 1 v).1) 0 := by
    intro v hv hv0
    let x := C.symm v
    have hxc : x ∈ c.source := (C.map_target hv.1).1
    have hxO : x ∈ interior (P ∪ Q) := hHs ▸ hv.2.1
    have hin : euclideanProductChart 1 v = c x := by rw [← C.right_inv hv.1, hcoord]
    have hxfr : x ∈ frontier P := (hcfr x hxc).mpr (by rwa [← hin])
    have hxQ : x ∈ Q := by
      by_contra hxQ
      apply hxfr.2
      refine interior_maximal (t := interior (P ∪ Q) ∩ Qᶜ) (fun t ht => ?_)
        (isOpen_interior.inter hQ.isPolyhedron.isClosed.isOpen_compl) ⟨hxO, hxQ⟩
      exact (interior_subset ht.1).resolve_right ht.2
    have hxD : x ∈ D := hmeet ▸ ⟨hP.isPolyhedron.isClosed.frontier_subset hxfr, hxQ⟩
    have hKxD : K x ∈ D := hKD ▸ mem_image_of_mem K hxD
    have hpx : (euclideanProductChart 1 v).1 = p x := by rw [hin, hpc]
    change C (H x) = _
    rw [hH, hCval hKxD, hpx]
    congr 1
    change p (K x) = p (K (Function.invFunOn p D (p x)))
    rw [hp.bijOn.invOn_invFunOn.1 hxD]
  have hpos : ∀ v ∈ F.source, 0 < (euclideanProductChart 1 v).2 →
      0 < (euclideanProductChart 1 (F v)).2 := by
    intro v hv hvpos
    have hn := (hnormal v hv).1.mpr (le_of_lt hvpos)
    have hne : (euclideanProductChart 1 (F v)).2 ≠ 0 :=
      fun he => (ne_of_gt hvpos) ((hnormal v hv).2.mp he)
    exact lt_of_le_of_ne hn hne.symm
  have hneg : ∀ v ∈ F.source, (euclideanProductChart 1 v).2 < 0 →
      (euclideanProductChart 1 (F v)).2 < 0 := by
    intro v hv hvneg
    exact lt_of_not_ge fun he => (not_le_of_gt hvneg) ((hnormal v hv).1.mp he)
  have hlocal := isPLCirclePositive_iff_halfspace_orientationParity_eq_zero_at hA
    hf.isPiecewiseAffineOn.continuousOn hf.bijOn.injOn hfB hfS
    (hpo ▸ mem_image_of_mem p hy) F.open_source F.continuousOn F.injOn hpoint htrace hpos hneg
  have hcircle : IsPLCirclePositive (frontier A) f ↔ IsPLCirclePositive J K := by
    rw [← hpJ]
    exact hp.isPLCirclePositive_conj_iff hJD (fun _ hx => hKJ ▸ mem_image_of_mem K hx)
  let a := OpenPartialHomeomorph.refl E3
  have hyH : y ∈ H.source := hHs ▸ hyO
  have hHy : H y ∈ D \ J := by rwa [hH]
  have hrel := chartOrientationParity_relative_eq_of_isPreconnected H a C hDc.isPreconnected
    (fun _ _ => mem_univ _) (fun _ hx => hDC hx.1) y hyH hy hHy
  have hleft : chartOrientationParity a (H ≫ₕ a) y (mem_univ _) ⟨hyH, mem_univ _⟩ =
      embeddingOrientationParity isOpen_interior
        (hK.isPiecewiseAffineOn.continuousOn.mono interior_subset)
        (hK.bijOn.injOn.mono interior_subset) ⟨y, hyO⟩ := by
    unfold chartOrientationParity
    exact embeddingOrientationParity_congr _ _ _ _ _ _ _ _ (Filter.Eventually.of_forall hH)
  have hright : chartOrientationParity C (H ≫ₕ C) y (hDC hy.1)
      ⟨hyH, by change H y ∈ C.source; rw [hH]; exact hDC hKy.1⟩ =
      embeddingOrientationParity F.open_source F.continuousOn F.injOn
        ⟨euclideanProductPoint 1 (p y) 0, hpoint⟩ := by
    unfold chartOrientationParity
    congr 1
    exact Subtype.ext (hCval hy.1)
  have hsame := embeddingOrientationParity_eq_of_isPreconnected isOpen_interior
    (hK.isPiecewiseAffineOn.continuousOn.mono interior_subset)
    (hK.bijOn.injOn.mono interior_subset)
    (hBo.isConnected_interior_of_finrank (by simp)).isPreconnected (Subset.refl _) hyO hz
  rw [hleft, hright] at hrel
  exact hcircle.symm.trans (hlocal.trans (by rw [← hrel, hsame]))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BallPairBoundaryOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CircleOrientationParity.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def circleOrientationParity (S : Set E) (u : E → E) : ZMod 2 := by
  classical
  exact if IsPLCirclePositive S u then 0 else 1

theorem circleOrientationParity_eq_zero_iff {S : Set E} {u : E → E} :
    circleOrientationParity S u = 0 ↔ IsPLCirclePositive S u := by
  classical
  simp [circleOrientationParity]

theorem circleOrientationParity_eq_of_positive_iff {S : Set E} {u : E → E} {a : ZMod 2}
    (h : IsPLCirclePositive S u ↔ a = 0) : circleOrientationParity S u = a := by
  classical
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 from by decide) a with ha | ha
  · simp [circleOrientationParity, h, ha]
  · simp [circleOrientationParity, h, ha]

theorem circleOrientationParity_congr {S : Set E} {u v : E → E} (h : EqOn u v S) :
    circleOrientationParity S u = circleOrientationParity S v := by
  classical
  have he : IsPLCirclePositive S u ↔ IsPLCirclePositive S v :=
    ⟨fun hu => hu.of_eqOn h.symm, fun hv => hv.of_eqOn h⟩
  simp only [circleOrientationParity, he]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem circleOrientationParity_id {S : Set E} (hS : IsPLSphere 1 S) :
    circleOrientationParity S id = 0 := circleOrientationParity_eq_zero_iff.mpr
      (isPLCirclePositive_id hS)

theorem circleOrientationParity_comp {S : Set E} (hS : IsPLSphere 1 S)
    {u v : E → E} (hu : IsPLHomeomorphOn u S S) (hv : IsPLHomeomorphOn v S S) :
    circleOrientationParity S (u ∘ v) =
      circleOrientationParity S u + circleOrientationParity S v := by
  classical
  obtain ⟨g, hgc, hgb⟩ := exists_loopCircle_param_of_isPLSphere_one hS
  let τu := circleSphereHomeomorph hgc hgb hu.isPiecewiseAffineOn.continuousOn hu.bijOn
  let τv := circleSphereHomeomorph hgc hgb hv.isPiecewiseAffineOn.continuousOn hv.bijOn
  have huv := hv.trans hu
  let τuv := circleSphereHomeomorph hgc hgb huv.isPiecewiseAffineOn.continuousOn huv.bijOn
  have heq : τuv.toHomotopyEquiv.toFun =
      τu.toHomotopyEquiv.toFun.comp τv.toHomotopyEquiv.toFun := by
    apply ContinuousMap.ext
    intro θ
    change planarCircleParam (circleConj g (u ∘ v) (planarCircleParam.symm θ)) =
      planarCircleParam (circleConj g u (planarCircleParam.symm
        (planarCircleParam (circleConj g v (planarCircleParam.symm θ)))))
    rw [planarCircleParam.symm_apply_apply, circleConj_comp hgb hv.bijOn.mapsTo]
  have hdeg := congrArg DifferentialGeometry.LocalDegree.euclideanSphereDegree heq
  rw [DifferentialGeometry.LocalDegree.euclideanSphereDegree_comp] at hdeg
  have hpu := isPLCirclePositive_iff_euclideanSphereDegree_eq_one hgc hgb
    hu.isPiecewiseAffineOn.continuousOn hu.bijOn
  have hpv := isPLCirclePositive_iff_euclideanSphereDegree_eq_one hgc hgb
    hv.isPiecewiseAffineOn.continuousOn hv.bijOn
  have hpuv := isPLCirclePositive_iff_euclideanSphereDegree_eq_one hgc hgb
    huv.isPiecewiseAffineOn.continuousOn huv.bijOn
  have huu := Int.isUnit_iff.mp
    (DifferentialGeometry.LocalDegree.euclideanSphereDegree_isUnit τu.toHomotopyEquiv)
  have hvv := Int.isUnit_iff.mp
    (DifferentialGeometry.LocalDegree.euclideanSphereDegree_isUnit τv.toHomotopyEquiv)
  dsimp only [τu] at huu
  dsimp only [τv] at hvv
  unfold circleOrientationParity
  rw [hpu, hpv, hpuv, hdeg]
  dsimp only [τu, τv]
  rcases huu with hu | hu
  · rcases hvv with hv | hv
    · simp [hu, hv]
    · simp [hu, hv]
  · rcases hvv with hv | hv
    · simp [hu, hv]
    · simp [hu, hv, show (1 : ZMod 2) + 1 = 0 from by decide]

theorem circleOrientationParity_invFunOn {S : Set E} (hS : IsPLSphere 1 S)
    {u : E → E} (hu : IsPLHomeomorphOn u S S) :
    circleOrientationParity S (Function.invFunOn u S) = circleOrientationParity S u := by
  have heq : EqOn (u ∘ Function.invFunOn u S) id S := hu.bijOn.invOn_invFunOn.2
  have hc := circleOrientationParity_comp hS hu hu.symm
  rw [circleOrientationParity_congr heq, circleOrientationParity_id hS] at hc
  have hz : ∀ a : ZMod 2, a + a = 0 := by decide
  exact add_left_cancel (hc.symm.trans (hz (circleOrientationParity S u)).symm)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CircleOrientationParity.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CellPairBoundaryOrientation.lean ======
section


open Set Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

theorem IsPLHomeomorphInto.isPLHomeomorphOn_chart_conjugate
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {S : Set M} {K : M → M} (hK : IsPLHomeomorphInto n K S) (hKim : K '' S = S)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ (plGroupoid n).maximalAtlas M) (hSc : S ⊆ c.source)
    (hB : IsPolyhedron (c '' S)) :
    IsPLHomeomorphOn (c ∘ K ∘ c.symm) (c '' S) (c '' S) := by
  have hBt : c '' S ⊆ c.target := image_subset_iff.mpr fun _ hx => c.map_source (hSc hx)
  have hback := c.symm_image_image_of_subset_source hSc
  have hi := isPLHomeomorphInto_symm_of_mem_maximalAtlas hc hB hBt
  have him : MapsTo c.symm (c '' S) S := fun _ hx => hback ▸ mem_image_of_mem c.symm hx
  have hKm : MapsTo K S S := fun _ hx => hKim ▸ mem_image_of_mem K hx
  have hci : IsPLOn n n c S := by
    rw [← hback]
    exact hi.isPLOn_inverse fun _ hx => c.right_inv (hBt hx)
  have hpl : IsPiecewiseAffineOn (c ∘ K ∘ c.symm) (c '' S) :=
    isPLOn_iff_isPiecewiseAffineOn.mp
      (hci.comp_of_mapsTo (hK.isPLOn.comp_of_mapsTo hi.isPLOn him) (hKm.comp him))
  have hbi : BijOn c.symm (c '' S) S := ⟨him, c.symm.injOn.mono hBt, hback.ge⟩
  have hbK : BijOn K S S := ⟨hKm, hK.injOn, hKim.ge⟩
  have hbc : BijOn c S (c '' S) := (c.injOn.mono hSc).bijOn_image
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hB hpl (hbc.comp (hbK.comp hbi))

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

theorem isPLCirclePositive_chart_iff_chartOrientationParity_eq_zero_of_cell_pair
    {P PB Q QB D J : Set M} (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    (hD : IsPLCellOn 2 D J) (hmeet : P ∩ Q = D) (hDP : D ⊆ PB) (hDQ : D ⊆ QB)
    {K : M → M} (hK : IsPLHomeomorphInto 3 K (P ∪ Q)) (hKim : K '' (P ∪ Q) = P ∪ Q)
    (hKP : K '' P = P) (hKQ : K '' Q = Q)
    {c : OpenPartialHomeomorph M E3} (hc : c ∈ (plGroupoid 3).maximalAtlas M)
    (hPc : P ⊆ c.source) (hQc : Q ⊆ c.source)
    (L : OpenPartialHomeomorph M M) (hLs : L.source = interior (P ∪ Q))
    (hL : ∀ x, L x = K x) {y : M} (hy : y ∈ L.source)
    (hyc : y ∈ c.source) (hLyc : L y ∈ c.source) :
    IsPLCirclePositive (c '' J) (c ∘ K ∘ c.symm) ↔
      chartOrientationParity c (L ≫ₕ c) y hyc ⟨hy, hLyc⟩ = 0 := by
  have hSc := union_subset hPc hQc
  have hDc : D ⊆ c.source := (hDP.trans hP.boundary_subset).trans hPc
  obtain ⟨hP₀, hPB₀⟩ := hP.isPLBall_image_chart hc hPc
  obtain ⟨hQ₀, hQB₀⟩ := hQ.isPLBall_image_chart hc hQc
  obtain ⟨r, hr, hJ₀⟩ := hD.exists_isPLHomeomorphOn_image_chart hc hDc
  have hmeet₀ : c '' P ∩ c '' Q = c '' D := by
    rw [← c.injOn.image_inter hPc hQc, hmeet]
  have hDP₀ : c '' D ⊆ frontier (c '' P) := by rw [← hPB₀]; exact image_mono hDP
  have hDQ₀ : c '' D ⊆ frontier (c '' Q) := by rw [← hQB₀]; exact image_mono hDQ
  have hpoly : IsPolyhedron (c '' (P ∪ Q)) := by
    rw [image_union]
    exact hP₀.isPolyhedron.union hQ₀.isPolyhedron
  let k := c ∘ K ∘ c.symm
  have hk := hK.isPLHomeomorphOn_chart_conjugate hKim hc hSc hpoly
  rw [image_union] at hk
  have hkeq : EqOn (k ∘ c) (c ∘ K) (P ∪ Q) := by
    intro x hx
    change c (K (c.symm (c x))) = c (K x)
    rw [c.left_inv (hSc hx)]
  have hkP : k '' (c '' P) = c '' P := by
    rw [← image_comp, (hkeq.mono subset_union_left).image_eq, image_comp, hKP]
  have hkQ : k '' (c '' Q) = c '' Q := by
    rw [← image_comp, (hkeq.mono subset_union_right).image_eq, image_comp, hKQ]
  have hyO : y ∈ interior (P ∪ Q) := hLs ▸ hy
  have himage : c '' interior (P ∪ Q) ⊆ interior (c '' (P ∪ Q)) :=
    interior_maximal (image_mono interior_subset)
      (c.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hSc))
  have hcyO : c y ∈ interior (c '' P ∪ c '' Q) := by
    rw [← image_union]
    exact himage ⟨y, hyO, rfl⟩
  have hlocal := isPLCirclePositive_iff_orientationParity_eq_zero_of_ball_pair
    hP₀ hQ₀ hr hmeet₀ hDP₀ hDQ₀ hk hkP hkQ hcyO
  have hpar : chartOrientationParity c (L ≫ₕ c) y hyc ⟨hy, hLyc⟩ =
      embeddingOrientationParity isOpen_interior
        (hk.isPiecewiseAffineOn.continuousOn.mono interior_subset)
        (hk.bijOn.injOn.mono interior_subset) ⟨c y, hcyO⟩ := by
    unfold chartOrientationParity
    apply embeddingOrientationParity_congr
    exact Filter.Eventually.of_forall fun x => congrArg c (hL (c.symm x))
  rw [hJ₀]
  exact hlocal.trans (by rw [hpar])

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CellPairBoundaryOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ChartCircleOrientation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M E F : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem circleOrientationParity_chart_eq
    (b : OpenPartialHomeomorph M E) (c : OpenPartialHomeomorph M F)
    {J : Set M} (hJb : J ⊆ b.source) (hJc : J ⊆ c.source)
    {N : M → M} (hNJ : MapsTo N J J) :
    circleOrientationParity (b '' J) (b ∘ N ∘ b.symm) =
      circleOrientationParity (c '' J) (c ∘ N ∘ c.symm) := by
  classical
  let u := b ∘ N ∘ b.symm
  let h := c ∘ b.symm
  let i := b ∘ c.symm
  have hBt : b '' J ⊆ b.target := image_subset_iff.mpr fun _ hx => b.map_source (hJb hx)
  have hCt : c '' J ⊆ c.target := image_subset_iff.mpr fun _ hx => c.map_source (hJc hx)
  have hbback := b.symm_image_image_of_subset_source hJb
  have hcback := c.symm_image_image_of_subset_source hJc
  have hbm : MapsTo b.symm (b '' J) J :=
    fun _ hx => hbback ▸ mem_image_of_mem b.symm hx
  have hcm : MapsTo c.symm (c '' J) J :=
    fun _ hx => hcback ▸ mem_image_of_mem c.symm hx
  have hub : MapsTo u (b '' J) (b '' J) :=
    fun x hx => ⟨N (b.symm x), hNJ (hbm hx), rfl⟩
  have hbc : ContinuousOn h (b '' J) :=
    c.continuousOn.comp (b.continuousOn_symm.mono hBt) (fun _ hx => hJc (hbm hx))
  have hic : ContinuousOn i (c '' J) :=
    b.continuousOn.comp (c.continuousOn_symm.mono hCt) (fun _ hx => hJb (hcm hx))
  have hbbi : BijOn b.symm (b '' J) J := ⟨hbm, b.symm.injOn.mono hBt, hbback.ge⟩
  have hbij : BijOn h (b '' J) (c '' J) :=
    (c.injOn.mono hJc).bijOn_image.comp hbbi
  have hleft : LeftInvOn i h (b '' J) := by
    rintro _ ⟨x, hx, rfl⟩
    change b (c.symm (c (b.symm (b x)))) = b x
    rw [b.left_inv (hJb hx), c.left_inv (hJc hx)]
  have hpos := isPLCirclePositive_conj_iff_of_leftInvOn hub hbc hic hbij hleft
  have hpar : circleOrientationParity (c '' J) (h ∘ u ∘ i) =
      circleOrientationParity (b '' J) u := by
    unfold circleOrientationParity
    rw [hpos]
  have heq : EqOn (c ∘ N ∘ c.symm) (h ∘ u ∘ i) (c '' J) := by
    rintro _ ⟨x, hx, rfl⟩
    change c (N (c.symm (c x))) =
      c (b.symm (b (N (b.symm (b (c.symm (c x)))))))
    rw [c.left_inv (hJc hx), b.left_inv (hJb hx), b.left_inv (hJb (hNJ hx))]
  exact ((circleOrientationParity_congr heq).trans hpar).symm

omit [TopologicalSpace M] in
theorem IsPLHomeomorphOn.circleOrientationParity_conj
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {C S : Set E} {D : Set F} {h : E → F} (hh : IsPLHomeomorphOn h C D)
    (hSC : S ⊆ C) {u : E → E} (hmu : MapsTo u S S) :
    circleOrientationParity (h '' S) (h ∘ u ∘ Function.invFunOn h C) =
      circleOrientationParity S u := by
  classical
  unfold circleOrientationParity
  rw [hh.isPLCirclePositive_conj_iff hSC hmu]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ChartCircleOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarSubdiskOrientation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem isPLCirclePositive_frontier_iff_of_subdisk
    {P D : Set Plane} (hP : IsPLBall 2 P) (hD : IsPLBall 2 D) (hDP : D ⊆ P)
    {f : Plane → Plane} (hf : IsPLHomeomorphOn f P P) (hfD : f '' D = D) :
    IsPLCirclePositive (frontier D) f ↔ IsPLCirclePositive (frontier P) f := by
  have hg : IsPLHomeomorphOn f D D := by
    have h := hf.restrict hD.isPolyhedron hDP
    rwa [hfD] at h
  have hPf : f '' frontier P = frontier P :=
    hf.image_frontier rfl hP.isPolyhedron.isClosed hP.isPolyhedron.isClosed
  have hDf : f '' frontier D = frontier D :=
    hg.image_frontier rfl hD.isPolyhedron.isClosed hD.isPolyhedron.isClosed
  have hPs : BijOn f (frontier P) (frontier P) :=
    ⟨fun _ hx => hPf ▸ mem_image_of_mem f hx,
      hf.bijOn.injOn.mono hP.isPolyhedron.isClosed.frontier_subset, hPf.ge⟩
  have hDs : BijOn f (frontier D) (frontier D) :=
    ⟨fun _ hx => hDf ▸ mem_image_of_mem f hx,
      hg.bijOn.injOn.mono hD.isPolyhedron.isClosed.frontier_subset, hDf.ge⟩
  have hPB : MapsTo f (interior P) (interior P) :=
    fun _ hx => (hf.image_interior rfl) ▸ mem_image_of_mem f hx
  have hDB : MapsTo f (interior D) (interior D) :=
    fun _ hx => (hg.image_interior rfl) ▸ mem_image_of_mem f hx
  obtain ⟨x, hx⟩ := hD.interior_nonempty
  have hxP : x ∈ interior P := interior_mono hDP hx
  have hinner := isPLCirclePositive_frontier_iff_orientationParity_eq_zero hD
    hg.isPiecewiseAffineOn.continuousOn hg.bijOn.injOn hDB hDs hx
  have houter := isPLCirclePositive_frontier_iff_orientationParity_eq_zero hP
    hf.isPiecewiseAffineOn.continuousOn hf.bijOn.injOn hPB hPs hxP
  have hsame := embeddingOrientationParity_congr isOpen_interior isOpen_interior
    (hg.isPiecewiseAffineOn.continuousOn.mono interior_subset) (hg.bijOn.injOn.mono interior_subset)
    (hf.isPiecewiseAffineOn.continuousOn.mono interior_subset) (hf.bijOn.injOn.mono interior_subset)
    hx hxP Filter.EventuallyEq.rfl
  rw [hinner, houter, hsame]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarSubdiskOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedSphereOrientation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem IsPLSphere.isPLCirclePositive_iff_of_disk_family
    {ι : Type*} {S : Set E} (hS : IsPLSphere 2 S)
    {D : ι → Set E} {q : ι → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDS : ∀ i, D i ⊆ S) (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    {G : E → E} (hG : IsPLHomeomorphOn G S S) (hGD : ∀ i, G '' D i = D i) (i j : ι) :
    IsPLCirclePositive (q i '' stdSimplexBoundary 2) G ↔
      IsPLCirclePositive (q j '' stdSimplexBoundary 2) G := by
  classical
  by_cases hij : i = j
  · subst i
    rfl
  let J := fun k => q k '' stdSimplexBoundary 2
  have hJD (k : ι) : J k ⊆ D k :=
    image_subset_iff.mpr fun _ hx => (hq k).bijOn.mapsTo hx.1
  have hGdisk (k : ι) : IsPLHomeomorphOn G (D k) (D k) := by
    have h := hG.restrict (IsPLBall.isPolyhedron ⟨q k, hq k⟩) (hDS k)
    rwa [hGD k] at h
  have hGJ (k : ι) : G '' J k = J k := by
    simpa only [J, image_comp] using ((hq k).trans (hGdisk k)).image_stdSimplexBoundary_congr (hq k)
  let C := S \ (D j \ J j)
  have hC : IsPLBall 2 C := by
    have h := hS.isPLBall_closure_sdiff (show IsPLBall 2 (D j) from ⟨q j, hq j⟩) (hDS j)
    rwa [hS.closure_sdiff_eq_sdiff_image_stdSimplexBoundary (hq j) (hDS j)] at h
  have hGC : G '' C = C := by
    change G '' (S \ (D j \ J j)) = S \ (D j \ J j)
    rw [hG.bijOn.injOn.image_sdiff_subset (sdiff_subset.trans (hDS j)), hG.image_eq,
      (hGdisk j).bijOn.injOn.image_sdiff_subset (hJD j), hGD j, hGJ j]
  have hGcomp : IsPLHomeomorphOn G C C := by
    have h := hG.restrict hC.isPolyhedron sdiff_subset
    rwa [hGC] at h
  obtain ⟨χ, A, hA, hχ, hχJ, hχi⟩ := hS.exists_holed_chart hq hDS hdis j
  obtain ⟨hiC, hiA, hχD, hχJi⟩ := hχi i hij
  let f := χ ∘ G ∘ Function.invFunOn χ C
  have hf : IsPLHomeomorphOn f A A := (hχ.symm.trans hGcomp).trans hχ
  have hfD : f '' (χ '' D i) = χ '' D i := by
    rw [← image_comp]
    have heq : EqOn (f ∘ χ) (χ ∘ G) (D i) := by
      intro x hx
      change χ (G (Function.invFunOn χ C (χ x))) = χ (G x)
      rw [hχ.bijOn.invOn_invFunOn.1 (hiC hx)]
    rw [heq.image_eq, image_comp, hGD i]
  have hsub := isPLCirclePositive_frontier_iff_of_subdisk hA
    ((show IsPLBall 2 (D i) from ⟨q i, hq i⟩).of_isPLHomeomorphOn hχD)
    (hiA.trans interior_subset) hf hfD
  have hJjC : J j ⊆ C := fun _ hx => ⟨hDS j (hJD j hx), fun h => h.2 hx⟩
  have hi := hχ.isPLCirclePositive_conj_iff ((hJD i).trans hiC)
    (fun _ hx => hGJ i ▸ mem_image_of_mem G hx)
  have hj := hχ.isPLCirclePositive_conj_iff hJjC
    (fun _ hx => hGJ j ▸ mem_image_of_mem G hx)
  rw [hχJi] at hi
  rw [hχJ] at hj
  exact hi.symm.trans (hsub.trans hj)

theorem IsPLSphere.exists_disk_family_map_reversing_circles
    {ι : Type*} [Finite ι] {S : Set E} (hS : IsPLSphere 2 S)
    {D : ι → Set E} {q : ι → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDS : ∀ i, D i ⊆ S) (hdis : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ G : E → E, IsPLHomeomorphOn G S S ∧ (∀ i, G '' D i = D i) ∧
      ∀ i, ¬ IsPLCirclePositive (q i '' stdSimplexBoundary 2) G := by
  classical
  by_cases hι : Nonempty ι
  · let i₀ := Classical.choice hι
    obtain ⟨G, hG, hGD, hneg⟩ :=
      hS.exists_disk_family_map_not_isPLCirclePositive hq hDS hdis i₀
    exact ⟨G, hG, hGD, fun i hi =>
      hneg ((hS.isPLCirclePositive_iff_of_disk_family hq hDS hdis hG hGD i i₀).mp hi)⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨id, hS.isPolyhedron.isPLHomeomorphOn_id, fun i => isEmptyElim i, fun i => isEmptyElim i⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedSphereOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedCellOrientation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLBall.exists_disk_family_map_with_circle_parity
    {P : Set E3} (hP : IsPLBall 3 P) {ι : Type*} [Finite ι]
    {D : ι → Set E3} {q : ι → (Fin 3 → ℝ) → E3}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDP : ∀ i, D i ⊆ frontier P) (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (σ : ZMod 2) :
    ∃ N : E3 → E3, IsPLHomeomorphOn N P P ∧ (∀ i, N '' D i = D i) ∧
      ∀ i, circleOrientationParity (q i '' stdSimplexBoundary 2) N = σ := by
  classical
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 from by decide) σ with hσ | hσ
  · subst σ
    exact ⟨id, hP.isPolyhedron.isPLHomeomorphOn_id, fun _ => image_id _,
      fun i => circleOrientationParity_id ((hq i).isPLSphere_image_stdSimplexBoundary (n := 1))⟩
  · subst σ
    obtain ⟨G, hG, hGD, hneg⟩ :=
      hP.isPLSphere_frontier.exists_disk_family_map_reversing_circles hq hDP hdis
    obtain ⟨r, hr⟩ := hP
    have hGb : IsPLHomeomorphOn G (r '' stdSimplexBoundary 3)
        (r '' stdSimplexBoundary 3) := by rw [hr.image_stdSimplexBoundary]; exact hG
    obtain ⟨N, hN, hNG⟩ := exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary hr hr hGb
    rw [hr.image_stdSimplexBoundary] at hNG
    refine ⟨N, hN, fun i => ((hNG.mono (hDP i)).image_eq).trans (hGD i), ?_⟩
    intro i
    have hJ : q i '' stdSimplexBoundary 2 ⊆ frontier P :=
      ((image_subset_iff (s := stdSimplexBoundary 2) (t := D i)).mpr
        fun _ hx => (hq i).bijOn.mapsTo hx.1).trans (hDP i)
    rw [circleOrientationParity_congr (hNG.mono hJ)]
    simp [circleOrientationParity, hneg i]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

theorem IsPLCellOn.exists_disk_family_map_with_circle_parity
    {P PB : Set M} (hP : IsPLCellOn 3 P PB) {ι : Type*} [Finite ι]
    {D J : ι → Set M} (hD : ∀ i, IsPLCellOn 2 (D i) (J i))
    (hDP : ∀ i, D i ⊆ PB) (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    {b : OpenPartialHomeomorph M E3} (hb : b ∈ (plGroupoid 3).maximalAtlas M)
    (hPb : P ⊆ b.source) (σ : ZMod 2) :
    ∃ N : M → M, IsPLHomeomorphInto 3 N P ∧ N '' P = P ∧
      (∀ i, N '' D i = D i) ∧ (∀ i, N '' J i = J i) ∧
      ∀ i (c : OpenPartialHomeomorph M E3), J i ⊆ c.source →
        circleOrientationParity (c '' J i) (c ∘ N ∘ c.symm) = σ := by
  have hDP' (i : ι) : D i ⊆ P := (hDP i).trans hP.boundary_subset
  have hDb (i : ι) : D i ⊆ b.source := (hDP' i).trans hPb
  have hJb (i : ι) : J i ⊆ b.source := (hD i).boundary_subset.trans (hDb i)
  obtain ⟨hB, hPB⟩ := hP.isPLBall_image_chart hb hPb
  choose q hq hqJ using fun i => (hD i).exists_isPLHomeomorphOn_image_chart hb (hDb i)
  have hDfr (i : ι) : b '' D i ⊆ frontier (b '' P) := by
    rw [← hPB]
    exact image_mono (hDP i)
  have hdisb : Pairwise fun i j => Disjoint (b '' D i) (b '' D j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : y = x := b.injOn (hDb j hy) (hDb i hx) hyx
    exact disjoint_left.mp (hdis hij) hx (hxy ▸ hy)
  obtain ⟨n, hn, hnD, hnσ⟩ := hB.exists_disk_family_map_with_circle_parity hq hDfr hdisb σ
  have hBt : b '' P ⊆ b.target := image_subset_iff.mpr fun _ hx => b.map_source (hPb hx)
  have hbback : b.symm '' (b '' P) = P := b.symm_image_image_of_subset_source hPb
  have hi := isPLHomeomorphInto_symm_of_mem_maximalAtlas hb hB.isPolyhedron hBt
  let N := b.symm ∘ n ∘ Function.invFunOn b.symm (b '' P)
  obtain ⟨hN, hNim⟩ := exists_isPLHomeomorphInto_of_isPLHomeomorphOn hi hi hn
  rw [hbback] at hN hNim
  have hNb (x : E3) (hx : x ∈ b '' P) : N (b.symm x) = b.symm (n x) := by
    change b.symm (n (Function.invFunOn b.symm (b '' P) (b.symm x))) = _
    rw [hi.injOn.leftInvOn_invFunOn hx]
  have hND (i : ι) : N '' D i = D i := by
    have hback : b.symm '' (b '' D i) = D i := b.symm_image_image_of_subset_source (hDb i)
    have heq : EqOn (N ∘ b.symm) (b.symm ∘ n) (b '' D i) :=
      fun x hx => hNb x (image_mono (hDP' i) hx)
    calc
      N '' D i = N '' (b.symm '' (b '' D i)) := by rw [hback]
      _ = (N ∘ b.symm) '' (b '' D i) := (image_comp _ _ _).symm
      _ = (b.symm ∘ n) '' (b '' D i) := heq.image_eq
      _ = b.symm '' (n '' (b '' D i)) := image_comp _ _ _
      _ = D i := by rw [hnD i, hback]
  have hNJ (i : ι) : N '' J i = J i := by
    have hnDi : IsPLHomeomorphOn n (b '' D i) (b '' D i) := by
      have ht := hn.restrict (IsPLBall.isPolyhedron ⟨q i, hq i⟩) (image_mono (hDP' i))
      rwa [hnD i] at ht
    have hnJi : n '' (b '' J i) = b '' J i := by
      rw [hqJ i]
      simpa only [image_comp] using ((hq i).trans hnDi).image_stdSimplexBoundary_congr (hq i)
    have hback : b.symm '' (b '' J i) = J i := b.symm_image_image_of_subset_source (hJb i)
    have heq : EqOn (N ∘ b.symm) (b.symm ∘ n) (b '' J i) := fun x hx =>
      hNb x (image_mono ((hD i).boundary_subset.trans (hDP' i)) hx)
    calc
      N '' J i = N '' (b.symm '' (b '' J i)) := by rw [hback]
      _ = (N ∘ b.symm) '' (b '' J i) := (image_comp _ _ _).symm
      _ = (b.symm ∘ n) '' (b '' J i) := heq.image_eq
      _ = b.symm '' (n '' (b '' J i)) := image_comp _ _ _
      _ = J i := by rw [hnJi, hback]
  refine ⟨N, hN, hNim, hND, hNJ, ?_⟩
  intro i c hJc
  have heq : EqOn (b ∘ N ∘ b.symm) n (b '' J i) := by
    intro x hx
    have hxB : x ∈ b '' P := image_mono ((hD i).boundary_subset.trans (hDP' i)) hx
    change b (N (b.symm x)) = n x
    rw [hNb x hxB, b.right_inv (hBt (hn.bijOn.mapsTo hxB))]
  have hbase : circleOrientationParity (b '' J i) (b ∘ N ∘ b.symm) = σ := by
    rw [circleOrientationParity_congr heq, hqJ i]
    exact hnσ i
  have hchange := circleOrientationParity_chart_eq b c (hJb i) hJc
    (fun x hx => hNJ i ▸ mem_image_of_mem N hx)
  exact hchange.symm.trans hbase

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedCellOrientation.lean ======
