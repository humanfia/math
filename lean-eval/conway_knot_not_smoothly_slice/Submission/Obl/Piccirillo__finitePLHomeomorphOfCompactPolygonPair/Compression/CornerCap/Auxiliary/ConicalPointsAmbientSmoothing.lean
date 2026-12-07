-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/ConicalPointsAmbientSmoothing.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.CircleArcPair
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.BuildZ
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.CyclicBranchDiskNeighborhoods
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SimpleChartedArcs
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceCircleFinitePosition
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceHomotopicCirclesCutRegion

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.ConicalPointsAmbientSmoothing
section

open Set Topology
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceHomotopicCirclesCutRegion
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCircleFinitePosition.ArcBridge
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.isOpen_arc_core, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldArcs.lean:43-62, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_homotopic_circles_cut_region | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | variable {X : Type*} [TopologicalSpace X]
theorem isOpen_arc_core [ChartedSpace ℝ X] (a : C(unitInterval, X))
    (ha : Function.Injective a) : IsOpen (a '' Ioo (0 : unitInterval) 1) := by
  let U := Ioo (0 : ℝ) 1
  letI : Nonempty U := ⟨⟨1 / 2, by norm_num [U]⟩⟩
  letI : ChartedSpace ℝ U := isOpen_Ioo.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let f : U → X := fun t => a ⟨t, t.property.1.le, t.property.2.le⟩
  have hfc : Continuous f := a.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hfi : Function.Injective f := by
    intro s t h
    exact Subtype.ext (congrArg (fun t : unitInterval => (t : ℝ)) (ha h))
  have hfo := isOpenMap_of_real_charted_injective f hfc hfi
  have heq : range f = a '' Ioo (0 : unitInterval) 1 := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨⟨t, t.property.1.le, t.property.2.le⟩, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  rw [← heq, ← image_univ]
  exact hfo _ isOpen_univ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.arc_frontier_subset_endpoints, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldArcs.lean:64-78, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_homotopic_circles_cut_region | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | variable {X : Type*} [TopologicalSpace X]
theorem arc_frontier_subset_endpoints [T2Space X] [ChartedSpace ℝ X]
    (a : C(unitInterval, X)) (ha : Function.Injective a) :
    frontier (range a) ⊆ {a 0, a 1} := by
  intro x hx
  obtain ⟨t, rfl⟩ := (isCompact_range a.continuous).isClosed.frontier_subset hx
  by_cases ht0 : t = 0
  · simp [ht0]
  by_cases ht1 : t = 1
  · simp [ht1]
  exfalso
  apply hx.2
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((isOpen_arc_core a ha).mem_nhds
      ⟨t, ⟨lt_of_le_of_ne unitInterval.nonneg' (Ne.symm ht0),
        lt_of_le_of_ne unitInterval.le_one' ht1⟩, rfl⟩) (image_subset_range _ _))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.arc_start_not_mem_interior, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldArcs.lean:80-113, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_homotopic_circles_cut_region | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | variable {X : Type*} [TopologicalSpace X]
/-- A closed embedded interval has genuine endpoints in a line-charted
space: its initial point is never interior to its range. -/
theorem arc_start_not_mem_interior [T2Space X] [ChartedSpace ℝ X]
    (a : C(unitInterval, X)) (ha : Function.Injective a) :
    a 0 ∉ interior (range a) := by
  intro h0
  let e : unitInterval ≃ₜ range a :=
    (Equiv.ofInjective a ha).toHomeomorphOfContinuousClosed
      (a.continuous.subtype_mk _) (a.continuous.subtype_mk _).isClosedMap
  let U := interior (range a)
  letI : Nonempty U := ⟨⟨a 0, h0⟩⟩
  letI : ChartedSpace X U := isOpen_interior.isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI : ChartedSpace ℝ U := ChartedSpace.comp ℝ X U
  let f : U → ℝ := fun x => (e.symm ⟨x, interior_subset x.property⟩ : ℝ)
  have hfc : Continuous f := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hfi : Function.Injective f := by
    intro x y h
    have he := e.symm.injective (Subtype.ext h)
    exact Subtype.ext (congrArg (fun t : range a => (t : X)) he)
  have hfo : IsOpen (range f) := isOpen_range_real_charted f hfc hfi
  have hzero : f ⟨a 0, h0⟩ = 0 := by
    change (e.symm (e 0) : ℝ) = 0
    rw [e.symm_apply_apply]
    rfl
  have hmem : (0 : ℝ) ∈ range f := ⟨⟨a 0, h0⟩, hzero⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hfo.mem_nhds hmem)
  have hm : -δ / 2 ∈ range f := hδsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
    linarith)
  obtain ⟨x, hx⟩ := hm
  have hxnonneg : 0 ≤ f x := (e.symm ⟨x, interior_subset x.property⟩).property.1
  rw [hx] at hxnonneg
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.exists_arc_endpoint_access, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldArcs.lean:115-146, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_homotopic_circles_cut_region | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | variable {X : Type*} [TopologicalSpace X]
/-- An injective path from outside an arc first meets it at an endpoint. -/
theorem exists_arc_endpoint_access [T2Space X] [ChartedSpace ℝ X]
    (a : C(unitInterval, X)) (ha : Function.Injective a) {x : X}
    (hx : x ∉ range a) (p : Path x (a 0)) (hp : Function.Injective p) :
    ∃ b : C(unitInterval, X), Function.Injective b ∧ b 0 = x ∧
      (b 1 = a 0 ∨ b 1 = a 1) ∧ ∀ t, b t ∈ range a → t = 1 := by
  have hclosed := (isCompact_range a.continuous).isClosed
  have hnonempty : (p ⁻¹' range a).Nonempty := ⟨1, by rw [mem_preimage, p.target]; exact mem_range_self 0⟩
  obtain ⟨t, ht, hmin⟩ := (hclosed.preimage p.continuous).isCompact.exists_isLeast hnonempty
  have ht0 : (0 : unitInterval) < t := by
    apply lt_of_le_of_ne unitInterval.nonneg'
    intro he
    change p t ∈ range a at ht
    rw [← he, p.source] at ht
    exact hx ht
  have hfirst (s : unitInterval) (hst : s < t) : p s ∉ range a := by
    intro hs
    exact hst.not_ge (hmin hs)
  have hfront : p t ∈ frontier (range a) :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ.first_return_mem_frontier hclosed p ht0 ht
      (fun s hs hst => hfirst s hst)
  let b := subarc p.toContinuousMap 0 t
  refine ⟨b, subarc_injective _ hp ht0, ?_, ?_, ?_⟩
  · exact (subarc_zero _ _ _).trans p.source
  · dsimp only [b]
    rw [subarc_one]
    exact arc_frontier_subset_endpoints a ha hfront
  · intro s hs
    by_contra hne
    apply hfirst (Icc.convexComb 0 t s) ?_ hs
    simpa only [Icc.convexComb_one] using strictMono_convexComb ht0
      (lt_of_le_of_ne unitInterval.le_one' hne)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.exists_local_real_arc, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldArcs.lean:148-163, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_homotopic_circles_cut_region | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | variable {X : Type*} [TopologicalSpace X]
theorem exists_local_real_arc [ChartedSpace ℝ X] (x : X) :
    ∃ a : C(unitInterval, X), Function.Injective a ∧ x ∈ a '' Ioo (0 : unitInterval) 1 := by
  obtain ⟨U, hxU, hU, -, e, he⟩ :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.CyclicBranchDiskNeighborhoods.exists_pointed_chart_subset
      (E := ℝ) x isOpen_univ (mem_univ x)
  let a : C(unitInterval, X) := ⟨fun t => (e.symm (2 * (t : ℝ) - 1)).val, by fun_prop⟩
  refine ⟨a, ?_, ?_⟩
  · intro s t h
    have hh := e.symm.injective (Subtype.ext h)
    apply Subtype.ext
    change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at hh
    linarith
  · refine ⟨⟨1 / 2, by norm_num⟩, by change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num, ?_⟩
    change (e.symm (2 * (1 / 2 : ℝ) - 1)).val = x
    norm_num
    rw [← he, e.symm_apply_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.exists_arc_superset_insert, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldArcs.lean:165-213, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_homotopic_circles_cut_region | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | variable {X : Type*} [TopologicalSpace X]
theorem exists_arc_superset_insert [T2Space X] [ChartedSpace ℝ X] [PathConnectedSpace X]
    (a : C(unitInterval, X)) (ha : Function.Injective a) (x : X) :
    ∃ c : C(unitInterval, X), Function.Injective c ∧ insert x (range a) ⊆ range c := by
  by_cases hx : x ∈ range a
  · exact ⟨a, ha, insert_subset hx Subset.rfl⟩
  have hxa : x ≠ a 0 := fun h => hx (h ▸ mem_range_self 0)
  obtain ⟨p, hp⟩ := exists_injective_path_of_real_charts hxa
  obtain ⟨b, hb, hb0, hb1, hmeet⟩ := exists_arc_endpoint_access a ha hx p hp
  let pa : Path (a 0) (a 1) := ⟨a, rfl, rfl⟩
  rcases hb1 with hb1 | hb1
  · let pb : Path x (a 0) := ⟨b, hb0, hb1⟩
    refine ⟨(pb.trans pa).toContinuousMap, injective_path_trans pb pa hb ha ?_, ?_⟩
    · intro r s hrs
      have hr : r = 1 := hmeet r ⟨s, hrs.symm⟩
      refine ⟨hr, ha ?_⟩
      change b r = a s at hrs
      change a s = a 0
      rw [← hrs, hr]
      exact hb1
    · change insert x (range a) ⊆ range (pb.trans pa)
      rw [Path.trans_range]
      rintro y (rfl | hy)
      · exact Or.inl ⟨0, hb0⟩
      · exact Or.inr hy
  · let pb : Path x (a 1) := ⟨b, hb0, hb1⟩
    have hasym : Function.Injective pa.symm := by
      intro r s hrs
      have hh := ha hrs
      have hv := congrArg (fun t : unitInterval => (t : ℝ)) hh
      apply Subtype.ext
      change 1 - (r : ℝ) = 1 - (s : ℝ) at hv
      linarith
    refine ⟨(pb.trans pa.symm).toContinuousMap, injective_path_trans pb pa.symm hb hasym ?_, ?_⟩
    · intro r s hrs
      have hr : r = 1 := hmeet r (by
        change pb r ∈ range pa
        rw [← Path.symm_range pa]
        exact ⟨s, hrs.symm⟩)
      refine ⟨hr, hasym ?_⟩
      change pa.symm s = pa.symm 0
      rw [← hrs, hr, pa.symm.source]
      exact hb1
    · change insert x (range a) ⊆ range (pb.trans pa.symm)
      rw [Path.trans_range, Path.symm_range]
      rintro y (rfl | hy)
      · exact Or.inl ⟨0, hb0⟩
      · exact Or.inr hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.exists_arc_containing_finset, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldArcs.lean:215-228, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_homotopic_circles_cut_region | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | variable {X : Type*} [TopologicalSpace X]
/-- Every finite set in a connected line-charted Hausdorff space lies in
one embedded closed interval. -/
theorem exists_arc_containing_finset [T2Space X] [ChartedSpace ℝ X] [PathConnectedSpace X]
    (s : Finset X) : ∃ a : C(unitInterval, X), Function.Injective a ∧ (s : Set X) ⊆ range a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨a, ha, -⟩ := exists_local_real_arc (Classical.arbitrary X)
      exact ⟨a, ha, by simp⟩
  | @insert x s hx ih =>
      obtain ⟨a, ha, hs⟩ := ih
      obtain ⟨b, hb, hab⟩ := exists_arc_superset_insert a ha x
      refine ⟨b, hb, ?_⟩
      simpa only [Finset.coe_insert] using (insert_subset_insert hs).trans hab

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.ConicalPointsAmbientSmoothing

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.ConicalPointsAmbientSmoothing
section

open Set Topology
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCircleFinitePosition
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCircleFinitePosition.ArcBridge
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceHomotopicCirclesCutRegion
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.exists_arc_excursion, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldCircle.lean:16-43, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_circle_finite_position | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | open Submission.Obl.hs_surface_homotopic_circles_cut_region | variable {X : Type*} [TopologicalSpace X]
/-- Compactness supplies an arc whose two ends lie on another arc but
which leaves that arc in between. -/
theorem exists_arc_excursion [T2Space X] [CompactSpace X]
    [ChartedSpace ℝ X] [PathConnectedSpace X] :
    ∃ a d : C(unitInterval, X), Function.Injective a ∧ Function.Injective d ∧
      d 0 ∈ range a ∧ d 1 ∈ range a ∧ ∃ t, d t ∉ range a := by
  classical
  choose d hd hx using fun x : X => exists_local_real_arc x
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => d x '' Ioo (0 : unitInterval) 1)
    (fun x => isOpen_arc_core (d x) (hd x)) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, hx x⟩)
  let P : Finset X := s.biUnion (fun x => {d x 0, d x 1})
  obtain ⟨a, ha, hPa⟩ := exists_arc_containing_finset P
  obtain ⟨x, hxs, hx0⟩ := mem_iUnion₂.mp (hs (mem_univ (a 0)))
  refine ⟨a, d x, ha, hd x, hPa ?_, hPa ?_, ?_⟩
  · simp only [P, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨x, hxs, Or.inl rfl⟩
  · simp only [P, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨x, hxs, Or.inr rfl⟩
  · by_contra h
    push Not at h
    apply arc_start_not_mem_interior a ha
    exact (isOpen_arc_core (d x) (hd x)).subset_interior_iff.mpr
      (fun y hy => by obtain ⟨t, -, rfl⟩ := hy; exact h t) hx0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.exists_excursion_parameters, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldCircle.lean:45-65, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_circle_finite_position | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | open Submission.Obl.hs_surface_homotopic_circles_cut_region | variable {X : Type*} [TopologicalSpace X]
/-- Trim an excursion between its last and first encounters with the
closed set on either side of an omitted parameter. -/
theorem exists_excursion_parameters [T2Space X]
    (a d : C(unitInterval, X)) (h0 : d 0 ∈ range a) (h1 : d 1 ∈ range a)
    (t : unitInterval) (ht : d t ∉ range a) :
    ∃ l r : unitInterval, l < r ∧ d l ∈ range a ∧ d r ∈ range a ∧
      ∀ q, l < q → q < r → d q ∉ range a := by
  have hK := (isCompact_range a.continuous).isClosed.preimage d.continuous
  obtain ⟨l, hl, hmax⟩ := (isClosed_Icc.inter hK).isCompact.exists_isGreatest
    (show (Icc (0 : unitInterval) t ∩ d ⁻¹' range a).Nonempty from
      ⟨0, ⟨⟨le_rfl, unitInterval.nonneg'⟩, h0⟩⟩)
  obtain ⟨r, hr, hmin⟩ := (isClosed_Icc.inter hK).isCompact.exists_isLeast
    (show (Icc t (1 : unitInterval) ∩ d ⁻¹' range a).Nonempty from
      ⟨1, ⟨⟨unitInterval.le_one', le_rfl⟩, h1⟩⟩)
  have hlt : l < t := lt_of_le_of_ne hl.1.2 (fun h => ht (h ▸ hl.2))
  have htr : t < r := lt_of_le_of_ne hr.1.1 (fun h => ht (h ▸ hr.2))
  refine ⟨l, r, hlt.trans htr, hl.2, hr.2, ?_⟩
  intro q hlq hqr hq
  rcases le_total q t with hqt | htq
  · exact hlq.not_ge (hmax ⟨⟨unitInterval.nonneg', hqt⟩, hq⟩)
  · exact hqr.not_ge (hmin ⟨⟨htq, unitInterval.le_one'⟩, hq⟩)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.subarc_injective_of_ne, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldCircle.lean:67-76, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_circle_finite_position | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | open Submission.Obl.hs_surface_homotopic_circles_cut_region | variable {X : Type*} [TopologicalSpace X]
theorem subarc_injective_of_ne (a : C(unitInterval, X)) (ha : Function.Injective a)
    {u v : unitInterval} (huv : u ≠ v) : Function.Injective (subarc a u v) := by
  intro s t h
  have he := congrArg (fun r : unitInterval => (r : ℝ)) (ha h)
  change (1 - (s : ℝ)) * u + (s : ℝ) * v =
    (1 - (t : ℝ)) * u + (t : ℝ) * v at he
  have hm : ((u : ℝ) - v) * ((s : ℝ) - t) = 0 := by nlinarith [he]
  rcases mul_eq_zero.mp hm with h | h
  · exact False.elim (huv (Subtype.ext (sub_eq_zero.mp h)))
  · exact Subtype.ext (sub_eq_zero.mp h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.exists_arc_pair_of_excursion, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldCircle.lean:78-97, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_circle_finite_position | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | open Submission.Obl.hs_surface_homotopic_circles_cut_region | variable {X : Type*} [TopologicalSpace X]
/-- An excursion and the subarc between its endpoints form an arc pair. -/
theorem exists_arc_pair_of_excursion [T2Space X]
    (a d : C(unitInterval, X)) (ha : Function.Injective a) (hd : Function.Injective d)
    (h0 : d 0 ∈ range a) (h1 : d 1 ∈ range a) (t : unitInterval) (ht : d t ∉ range a) :
    ∃ b c : C(unitInterval, X), Function.Injective b ∧ Function.Injective c ∧
      b 0 = c 0 ∧ b 1 = c 1 ∧ ∀ r s, b r = c s → r = 0 ∨ r = 1 := by
  obtain ⟨l, r, hlr, ⟨u, hu⟩, ⟨v, hv⟩, havoid⟩ :=
    exists_excursion_parameters a d h0 h1 t ht
  have huv : u ≠ v := fun h => hlr.ne (hd (hu.symm.trans ((congrArg a h).trans hv)))
  refine ⟨subarc d l r, subarc a u v, subarc_injective d hd hlr,
    subarc_injective_of_ne a ha huv, by simp only [subarc_zero, hu], by simp only [subarc_one, hv], ?_⟩
  intro s q hsq
  by_contra h
  push Not at h
  have hs0 : (0 : unitInterval) < s := lt_of_le_of_ne unitInterval.nonneg' h.1.symm
  have hs1 : s < (1 : unitInterval) := lt_of_le_of_ne unitInterval.le_one' h.2
  apply havoid (Icc.convexComb l r s)
    (by simpa only [Icc.convexComb_zero] using strictMono_convexComb hlr hs0)
    (by simpa only [Icc.convexComb_one] using strictMono_convexComb hlr hs1)
  exact ⟨Icc.convexComb u v q, hsq.symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.circle_homeomorph_arc_pair, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldCircle.lean:99-116, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_circle_finite_position | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | open Submission.Obl.hs_surface_homotopic_circles_cut_region | variable {X : Type*} [TopologicalSpace X]
/-- Any embedded arc pair with disjoint interiors is a circle. -/
theorem circle_homeomorph_arc_pair [T2Space X]
    (b c : C(unitInterval, X)) (hb : Function.Injective b) (hc : Function.Injective c)
    (h0 : b 0 = c 0) (h1 : b 1 = c 1)
    (hcross : ∀ r s, b r = c s → r = 0 ∨ r = 1) :
    Nonempty (Circle ≃ₜ ↥(range b ∪ range c)) :=
  circle_of_two_arcs b c hb hc h0 h1 hcross

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.circle_homeomorph_compact_connected_real_charted, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldCircle.lean:118-141, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_circle_finite_position | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | open Submission.Obl.hs_surface_homotopic_circles_cut_region | variable {X : Type*} [TopologicalSpace X]
/-- A compact connected Hausdorff one-manifold without boundary is a
circle. The proof uses finitely many interval charts and an embedded arc
pair, rather than a classification theorem for manifolds. -/
theorem circle_homeomorph_compact_connected_real_charted
    [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℝ X] :
    Nonempty (Circle ≃ₜ X) := by
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℝ X
  letI : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨a, d, ha, hd, h0, h1, t, ht⟩ := exists_arc_excursion (X := X)
  obtain ⟨b, c, hb, hc, h0, h1, hcross⟩ :=
    exists_arc_pair_of_excursion a d ha hd h0 h1 t ht
  obtain ⟨e⟩ := circle_homeomorph_arc_pair b c hb hc h0 h1 hcross
  let f : Circle → X := fun z => (e z).val
  have hfc : Continuous f := continuous_subtype_val.comp e.continuous
  have hfi : Function.Injective f := fun z w h => e.injective (Subtype.ext h)
  letI : ChartedSpace ℝ Circle := realChartedCircle
  have hfo : IsOpen (range f) := by
    rw [← image_univ]
    exact isOpenMap_of_real_charted_injective f hfc hfi _ isOpen_univ
  have hfu : range f = univ :=
    (show IsClopen (range f) from ⟨(isCompact_range hfc).isClosed, hfo⟩).eq_univ
      (range_nonempty f)
  exact ⟨hfc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hfi, range_eq_univ.mp hfu⟩)⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.ConicalPointsAmbientSmoothing
