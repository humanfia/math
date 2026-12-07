-- Adapted from this LOT tree, o156/c951742, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/Trace.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.LocalFrontier
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk.MarkChart

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ germ_of_formulas planeGerm_of_local_cuts)

open Set Filter Topology Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Plane Coordinates ModelPlane Formulas AffineCharts PlaneGerm)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk

private theorem cuts_cover_image {f : R3 → R3} {W : Set R3} (hw : AffineCoverOn f W) :
    HasCutPlanes (f '' W) := by
  classical
  obtain ⟨T,hT,pieces⟩ := hw
  have eq : f '' W = ⋃ i : T, f '' solid i.val := by
    rw [← hT,← iUnion_subtype (· ∈ T) (fun i => solid i.val),image_iUnion]
  rw [eq]
  apply HasCutPlanes.iUnion
  intro t
  obtain ⟨L,hL⟩ := (pieces t t.2).2
  rw [hL.image_eq,solid,L.image_convexHull]
  let points := ((finite_range t.val).image L).toFinset
  exact (show (points : Set R3) = L '' range t.val from Finite.coe_toFinset _ ) ▸ cuts_convexHull points

private theorem trace_local_cuts (h : Coordinates ≃ₜ R3) (c : Plane)
    (trace : Germ (fun w : Plane => h (w,0)) c) :
    ∃ S, HasCutPlanes S ∧ ∀ᶠ x in 𝓝 (h (c,0)), x ∈ range (fun w : Plane => h (w,0)) ↔ x ∈ S := by
  let a := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := R3) (F := Coordinates)
    (by simp [Coordinates,Plane,R3,Module.finrank_prod])
  let b := a.symm (c,0)
  let π (x : R3) := (a x).1
  let f (x : R3) := h (π x,0)
  have cπ : Continuous π := continuous_fst.comp a.continuous
  have fπ : Formulas π := (Formulas.affine a.toLinearEquiv.toLinearMap.toAffineMap).fst
  have πb : π b = c := congrArg Prod.fst (a.apply_symm_apply (c,0))
  obtain ⟨F,hF⟩ : Germ f b := (πb ▸ trace : Germ (fun w : Plane => h (w,0)) (π b)).comp
    (germ_of_formulas fπ _) cπ.continuousAt
  obtain ⟨N,hN,ho,hb⟩ := _root_.mem_nhds_iff.mp hF
  obtain ⟨C,r,_,hin,hsub,hcomp,hreg,_⟩ := Submission.Lib.CubicalNeighborhood.exists_boxRegion
    (isCompact_singleton (x := b)) ho (singleton_subset_iff.mpr hb)
  let Q := Submission.Lib.CubicalNeighborhood.boxRegion C r
  obtain ⟨G,_,hG⟩ := Submission.Lib.CubicalNeighborhood.boxRegion_cuts C r
  have cut : HasCutPlanes (frontier Q) :=
    ⟨G,fun T hT x hx y hy => hG x hx y (fun L hl => hy L (hT hl))⟩
  have cover := affineCover_of_selection hcomp hreg cut
    (h.continuous.comp (cπ.prodMk continuous_const)).continuousOn F (fun _ hx => hN (hsub hx))
  refine ⟨f '' Q,cuts_cover_image cover,?_⟩
  let g (x : R3) := a.symm ((h.symm x).1,0)
  have cg : Continuous g := a.symm.continuous.comp ((continuous_fst.comp h.symm.continuous).prodMk continuous_const)
  have gh : g (h (c,0)) = b := by simp [g,b]
  have hnear : ∀ᶠ x in 𝓝 (h (c,0)), g x ∈ Q :=
    cg.continuousAt (mem_of_superset (isOpen_interior.mem_nhds (gh ▸ hin (mem_singleton b))) interior_subset)
  filter_upwards [hnear] with x hx
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,hx,by simp [g,π,f]⟩
  · rintro ⟨y,_,rfl⟩
    exact ⟨π y,rfl⟩

/-- Local PL parametrizations of the embedded trace provide ambient PL charts
carrying the prescribed parametrization to the coordinate plane. -/
theorem marked_of_trace (h : Coordinates ≃ₜ R3) (c : Plane)
    (trace : Germ (fun w : Plane => h (w,0)) c) : MarkedAt h c := by
  let H := (univ : Set Plane) ×ˢ Ici (0:ℝ)
  let D := h '' H
  have hr : closure (interior D) = D := by
    change closure (interior (h '' H)) = _
    rw [← h.image_interior,← h.image_closure]
    simp [D,H,interior_prod_eq,closure_prod_eq]
  let f (w : Plane) := h (w,0)
  have hs : frontier D = range f := by
    change frontier (h '' H) = _
    rw [← h.image_frontier,show frontier H = univ ×ˢ {(0:ℝ)} by simp [H,frontier_prod_eq]]
    ext y
    constructor
    · rintro ⟨⟨w,z⟩,⟨_,hz⟩,rfl⟩
      exact ⟨w,by rw [show z = 0 from hz]⟩
    · rintro ⟨w,rfl⟩
      exact ⟨(w,0),⟨mem_univ _,rfl⟩,rfl⟩
  have emb : Topology.IsEmbedding f := h.isEmbedding.comp (isEmbedding_graph continuous_const)
  let a := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ModelPlane) (F := Plane)
    (by simp [ModelPlane,Plane,Module.finrank_prod])
  let : ChartedSpace ModelPlane (frontier D) :=
    ((a.toHomeomorph.trans emb.toHomeomorph).trans (Homeomorph.setCongr hs.symm)).chartedSpace
  obtain ⟨S,cut,near⟩ := trace_local_cuts h c trace
  have p : h (c,0) ∈ frontier D := hs.symm ▸ mem_range_self c
  have flat := planeGerm_of_local_cuts p hr cut (hs.symm ▸ near)
  exact marked_of_planeGerm h c (hs ▸ flat) trace

/-- A compact relative face can be straightened ambiently once its
two-dimensional trace is locally PL in the interior. -/
theorem straighten_pl_trace (h : Coordinates ≃ₜ R3) (D : Set Plane) (U : Set Coordinates)
    (hD : IsCompact D) (hU : IsOpen U)
    (trace : ∀ w ∈ D, ¬ Germ h (w,0) → (w,0) ∈ U ∧ Germ (fun u : Plane => h (u,0)) w) :
    ∃ (g : Coordinates ≃ₜ R3) (K : Set Coordinates), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      (∀ w : Plane, g (w,0) = h (w,0)) ∧ ∀ w ∈ D, Germ g (w,0) :=
  straighten_marked_face h D U hD hU (fun w hw hb =>
    ⟨(trace w hw hb).1,marked_of_trace _ _ (trace w hw hb).2⟩)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk
