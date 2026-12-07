-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/CappedFlat.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/CappedFlat.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.CapPatches
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.SurfacePatch
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.LocalFrontier

open Set Filter Metric Topology Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion (ModelPlane Coordinates PlaneGerm)

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- A neighborhood of the marked point is carried to a coordinate plane. -/
def TopologicallyFlatAt (Z : Set R3) (x : R3) : Prop :=
  ∃ e : R3 ≃ₜ Coordinates, e x = 0 ∧ ∀ᶠ y in 𝓝 0, e.symm y ∈ Z ↔ y.2 = 0

/-- The capped surface has ambient PL plane germs at every disk point,
including the seam, and topological plane germs on its whole outer cap. -/
theorem capped_surface_locally_flat {K D P : Set R3} (cmp : IsCompact K) (cv : Convex ℝ K)
    (dc : IsCompact D) (boundary : HasCutPlanes (frontier K)) (disk : HasCutPlanes D)
    (L : R3 →ᵃ[ℝ] ℝ) (hop : IsOpenMap L) {c : R3} (hc : c ∈ interior K) (zero : L c = 0)
    (cut : D = K ∩ L ⁻¹' {0}) (h : R3 ≃ₜ R3) (f : D ≃ₜ P)
    (pl : ∃ G : Finset (R3 →ᵃ[ℝ] R3), ∀ x : D, ∃ g ∈ G, (f x).val = g x.val)
    (germ : ∀ x ∈ D ∩ frontier K, Germ h x)
    (rim : ∀ x : D, x.val ∈ frontier K → (f x).val = h x.val)
    (proper : ∀ x : D, x.val ∉ frontier K → (f x).val ∈ h '' interior K) :
    let Z := h '' (frontier K ∩ L ⁻¹' Ici 0) ∪ P
    (∀ y ∈ P, PlaneGerm Z y) ∧ ∀ y ∈ Z, TopologicallyFlatAt Z y := by
  classical
  let A := K ∩ L ⁻¹' Ici 0
  let Z := h '' (frontier K ∩ L ⁻¹' Ici 0) ∪ P
  obtain ⟨cc,ca,ia,front⟩ := convex_cut_side cmp cv L hop hc zero
  change frontier A = _ at front
  rw [← cut] at front
  have cutA : HasCutPlanes (frontier A) := by
    obtain ⟨U,hU⟩ := boundary
    have above : HasCutPlanes (frontier K ∩ L ⁻¹' Ici 0) := ⟨insert L U,fun M hM =>
      (hU M (Finset.subset_insert _ _ |>.trans hM)).inter
        (fun x hx y hy => hy L (hM (Finset.mem_insert_self ..)) hx)⟩
    exact front ▸ above.union disk
  have sides := capped_surface_patches cmp dc boundary disk L cut h f pl germ rim proper
  obtain ⟨F,cont,inj,Fh,Ff,im⟩ := boundary_and_disk_map dc.isClosed h f rim proper
  have subset : frontier A ⊆ frontier K ∪ D := front ▸ union_subset_union_left _ inter_subset_left
  have image : F '' frontier A = Z := by rw [front,image_union,(Fh.mono inter_subset_left).image_eq,im]
  obtain ⟨sphereChart⟩ := capped_surface_sphere cmp cv L hop hc zero cut h f rim proper
  let : ChartedSpace ModelPlane Z := sphereChart.symm.chartedSpace
  have reg := (ca.closure_interior_eq_closure_of_nonempty_interior ia).trans cc.isClosed.closure_eq
  obtain ⟨M,sel⟩ := pl
  have face (x : D) : PlaneGerm Z ((f x).val) := by
    have pA : x.val ∈ frontier A := front ▸ Or.inr x.2
    rw [← Ff x]
    have build := planeGerm_of_embedded_frontier_selection cc reg cutA F (cont.mono subset) (inj.mono subset) image.le pA
    by_cases bx : x.val ∈ frontier K
    · obtain ⟨N,ns⟩ := germ x.val ⟨x.2,bx⟩
      apply build (M ∪ N)
      filter_upwards [ns] with z hz
      intro hf
      rcases (front ▸ hf : z ∈ (frontier K ∩ L ⁻¹' Ici 0) ∪ D) with zz | zd
      · obtain ⟨g,hg,eq⟩ := hz
        exact ⟨g,Finset.mem_union_right _ hg,(Fh zz.1).trans eq⟩
      · obtain ⟨g,hg,eq⟩ := sel ⟨z,zd⟩
        exact ⟨g,Finset.mem_union_left _ hg,(Ff ⟨z,zd⟩).trans eq⟩
    · apply build M
      filter_upwards [isClosed_frontier.isOpen_compl.mem_nhds bx] with z hz
      intro hf
      have zd : z ∈ D := (front ▸ hf : z ∈ (frontier K ∩ L ⁻¹' Ici 0) ∪ D).resolve_left fun h => hz h.1
      obtain ⟨g,hg,eq⟩ := sel ⟨z,zd⟩
      exact ⟨g,hg,(Ff ⟨z,zd⟩).trans eq⟩
  have marked (y : R3) (hy : y ∈ P) : PlaneGerm Z y := by
    obtain ⟨x,eq⟩ := f.surjective ⟨y,hy⟩
    have ev : (f x).val = y := congrArg Subtype.val eq
    exact ev ▸ face x
  refine ⟨marked,?_⟩
  intro y hy
  by_cases yp : y ∈ P
  · obtain ⟨e,_,ep,near⟩ := marked y yp
    exact ⟨e,ep,near⟩
  obtain ⟨x,hx,rfl⟩ := hy.resolve_right yp
  have regK := (cv.closure_interior_eq_closure_of_nonempty_interior ⟨c,hc⟩).trans cmp.isClosed.closure_eq
  obtain ⟨a,_,_,af⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall cv ⟨c,hc⟩ cmp.isBounded
  let : ChartedSpace ModelPlane (frontier K) :=
    ((a.image (frontier K)).trans (Homeomorph.setCongr af)).symm.chartedSpace
  obtain ⟨e,_,ep,near⟩ := planeGerm_of_local_cuts hx.1 regK boundary (.of_forall fun _ => Iff.rfl)
  let u := h.symm.trans e
  have ux : u (h x) = 0 := by change e (h.symm (h x)) = _; rw [h.symm_apply_apply,ep]
  have lim : Tendsto u.symm (𝓝 0) (𝓝 (h x)) := by rw [← ux]; simpa using u.symm.continuous.continuousAt.tendsto (x := u (h x))
  refine ⟨u,ux,?_⟩
  filter_upwards [lim.eventually (sides.2 (h x) ⟨hy,yp⟩),near] with w hw he
  exact hw.trans (h.injective.mem_set_image.trans he)

/-- Ordinary three-dimensional Schoenflies for locally flat two-spheres implies
relative unknotting of every prescribed piecewise affine proper tetrahedral disk. -/
theorem extend_disk_of_locally_flat_schoenflies
    (fill : ∀ Z : Set R3, Nonempty (Z ≃ₜ sphere (0:R3) 1) → (∀ y ∈ Z, TopologicallyFlatAt Z y) →
      ∃ S : Set R3, Nonempty (closedBall (0:R3) 1 ≃ₜ S) ∧ frontier S = Z)
    (t : Fin 4 → R3) (ht : AffineIndependent ℝ t) {P : Set R3} (h : R3 ≃ₜ R3)
    (f : midsectionDisk t ≃ₜ P)
    (pl : ∃ G : Finset (R3 →ᵃ[ℝ] R3), ∀ x : midsectionDisk t, ∃ g ∈ G, (f x).val = g x.val)
    (germ : ∀ x ∈ midsectionDisk t ∩ frontier (solid t), Germ h x)
    (rim : ∀ x : midsectionDisk t, x.val ∈ frontier (solid t) → (f x).val = h x.val)
    (proper : ∀ x : midsectionDisk t, x.val ∉ frontier (solid t) → (f x).val ∈ h '' interior (solid t)) :
    ∃ e : solid t ≃ₜ h '' solid t, (∀ x : solid t, x.val ∈ frontier (solid t) → (e x).val = h x.val) ∧
      ∀ (x : solid t) (hx : x.val ∈ midsectionDisk t), (e x).val = (f ⟨x.val,hx⟩).val := by
  classical
  have sub : midsectionDisk t ⊆ solid t := by
    have vt (i : Fin 4) : t i ∈ solid t := subset_convexHull ℝ _ (mem_range_self _)
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro x (rfl | rfl | hx)
    · exact (convex_convexHull ℝ _).midpoint_mem (vt 0) (vt 1)
    · exact vt 2
    · exact hx ▸ vt 3
  apply extend_midsection_of_cap_fillings t ht h f sub rim proper
  rintro L hop ⟨c,hc,zero⟩ cut Z sphereChart
  apply fill _ sphereChart
  let s : Finset R3 := {midpoint ℝ (t 0) (t 1),t 2,t 3}
  have eq : midsectionDisk t = convexHull ℝ (s : Set R3) := by simp [midsectionDisk,s]
  exact (capped_surface_locally_flat ((finite_range t).isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    (eq ▸ s.finite_toSet.isCompact_convexHull ℝ) (cuts_tetrahedron_frontier t ht) (eq ▸ cuts_convexHull s)
    L hop hc zero cut h f pl germ rim proper).2

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
