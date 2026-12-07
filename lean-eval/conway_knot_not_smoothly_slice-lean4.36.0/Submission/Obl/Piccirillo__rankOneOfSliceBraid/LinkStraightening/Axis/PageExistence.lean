-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PageExistence.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PageBound
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TriangleSheets

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry Filter AffineMap LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh thirds)

/-- An ambient surface chart supplies a planar parametrization of the
points on the allowed side. Its origin is the given physical point. -/
private theorem parametrization {S A : Set R3} {x : R3} {b : Bool} (chart : ShellPointChart S x b)
    (near : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ A) :
    ∃ f : EdgePlane → R3, Continuous f ∧ Function.Injective f ∧ f 0 = x ∧
      ∀ᶠ z in 𝓝 (0:EdgePlane), (b = true → 0 ≤ z.2) → f z ∈ A := by
  obtain ⟨e,e0,ch⟩ := chart
  let i (z : EdgePlane) : SurfaceFrame := (z,0)
  have ci : Continuous i := continuous_id.prodMk continuous_const
  have ti : Tendsto i (𝓝 0) (𝓝 0) := ci.tendsto 0
  have te : Tendsto e (𝓝 0) (𝓝 x) := e0 ▸ e.continuous.tendsto 0
  refine ⟨e ∘ i,e.continuous.comp ci,e.injective.comp (fun _ _ eq => congrArg Prod.fst eq),e0,?_⟩
  filter_upwards [ti.eventually ch,(te.comp ti).eventually near] with z hz ha side
  exact ha (hz.mpr ⟨rfl,side⟩)

/-- Every neighborhood of a surface point, including a boundary point,
contains the image of an open planar disk in the surface. -/
private theorem nearby_disk {S A : Set R3} {x : R3} {b : Bool} (chart : ShellPointChart S x b)
    (near : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ A) :
    ∃ (f : EdgePlane → R3) (z : EdgePlane), Continuous f ∧ Function.Injective f ∧
      ∀ᶠ u in 𝓝 z, f u ∈ A := by
  obtain ⟨f,cf,inj,_,event⟩ := parametrization chart near
  obtain ⟨U,fit,ou,oz⟩ := mem_nhds_iff.mp event
  have c : Continuous (fun t : ℝ => ((0:ℝ),t)) := continuous_const.prodMk continuous_id
  have has : ∀ᶠ t in 𝓝 (0:ℝ), ((0:ℝ),t) ∈ U := (c.tendsto 0).eventually (ou.mem_nhds oz)
  obtain ⟨t,tp,hit⟩ := has.exists_gt
  refine ⟨f,(0,t),cf,inj,?_⟩
  have pos : ∀ᶠ u : EdgePlane in 𝓝 ((0:ℝ),t), 0 < u.2 := (continuous_snd.tendsto ((0,t):EdgePlane)).eventually (Ioi_mem_nhds tp)
  filter_upwards [ou.mem_nhds hit,pos] with z hz hp using fit hz (fun _ => hp.le)

private theorem cannot_fit_in_edge {S : Set R3} {x p q : R3} {b : Bool} (chart : ShellPointChart S x b)
    (pq : p ≠ q) (near : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ segment ℝ p q) : False := by
  obtain ⟨f,z,cf,inj,fit⟩ := nearby_disk chart near
  have sep : ∃ i : Fin 3, p i ≠ q i := by
    by_contra! h
    exact pq (PiLp.ext h)
  obtain ⟨i,hi⟩ := sep
  let L := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toAffineMap
  let j (v : R3) : EdgePlane := (L v,0)
  have cj : Continuous j := L.continuous_of_finiteDimensional.prodMk continuous_const
  have coord : InjOn j (segment ℝ p q) := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨s,_,rfl⟩ _ ⟨t,_,rfl⟩ eq
    have e : L (lineMap p q s) = L (lineMap p q t) := congrArg Prod.fst eq
    rw [apply_lineMap,apply_lineMap] at e
    exact congrArg (lineMap (k := ℝ) p q) (lineMap_injective ℝ (show L p ≠ L q from hi) e)
  have around := projected_disk_neighborhood f cf inj j cj coord fit
  have c : Continuous (fun t : ℝ => (L (f z),t)) := continuous_const.prodMk continuous_id
  have along : ∀ᶠ t in 𝓝 (0:ℝ), (L (f z),t) ∈ j '' segment ℝ p q := (c.tendsto 0).eventually around
  obtain ⟨t,tp,v,_,eq⟩ := along.exists_gt
  exact tp.ne (congrArg Prod.snd eq)

theorem exists_edge_page {K : Mesh} (finite : K.faces.Finite) {p q : R3} (pq : p ≠ q)
    (edge : ({p,q}:Finset R3) ∈ K.faces) {t : ℝ} (ht : t ∈ Ioo 0 1) {b : Bool}
    (chart : ShellPointChart K.space (lineMap p q t) b) : (thirds K p q).Nonempty := by
  by_contra hn
  have empty : thirds K p q = ∅ := not_nonempty_iff_eq_empty.mp hn
  have near := germ_of_edge_cofaces K finite edge ht (S := ({p,q} : Set R3)) (by simp [empty])
  exact cannot_fit_in_edge chart pq (by simpa only [convexHull_pair] using near)

/-- A surface with an interior plane chart cannot be confined to one incident
triangle at its edge. Projection to the triangle plane would put the marked
point in both the interior and the frontier of the projected triangle. -/
theorem second_edge_page {K : Mesh} (finite : K.faces.Finite) {p q r : R3} (pq : p ≠ q)
    (edge : ({p,q}:Finset R3) ∈ K.faces) (hr : r ∈ thirds K p q) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (chart : ShellPointChart K.space (lineMap p q t) false) :
    ∃ s ∈ thirds K p q, s ≠ r := by
  classical
  by_contra! only
  let s : Finset R3 := {p,q,r}
  have card : s.card = 3 := by simp [s,pq,hr.1.symm,hr.2.1.symm]
  obtain ⟨T⟩ := triangle_sheet card (K.indep hr.2.2)
  have incl : insert p (insert q (thirds K p q)) ⊆ (s : Set R3) := by
    rintro v (rfl | rfl | hv)
    · simp [s]
    · simp [s]
    · simp [s,only v hv]
  have near := germ_of_edge_cofaces K finite edge ht incl
  obtain ⟨f,cf,inj,center,fit⟩ := parametrization chart near
  have inside : ∀ᶠ z in 𝓝 (0:EdgePlane), f z ∈ convexHull ℝ (s : Set R3) := fit.mono fun _ hz => hz (by simp)
  let D := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := _root_.Schoenflies.Plane) (F := EdgePlane)
    (by simp [_root_.Schoenflies.Plane,EdgePlane,Module.finrank_prod])).toHomeomorph
  let j := D ∘ T.project
  have around := projected_disk_neighborhood f cf inj j (D.continuous.comp T.project.continuous_of_finiteDimensional)
    (fun _ hx _ hy eq => T.project_inj hx hy (D.injective eq)) inside
  have atPoint : D '' T.body ∈ 𝓝 (D (T.project (lineMap p q t))) := by
    change (D ∘ T.project) '' convexHull ℝ (s : Set R3) ∈ 𝓝 (D (T.project (f 0))) at around
    rwa [Set.image_comp,T.image_hull,center] at around
  have inBody : T.project (lineMap p q t) ∈ interior T.body := by
    apply mem_interior_iff_mem_nhds.mpr
    simpa only [D.injective.preimage_image] using D.continuous.continuousAt.preimage_mem_nhds atPoint
  have xt := lineMap_mem_segment ℝ p q (Ioo_subset_Icc_self ht)
  have hull : lineMap p q t ∈ convexHull ℝ (s : Set R3) := (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (by simp [s] : p ∈ s)) (subset_convexHull ℝ _ (by simp [s] : q ∈ s)) xt
  exact Set.disjoint_left.mp disjoint_interior_frontier inBody
    ((T.on_frontier hull).mpr ⟨p,by simp [s],q,by simp [s],pq,xt⟩)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
