import Submission.Lib.LiftedPolyhedra
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk
import LeanPool.ClassificationOfSurfaces.Moise.GeometricTriangulation

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedWeights

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A real coordinate cannot separate all points of an open patch of a surface. -/
private theorem no_open_coordinate {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    (f : X → ℝ) (cf : Continuous f) {U : Set X} (ou : IsOpen U) (nu : U.Nonempty) : ¬ InjOn f U := by
  rintro inj
  obtain ⟨x,hx⟩ := nu
  let ch := chartAt Plane x
  let O := ch '' (U ∩ ch.source)
  have op : IsOpen O := ch.isOpen_image_of_subset_source (ou.inter ch.open_source) inter_subset_right
  have xo : ch x ∈ O := mem_image_of_mem _ ⟨hx,mem_chart_source _ _⟩
  have back (z : O) : ch.symm z.val ∈ U ∩ ch.source := by
    obtain ⟨p,hp,h⟩ := z.property
    rw [← h,ch.left_inv hp.2]
    exact hp
  have tgt (z : O) : z.val ∈ ch.target := by
    obtain ⟨p,hp,h⟩ := z.property
    exact h ▸ ch.map_source hp.2
  let E := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × ℝ) (F := Plane)
    (by simp [Module.finrank_prod,Plane])).toHomeomorph
  let g (z : O) := E (f (ch.symm z.val),0)
  have cg : Continuous g := E.continuous.comp ((cf.comp (ch.continuousOn_symm.comp_continuous
    continuous_subtype_val tgt)).prodMk continuous_const)
  have ig : Injective g := by
    intro z w h
    apply Subtype.ext
    exact ch.symm.injOn (tgt z) (tgt w) (inj (back z).1 (back w).1 (congrArg Prod.fst (E.injective h)))
  have openRange := Piccirillo__collarTriangulatedRegion.open_range_disk op g cg ig
  let V := E ⁻¹' range g
  have sub : V ⊆ (univ : Set ℝ) ×ˢ {(0:ℝ)} := by
    rintro z ⟨p,hp⟩
    exact ⟨trivial,congrArg Prod.snd (E.injective hp).symm⟩
  have z : (f (ch.symm (ch x)),0) ∈ V := ⟨⟨ch x,xo⟩,rfl⟩
  have mem := (openRange.preimage E.continuous).subset_interior_iff.mpr sub z
  simp [interior_prod_eq] at mem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a face with at most two vertices, one coordinate determines the point. -/
private theorem coordinate_on_edge {s : Finset V} (card : s.card ≤ 2) {a : V} (ha : a ∈ s) :
    InjOn (fun w : V → ℝ => w a) (face s) := by
  have small : (s.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha]; omega
  intro w hw u hu eq
  ext j
  by_cases hj : j ∈ s
  · by_cases hja : j = a
    · exact hja.symm ▸ eq
    have sub : s ⊆ {a,j} := by
      intro k hk
      by_cases he : k = a
      · simp [he]
      · have kj := Finset.card_le_one.mp small _ (Finset.mem_erase.mpr ⟨he,hk⟩) _ (Finset.mem_erase.mpr ⟨hja,hj⟩)
        simp [kj]
    have h₁ := mass_of_face (face_mono sub hw)
    have h₂ := mass_of_face (face_mono sub hu)
    simp [mass,Ne.symm hja] at h₁ h₂
    change w a = u a at eq
    linarith
  · rw [hw.2 j hj,hu.2 j hj]

/-- A finite union of faces is covered by its triangles if none of its
nonempty open sets admits a single injective continuous coordinate. -/
theorem body_eq_triangles_of_no_coordinate (C : Finset (Finset V))
    (noCoord : ∀ (f : body C → ℝ), Continuous f → ∀ {U : Set (body C)},
      IsOpen U → U.Nonempty → ¬ InjOn f U)
    (bound : ∀ s ∈ C, s.card ≤ 3) : body C = body (C.filter (fun s => s.card = 3)) := by
  classical
  let D (s : Finset V) : Set (body C) := Subtype.val ⁻¹' face s
  have cl (s : Finset V) : IsClosed (D s) := (compact_face s).isClosed.preimage continuous_subtype_val
  let small := C.filter (fun s => s.card ≤ 2)
  have nowhere (s : small) : IsNowhereDense (D s.val) := by
    apply (cl s.val).isNowhereDense_iff.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro ⟨p,hp⟩
    have hw : p.val ∈ face s.val := interior_subset (s := D s.val) hp
    obtain ⟨a,ha⟩ : s.val.Nonempty := by
      by_contra! empty
      have mass := mass_of_face hw
      rw [empty] at mass
      simp [MarkedWeights.mass] at mass
    apply noCoord (fun w : body C => w.val a) ((continuous_apply a).comp continuous_subtype_val)
      isOpen_interior ⟨p,hp⟩
    intro x hx y hy he
    exact Subtype.ext (coordinate_on_edge (Finset.mem_filter.mp s.property).2 ha
      (show x.val ∈ face s.val from interior_subset (s := D s.val) hx) (show y.val ∈ face s.val from interior_subset (s := D s.val) hy) he)
  let big := C.filter (fun s => s.card = 3)
  let large := ⋃ s : big, D s.val
  have clL : IsClosed large := isClosed_iUnion_of_finite fun s => cl s.val
  have all : largeᶜ ⊆ ⋃ s : small, D s.val := by
    intro w hw
    obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp w.property
    by_cases he : s.card = 3
    · exact (hw (mem_iUnion.mpr ⟨⟨s,Finset.mem_filter.mpr ⟨hs,he⟩⟩,hm⟩)).elim
    · have le := bound _ hs
      exact mem_iUnion.mpr ⟨⟨s,Finset.mem_filter.mpr ⟨hs,by omega⟩⟩,hm⟩
  have n := IsNowhereDense.iUnion nowhere
  have none := n.mono all
  have empty : largeᶜ ⊆ ∅ := clL.isOpen_compl.interior_eq.symm.subset.trans ((interior_mono subset_closure).trans none.subset)
  apply Subset.antisymm
  · intro w hw
    have mem : (⟨w,hw⟩ : body C) ∈ large := by_contra fun h => empty h
    obtain ⟨s,hs⟩ := mem_iUnion.mp mem
    exact mem_iUnion₂.mpr ⟨s.val,s.property,hs⟩
  · intro w hw
    obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨s,(Finset.mem_filter.mp hs).1,hm⟩

/-- On a plane-charted realization of cells of dimension at most two, the
triangles cover the whole realization, even when lower faces are listed separately. -/
theorem body_eq_triangles (C : Finset (Finset V)) [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (body C)]
    (bound : ∀ s ∈ C, s.card ≤ 3) : body C = body (C.filter (fun s => s.card = 3)) := by
  exact body_eq_triangles_of_no_coordinate C (fun f cf _ ou ne => no_open_coordinate f cf ou ne) bound

open LeanEval.Topology.ClassificationOfSurfaces in
/-- A surface presented by a finite realization of dimension at most two
has an ordinary geometric triangulation with a finite vertex type in Type. -/
theorem triangulation_of_body {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (C : Finset (Finset V)) (e : body C ≃ₜ X)
    (bound : ∀ s ∈ C, s.card ≤ 3) : Nonempty (GeometricTriangulation X) := by
  classical
  let := e.symm.chartedSpace (H := Plane)
  let B := C.filter (fun s => s.card = 3)
  have eq : body C = body B := body_eq_triangles C bound
  let v := Fintype.equivFin V
  let F := B.image (Finset.map v.toEmbedding)
  let R : (V → ℝ) ≃ₜ (Fin (Fintype.card V) → ℝ) := {
    toEquiv := { toFun := fun w j => w (v.symm j), invFun := fun u i => u (v i),
                 left_inv := fun w => funext (fun i => by simp), right_inv := fun w => funext (fun i => by simp) }
    continuous_toFun := continuous_pi (fun j => continuous_apply _)
    continuous_invFun := continuous_pi (fun i => continuous_apply _) }
  have law (w : V → ℝ) : w ∈ body B ↔ R w ∈ GeometricRealization _ F := by
    have tot : (∑ j, R w j) = ∑ i, w i := v.symm.sum_comp w
    constructor
    · intro hw
      obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp hw
      exact ⟨⟨fun j => ws.1.1 _,tot.trans ws.1.2⟩,_,Finset.mem_image_of_mem _ hs,
        fun j hj => ws.2 _ (fun h => hj (Finset.mem_map_equiv.mpr h))⟩
    · rintro ⟨hw,t,ht,wt⟩
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
      have point (i : V) : R w (v i) = w i := congrArg w (v.symm_apply_apply i)
      refine mem_iUnion₂.mpr ⟨s,hs,⟨fun i => (point i) ▸ hw.1 (v i),tot.symm.trans hw.2⟩,fun i hi => ?_⟩
      exact (point i).symm.trans (wt _ (by simpa using hi))
  have repr : R '' body B = GeometricRealization _ F := by
    ext w
    obtain ⟨u,rfl⟩ := R.surjective w
    simpa only [R.injective.mem_set_image] using law u
  refine ⟨{ Vertex := Fin (Fintype.card V), faces := F, faces_card := ?_,
            homeo := ((Homeomorph.setCongr repr.symm).trans (R.image (body B)).symm).trans
              ((Homeomorph.setCongr eq.symm).trans e) }⟩
  intro t ht
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
  exact (Finset.card_map _).trans (Finset.mem_filter.mp hs).2

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedWeights
