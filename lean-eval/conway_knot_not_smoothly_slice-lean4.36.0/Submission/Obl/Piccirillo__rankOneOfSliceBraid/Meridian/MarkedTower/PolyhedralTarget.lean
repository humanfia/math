-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/PolyhedralTarget.lean.
-- Adapted from o150/x0392 at 715ed45, PolyhedralTarget.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SingularDisk

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ cuts_of_finite_selection_image isOpen_germ)
open Set Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- A neighborhood of the given disk inside the image ball can be cut out of
a compact polyhedron. Along the rim it has exactly the original boundary,
with the entire germ of the original side. -/
theorem polyhedral_target {D B U : Set R3} (hd : IsCompact D) (cb : IsCompact B)
    (cuts : HasCutPlanes B) (sub : D ⊆ B) (h : R3 ≃ₜ R3)
    (good : ∀ x ∈ D ∩ frontier B, Germ h x) (op : IsOpen U) (allowed : h '' D ⊆ U) :
    ∃ P V : Set R3, IsCompact P ∧ HasCutPlanes P ∧ P ⊆ (h '' B) ∩ U ∧
      IsOpen V ∧ h '' D ⊆ V ∧ (h '' B) ∩ V ⊆ P := by
  classical
  let R := D ∩ frontier B
  have cR : IsCompact R := hd.inter_right isClosed_frontier
  let G := {x | Germ h x} ∩ h ⁻¹' U
  have hG : IsOpen G := (isOpen_germ h).inter (op.preimage h.continuous)
  obtain ⟨C,cc,cutsC,rc,inG⟩ := polyhedral_neighborhood cR hG
    (fun x hx => ⟨good x hx,allowed (mem_image_of_mem h hx.1)⟩)
  obtain ⟨F,sel⟩ := formulas_of_compact_germs cc (fun _ hx => (inG hx).1)
  let M := h '' (B ∩ C)
  have cm : IsCompact M := (cb.inter_right cc.isClosed).image h.continuous
  have cutsBC : HasCutPlanes (B ∩ C) := by
    obtain ⟨S,hS⟩ := cuts
    obtain ⟨T,hT⟩ := cutsC
    exact ⟨S ∪ T,fun A ht => (hS A (Finset.union_subset_iff.mp ht).1).inter
      (hT A (Finset.union_subset_iff.mp ht).2)⟩
  have hm := cuts_of_finite_selection_image (cb.inter_right cc.isClosed) cutsBC h h.continuous.continuousOn
    F (fun x hx => sel x hx.2)
  let O := (h '' interior B) ∩ U
  have ho : IsOpen O := (h.isOpenMap _ isOpen_interior).inter op
  have core : h '' (D \ interior C) ⊆ O := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨mem_image_of_mem h ?_,allowed (mem_image_of_mem h hx.1)⟩
    by_contra hn
    exact hx.2 (rc ⟨hx.1,subset_closure (sub hx.1),hn⟩)
  obtain ⟨Q,cq,hq,iq,qo⟩ := polyhedral_neighborhood ((hd.diff isOpen_interior).image h.continuous) ho core
  refine ⟨Q ∪ M,interior Q ∪ h '' interior C,cq.union cm,hq.union hm,?_,
    isOpen_interior.union (h.isOpenMap _ isOpen_interior),?_,?_⟩
  · rintro y (hy | ⟨x,hx,rfl⟩)
    · exact ⟨image_mono interior_subset (qo hy).1,(qo hy).2⟩
    · exact ⟨mem_image_of_mem h hx.1,(inG hx.2).2⟩
  · rintro _ ⟨x,hx,rfl⟩
    by_cases hc : x ∈ interior C
    · exact Or.inr (mem_image_of_mem h hc)
    · exact Or.inl (iq (mem_image_of_mem h ⟨hx,hc⟩))
  · rintro y ⟨hy,hy' | ⟨x,hc,rfl⟩⟩
    · exact Or.inl (interior_subset hy')
    · exact Or.inr (mem_image_of_mem h ⟨h.injective.mem_set_image.mp hy,interior_subset hc⟩)

/-- The pulled-back polyhedral target has precisely the same frontier on
the marked polyhedron as the original region. -/
theorem polyhedral_target_pair {D B U : Set R3} (hd : IsCompact D) (cb : IsCompact B)
    (hb : HasCutPlanes B) (sub : D ⊆ B) (h : R3 ≃ₜ R3)
    (good : ∀ x ∈ D ∩ frontier B, Germ h x) (op : IsOpen U) (allowed : h '' D ⊆ U) :
    ∃ P : Set R3, IsCompact P ∧ HasCutPlanes P ∧ P ⊆ (h '' B) ∩ U ∧
      D ⊆ h ⁻¹' P ∧ D ∩ frontier (h ⁻¹' P) = D ∩ frontier B := by
  obtain ⟨P,V,cp,cuts,inside,vop,dv,contains⟩ := polyhedral_target hd cb hb sub h good op allowed
  let A := h ⁻¹' P
  have da : D ⊆ A := fun x hx => contains ⟨mem_image_of_mem h (sub hx),dv (mem_image_of_mem h hx)⟩
  have ab : A ⊆ B := fun _ hx => h.injective.mem_set_image.mp (inside hx).1
  have same {x} (hx : x ∈ D) : x ∈ frontier A ↔ x ∈ frontier B := by
    have xa := da hx
    have im : x ∈ h ⁻¹' V := dv (mem_image_of_mem h hx)
    have agree : B ∩ (h ⁻¹' V) ⊆ A := fun _ hz => contains ⟨mem_image_of_mem h hz.1,hz.2⟩
    constructor
    · intro b
      refine ⟨subset_closure (sub hx),fun hi => b.2 ?_⟩
      apply mem_interior_iff_mem_nhds.mpr
      exact mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.mp hi)
        ((vop.preimage h.continuous).mem_nhds im)) agree
    · exact fun b => ⟨subset_closure xa,fun hi => b.2 (interior_mono ab hi)⟩
  have rim : D ∩ frontier A = D ∩ frontier B :=
    Set.ext fun x => and_congr_right fun hx => same hx
  exact ⟨P,cp,cuts,inside,da,rim⟩

/-- A proper singular disk can be prepared in a compact finite polyhedral target
contained in any specified neighborhood of the original trace. Its rim lies on
the actual frontier of this target, and all its other values lie in the interior. -/
theorem singular_disk_in_polyhedral_target {D B U : Set R3} (hd : IsCompact D) (cd : HasCutPlanes D)
    (cb : IsCompact B) (hb : HasCutPlanes B) (sub : D ⊆ B) (h : R3 ≃ₜ R3)
    (good : ∀ x ∈ D ∩ frontier B, Germ h x) (op : IsOpen U) (allowed : h '' D ⊆ U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (P : Set R3) (q : R3 → R3) (K : SimplicialComplex ℝ R3) (W : Set R3),
      IsCompact P ∧ HasCutPlanes P ∧ P ⊆ (h '' B) ∩ U ∧
      K.faces.Finite ∧ K.space = D ∧ ContinuousOn q D ∧
      (∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn q L (convexHull ℝ (s : Set R3))) ∧
      IsOpen W ∧ D ∩ frontier B ⊆ W ∧ EqOn q h (D ∩ W) ∧
      (∀ x ∈ D ∩ W, ∀ y ∈ D, q x = q y → x = y) ∧
      MapsTo q (D ∩ frontier B) (frontier P) ∧ MapsTo q (D \ frontier B) (interior P) ∧
      ∀ x ∈ D, dist (q x) (h x) < ε := by
  obtain ⟨P,cp,cuts,inside,da,rim⟩ := polyhedral_target_pair hd cb hb sub h good op allowed
  let A := h ⁻¹' P
  obtain ⟨q,K,W,hK,space,cont,aff,ow,rw',eq,one,inner,small⟩ :=
    relative_singular_disk hd cd da h (rim.symm ▸ good) he
  rw [rim] at rw'
  refine ⟨P,q,K,W,cp,cuts,inside,hK,space,cont,aff,ow,rw',eq,one,?_,?_,small⟩
  · intro x hx
    rw [eq ⟨hx.1,rw' hx⟩]
    have hf := (show x ∈ D ∩ frontier A from rim.symm ▸ hx).2
    change x ∈ h ⁻¹' frontier P
    rwa [h.preimage_frontier]
  · intro x hx
    have hi := inner (show x ∈ D \ frontier A from ⟨hx.1,fun hz => hx.2 (show x ∈ D ∩ frontier B from rim ▸ ⟨hx.1,hz⟩).2⟩)
    rwa [show interior A = h ⁻¹' interior P from (h.preimage_interior _).symm,h.image_preimage] at hi

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
