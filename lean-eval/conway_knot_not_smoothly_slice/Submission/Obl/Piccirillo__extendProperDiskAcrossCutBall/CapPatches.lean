-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/CapPatches.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/CapPatches.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.CappedSpheres
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.SelectionMesh
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Germs

open Set Filter Topology Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions Submission.Lib.PolyhedralPairs
open Submission.Lib.AffineArrangement

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

private theorem cuts_intersection {A B : Set R3} (a : HasCutPlanes A) (b : HasCutPlanes B) :
    HasCutPlanes (A ∩ B) := by
  classical
  obtain ⟨U,hU⟩ := a
  obtain ⟨V,hV⟩ := b
  exact ⟨U ∪ V,fun T bc => (hU T (Finset.union_subset_iff.mp bc).1).inter
    (hV T (Finset.union_subset_iff.mp bc).2)⟩

theorem cuts_tetrahedron_frontier (t : Fin 4 → R3) (ht : AffineIndependent ℝ t) :
    HasCutPlanes (frontier (solid t)) := by
  let b : AffineBasis (Fin 4) ℝ R3 := ⟨t,ht,ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [R3])⟩
  have eq (x : R3) : x ∈ solid t ↔ ∃ _ : Unit, ∀ j, 0 ≤ b.coord j x := by
    change x ∈ convexHull ℝ (range b) ↔ _
    simp [b.convexHull_eq_nonneg_coord]
  obtain ⟨F,_,keep⟩ := Submission.Lib.CubicalNeighborhood.union_frontier_cuts (fun (_ : Unit) j => b.coord j) eq
  exact ⟨F,fun T h x hx y hy => keep x hx y (fun φ hφ => hy φ (h hφ))⟩

/-- A finite-affine ambient germ takes a germ of a compact polyhedral set to
another such germ, even along sets of smaller dimension. -/
theorem image_cuts_near {S : Set R3} (cmp : IsCompact S) (cut : HasCutPlanes S)
    (h : R3 ≃ₜ R3) {x : R3} (germ : Germ h x) :
    ∃ T : Set R3, HasCutPlanes T ∧ ∀ᶠ y in 𝓝 (h x), y ∈ h '' S ↔ y ∈ T := by
  obtain ⟨F,hF⟩ := germ
  obtain ⟨N,hN,op,hx⟩ := _root_.mem_nhds_iff.mp hF
  obtain ⟨C,r,_,hin,hsub,cmpQ,_,_⟩ := Submission.Lib.CubicalNeighborhood.exists_boxRegion
    (isCompact_singleton (x := x)) op (singleton_subset_iff.mpr hx)
  let Q := Submission.Lib.CubicalNeighborhood.boxRegion C r
  obtain ⟨G,hG,_⟩ := Submission.Lib.CubicalNeighborhood.boxRegion_cuts C r
  have qc : HasCutPlanes Q := ⟨G,fun T h x hx y hy => hG x hx y (fun L hL => hy L (h hL))⟩
  have ct := cuts_of_finite_selection_image (cmp.inter_right cmpQ.isClosed) (cuts_intersection cut qc)
    h h.continuous.continuousOn F (fun y hy => hN (hsub hy.2))
  refine ⟨_,ct,?_⟩
  have hi : h.symm (h x) ∈ interior Q := by rw [h.symm_apply_apply]; exact hin (mem_singleton x)
  filter_upwards [h.symm.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi)] with y hy
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,⟨hz,interior_subset (h.symm_apply_apply z ▸ hy)⟩,rfl⟩
  · exact fun hh => image_mono inter_subset_left hh

/-- Along its entire inserted disk a capped surface is locally polyhedral.
Everywhere else it locally equals the image of the original outer surface. -/
theorem capped_surface_patches {K D P : Set R3} (cmp : IsCompact K) (dc : IsCompact D)
    (boundary : HasCutPlanes (frontier K)) (disk : HasCutPlanes D)
    (L : R3 →ᵃ[ℝ] ℝ) (cut : D = K ∩ L ⁻¹' {0}) (h : R3 ≃ₜ R3) (f : D ≃ₜ P)
    (pl : ∃ G : Finset (R3 →ᵃ[ℝ] R3), ∀ x : D, ∃ g ∈ G, (f x).val = g x.val)
    (germ : ∀ x ∈ D ∩ frontier K, Germ h x)
    (rim : ∀ x : D, x.val ∈ frontier K → (f x).val = h x.val)
    (proper : ∀ x : D, x.val ∉ frontier K → (f x).val ∈ h '' interior K) :
    let Z := h '' (frontier K ∩ L ⁻¹' Ici 0) ∪ P
    (∀ y ∈ P, ∃ T : Set R3, HasCutPlanes T ∧ ∀ᶠ z in 𝓝 y, z ∈ Z ↔ z ∈ T) ∧
      ∀ y ∈ Z \ P, ∀ᶠ z in 𝓝 y, z ∈ Z ↔ z ∈ h '' frontier K := by
  classical
  let cap := frontier K ∩ L ⁻¹' Ici 0
  have above : HasCutPlanes (L ⁻¹' Ici 0) :=
    ⟨{L},fun A ha x hx y hy => hy L (ha (Finset.mem_singleton_self _)) hx⟩
  have cp := cuts_intersection boundary above
  have cc : IsCompact cap := (cmp.of_isClosed_subset isClosed_frontier cmp.isClosed.frontier_subset).inter_right
    (isClosed_Ici.preimage L.continuous_of_finiteDimensional)
  obtain ⟨F,cont,_,_,fd,im⟩ := boundary_and_disk_map dc.isClosed h f rim proper
  obtain ⟨G,sel⟩ := pl
  have pc : HasCutPlanes P := by
    rw [← im]
    apply cuts_of_finite_selection_image dc disk F (cont.mono subset_union_right) G
    intro x hx
    obtain ⟨g,hg,eq⟩ := sel ⟨x,hx⟩
    exact ⟨g,hg,(fd ⟨x,hx⟩).trans eq⟩
  have compactP : IsCompact P := im ▸ dc.image_of_continuousOn (cont.mono subset_union_right)
  constructor
  · intro y hy
    obtain ⟨x,ex⟩ := f.surjective ⟨y,hy⟩
    have ev : (f x).val = y := congrArg Subtype.val ex
    by_cases bx : x.val ∈ frontier K
    · have eq : h x.val = y := (rim x bx).symm.trans ev
      obtain ⟨W,cw,near⟩ := image_cuts_near cc cp h (germ x.val ⟨x.2,bx⟩)
      rw [eq] at near
      exact ⟨W ∪ P,cw.union pc,near.mono (fun z hz => or_congr hz Iff.rfl)⟩
    · have hi : y ∈ h '' interior K := ev ▸ proper x bx
      have dis : Disjoint (h '' interior K) (h '' cap) := by
        apply disjoint_left.mpr
        rintro _ ⟨w,hw,rfl⟩ hc
        exact (h.injective.mem_set_image.mp hc).1.2 hw
      refine ⟨P,pc,?_⟩
      filter_upwards [(h.isOpenMap _ isOpen_interior).mem_nhds hi] with z hz
      exact or_iff_right (disjoint_left.mp dis hz)
  · rintro y ⟨hy,hn⟩
    obtain ⟨x,hx,rfl⟩ := hy.resolve_right hn
    have hpos : 0 < L x := lt_of_le_of_ne hx.2 (fun hz => hn (by
      have xd : x ∈ D := cut ▸ ⟨cmp.isClosed.frontier_subset hx.1,hz.symm⟩
      rw [← rim ⟨x,xd⟩ hx.1]
      exact (f _).2))
    have op : IsOpen (h '' (L ⁻¹' Ioi 0)) := h.isOpenMap _ (isOpen_Ioi.preimage L.continuous_of_finiteDimensional)
    filter_upwards [op.mem_nhds (mem_image_of_mem h hpos),compactP.isClosed.isOpen_compl.mem_nhds hn] with z hz hp
    rcases hz with ⟨w,hw,rfl⟩
    exact ⟨fun hz => image_mono inter_subset_left (hz.resolve_right hp),fun hz =>
      Or.inl (mem_image_of_mem h ⟨h.injective.mem_set_image.mp hz,(show 0 ≤ L w from le_of_lt hw)⟩)⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
