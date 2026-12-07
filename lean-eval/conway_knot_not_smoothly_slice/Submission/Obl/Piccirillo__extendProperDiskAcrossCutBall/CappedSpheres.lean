-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/CappedSpheres.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/CappedSpheres.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.CappedDisk

open Set Metric Topology Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- Capping a proper marked disk by the specified side of a convex body's
outer surface always gives a topological sphere. -/
theorem capped_surface_sphere {K D P : Set R3} (cmp : IsCompact K) (cv : Convex ℝ K)
    (L : R3 →ᵃ[ℝ] ℝ) (hop : IsOpenMap L) {c : R3} (hc : c ∈ interior K) (zero : L c = 0)
    (cut : D = K ∩ L ⁻¹' {0}) (h : R3 ≃ₜ R3) (f : D ≃ₜ P)
    (rim : ∀ x : D, x.val ∈ frontier K → (f x).val = h x.val)
    (proper : ∀ x : D, x.val ∉ frontier K → (f x).val ∈ h '' interior K) :
    Nonempty ((h '' (frontier K ∩ L ⁻¹' Ici 0) ∪ P : Set R3) ≃ₜ sphere (0:R3) 1) := by
  let A := K ∩ L ⁻¹' Ici 0
  obtain ⟨cc,cvA,ia,front⟩ := convex_cut_side cmp cv L hop hc zero
  change frontier A = _ at front
  rw [← cut] at front
  have cd : IsClosed D := cut ▸ cmp.isClosed.inter (isClosed_singleton.preimage L.continuous_of_finiteDimensional)
  obtain ⟨F,cont,inj,Fh,_,Fdisk⟩ := boundary_and_disk_map cd h f rim proper
  have sub : frontier A ⊆ frontier K ∪ D := front ▸ union_subset_union_left _ inter_subset_left
  have im : F '' frontier A = h '' (frontier K ∩ L ⁻¹' Ici 0) ∪ P := by
    rw [front,image_union,(Fh.mono inter_subset_left).image_eq,Fdisk]
  have bi : BijOn F (frontier A) (F '' frontier A) :=
    ⟨mapsTo_image F _,inj.mono sub,Subset.rfl⟩
  let : CompactSpace (frontier A) := isCompact_iff_compactSpace.mp
    (cc.of_isClosed_subset isClosed_frontier cc.isClosed.frontier_subset)
  let d := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bi.bijective)
    ((cont.mono sub).mapsToRestrict bi.mapsTo)
  obtain ⟨a,_,_,eq⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall cvA ia cc.isBounded
  exact ⟨(Homeomorph.setCongr im.symm).trans (d.symm.trans ((a.image (frontier A)).trans (Homeomorph.setCongr eq)))⟩

/-- The tetrahedron's two ordinary capped-sphere fillings alone give the full
relative disk extension. Each cap is supplied to the filling hypothesis with
its identification as a sphere. -/
theorem extend_midsection_of_cap_fillings (t : Fin 4 → R3) (ht : AffineIndependent ℝ t)
    {P : Set R3} (h : R3 ≃ₜ R3) (f : midsectionDisk t ≃ₜ P)
    (sub : midsectionDisk t ⊆ solid t)
    (rim : ∀ x : midsectionDisk t, x.val ∈ frontier (solid t) → (f x).val = h x.val)
    (proper : ∀ x : midsectionDisk t, x.val ∉ frontier (solid t) → (f x).val ∈ h '' interior (solid t))
    (fill : ∀ (L : R3 →ᵃ[ℝ] ℝ), IsOpenMap L →
      (∃ c ∈ interior (solid t), L c = 0) → midsectionDisk t = solid t ∩ L ⁻¹' {0} →
      let Z := h '' (frontier (solid t) ∩ L ⁻¹' Ici 0) ∪ P
      Nonempty (Z ≃ₜ sphere (0:R3) 1) →
      ∃ S : Set R3, Nonempty (closedBall (0:R3) 1 ≃ₜ S) ∧ frontier S = Z) :
    ∃ e : solid t ≃ₜ h '' solid t, (∀ x : solid t, x.val ∈ frontier (solid t) → (e x).val = h x.val) ∧
      ∀ (x : solid t) (hx : x.val ∈ midsectionDisk t), (e x).val = (f ⟨x.val,hx⟩).val := by
  obtain ⟨c,L,hop,hc,zero,mem⟩ := midsection_is_plane t ht
  have cmp : IsCompact (solid t) := (finite_range _).isCompact_convexHull ℝ
  have cv : Convex ℝ (solid t) := convex_convexHull ℝ _
  have cut : midsectionDisk t = solid t ∩ L ⁻¹' {0} :=
    Subset.antisymm (fun x hx => ⟨sub hx,(mem x (sub hx)).mp hx⟩) (fun x hx => (mem x hx.1).mpr hx.2)
  have cap (M : R3 →ᵃ[ℝ] ℝ) (hm : IsOpenMap M) (hz : M c = 0) (hd : midsectionDisk t = solid t ∩ M ⁻¹' {0}) :=
    fill M hm ⟨c,hc,hz⟩ hd (capped_surface_sphere cmp cv M hm hc hz hd h f rim proper)
  obtain ⟨S,s,sf⟩ := cap L hop zero cut
  have hn : (-L) ⁻¹' Ici 0 = L ⁻¹' Iic 0 := by ext x; simp
  have hz : (-L) ⁻¹' {0} = L ⁻¹' {0} := by ext x; simp
  obtain ⟨T,u,tf⟩ := cap (-L) ((Homeomorph.neg ℝ).isOpenMap.comp hop) (by simpa using zero) (hz.symm ▸ cut)
  rw [hn] at tf
  exact install_from_capped_cells cmp cv L hop hc zero cut h f rim proper s u sf tf

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
