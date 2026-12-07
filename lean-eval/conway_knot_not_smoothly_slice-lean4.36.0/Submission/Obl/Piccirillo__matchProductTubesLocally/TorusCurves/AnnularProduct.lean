-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/AnnularProduct.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.JordanPartner
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.DiskExterior
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.CrosscutCells
import Submission.Lib.TorusRegions

/-! Translate planar Jordan annuli into marked boundary products of meridian disks. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Metric Topology Function Bornology Submission.Lib.SquareTubeGeometry Submission.Lib.TorusRegions

/-- A compact parametrized annulus matching both boundary carriers supplies a boundary product. -/
theorem boundary_product_of_annulus {X K : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace K] [CompactSpace K] {P N : Set X} (f : C(K × unitInterval,X))
    (fi : Injective f) (fr : range f = N \ interior P)
    (f0 : range (fun x => f (x,0)) = frontier P) (f1 : range (fun x => f (x,1)) = frontier N) :
    HasBoundaryProduct P N := by
  let s : C(K,X) := ⟨fun x => f (x,0), f.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have si : Injective s := fun _ _ h => congrArg Prod.fst (fi h)
  let u := (s.continuous.isClosedEmbedding si).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr f0)
  let v := (f.continuous.isClosedEmbedding fi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr fr)
  let H := (((Homeomorph.refl unitInterval).prodCongr u.symm).trans
    (Homeomorph.prodComm unitInterval K)).trans v
  have lev (t : unitInterval) : range (fun z : frontier P => (H (t,z)).val) = range (fun x => f (x,t)) := by
    change range ((fun x => f (x,t)) ∘ u.symm) = _
    rw [range_comp,u.symm.surjective.range_eq,image_univ]
  exact ⟨H,(lev 0).trans f0,(lev 1).trans f1⟩

private abbrev Euclid := _root_.Schoenflies.Plane

/-- For a compact plane region with connected exterior, its interior is exactly
the union of the bounded components of the complement of the frontier. -/
theorem inside_compact_region {D : Set Euclid} (hc : IsCompact D) (he : IsPreconnected Dᶜ) :
    Planar.Schoenflies.inside (frontier D) = interior D := by
  have closed := hc.isClosed
  have ho : Dᶜ ⊆ (frontier D)ᶜ := fun _ h hf => h (closed.frontier_subset hf)
  have unbounded : ¬ IsBounded Dᶜ := fun h => NormedSpace.unbounded_univ ℝ Euclid
    (union_compl_self D ▸ hc.isBounded.union h)
  ext x
  constructor
  · rintro ⟨hn,hb⟩
    by_contra hi
    have out : x ∈ Dᶜ := fun h => hn ⟨subset_closure h,hi⟩
    exact unbounded (hb.subset (he.subset_connectedComponentIn out ho))
  · intro hi
    have hnf : x ∉ frontier D := fun h => h.2 hi
    refine ⟨hnf,hc.isBounded.subset ?_⟩
    let K := connectedComponentIn (frontier D)ᶜ x
    have parts : K ⊆ interior D ∨ K ⊆ interior Dᶜ := by
      apply isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior isOpen_interior
        (disjoint_left.mpr (fun _ a b => (interior_subset (s := Dᶜ) b) (interior_subset a)))
      rw [← compl_frontier_eq_union_interior]
      exact connectedComponentIn_subset _ _
    exact (parts.resolve_right (fun h =>
      (interior_subset (s := Dᶜ) (h (mem_connectedComponentIn hnf))) (interior_subset hi))).trans interior_subset

/-- The standard Euclidean coordinates carry a closed square disk with arbitrary
ambient parametrization to the filled Jordan region of its rim. -/
theorem planar_disk_sides (p : Plane ≃ₜ Euclid) :
    let D := p '' closedBall 0 1
    _root_.Schoenflies.IsJordanCurve (frontier D) ∧
      Planar.Schoenflies.inside (frontier D) = interior D ∧
      frontier D ∪ Planar.Schoenflies.inside (frontier D) = D := by
  let D := p '' closedBall (0:Plane) 1
  have hc : IsCompact D := (isCompact_closedBall _ _).image p.continuous
  let f := (p : C(Plane,Euclid)).comp (ContinuousMap.subtypeVal (sphere 0 1))
  have rim : frontier D = range f := by
    rw [show D = p '' closedBall 0 1 from rfl,←p.image_frontier,frontier_closedBall _ one_ne_zero]
    exact (image_eq_range p (sphere 0 1))
  have he : IsPreconnected Dᶜ := preconnected_disk_exterior (p : C(Plane,Euclid)) p.isOpenMap
    (fun x => ⟨univ,isOpen_univ,mem_univ x,p.injective.injOn⟩) p.injective.injOn
  have hs := inside_compact_region hc he
  refine ⟨rim.symm ▸ jordanCurve_range f (p.injective.comp Subtype.val_injective),hs,?_⟩
  rw [hs,union_comm,← closure_eq_interior_union_frontier,hc.isClosed.closure_eq]

/-- A planar annulus theorem for nested Jordan curves recognizes the shell
between images of marked disks in the square-plane coordinates. -/
theorem product_of_nested_planar_disks
    (annulus : ∀ {J K : Set Euclid}, _root_.Schoenflies.IsJordanCurve J →
      _root_.Schoenflies.IsJordanCurve K →
      J ∪ Planar.Schoenflies.inside J ⊆ Planar.Schoenflies.inside K →
      ∃ f : C(Circle × unitInterval,Euclid), Injective f ∧
        range f = (K ∪ Planar.Schoenflies.inside K) \ Planar.Schoenflies.inside J ∧
        range (fun z => f (z,0)) = J ∧ range (fun z => f (z,1)) = K)
    (p n : Plane ≃ₜ Plane)
    (h : p '' closedBall 0 1 ⊆ interior (n '' closedBall 0 1)) :
    HasBoundaryProduct (p '' closedBall 0 1) (n '' closedBall 0 1) := by
  let u := polygonCoordinates.toHomeomorph
  let P := p '' closedBall (0:Plane) 1
  let N := n '' closedBall (0:Plane) 1
  have sides (e : Plane ≃ₜ Plane) :
      let D := u '' (e '' closedBall 0 1)
      _root_.Schoenflies.IsJordanCurve (frontier D) ∧
        Planar.Schoenflies.inside (frontier D) = interior D ∧
        frontier D ∪ Planar.Schoenflies.inside (frontier D) = D := by
    dsimp only
    rw [image_image]
    exact planar_disk_sides (e.trans u)
  obtain ⟨pj,pi,pr⟩ := sides p
  obtain ⟨nj,ni,nr⟩ := sides n
  have sub : u '' P ⊆ interior (u '' N) := u.image_interior N ▸ image_mono h
  obtain ⟨f,fi,fr,f0,f1⟩ := annulus pj nj (pr.symm ▸ ni.symm ▸ sub)
  apply boundary_product_of_annulus ((u.symm : C(Euclid,Plane)).comp f) (u.symm.injective.comp fi)
  · change range (u.symm ∘ f) = _
    rw [range_comp,fr,nr,pi,← u.image_interior,image_sdiff u.symm.injective]
    simp [image_image]
  · change range (u.symm ∘ (fun z => f (z,0))) = _
    rw [range_comp,f0,←u.image_frontier]
    simp [image_image]
  · change range (u.symm ∘ (fun z => f (z,1))) = _
    rw [range_comp,f1,←u.image_frontier]
    simp [image_image]

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
