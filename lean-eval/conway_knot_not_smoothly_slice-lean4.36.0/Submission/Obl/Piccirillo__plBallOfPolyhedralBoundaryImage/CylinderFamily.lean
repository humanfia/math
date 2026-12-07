-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CylinderFamily.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CappedCylinder

open Set Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism

private theorem connected_closed_cover {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (A : ι → Set X) (hc : ∀ i, IsClosed (A i)) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    {S : Set X} (hs : IsConnected S) (cov : S ⊆ ⋃ i, A i) : ∃ i, S ⊆ A i := by
  classical
  obtain ⟨x,hx⟩ := hs.nonempty
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hx)
  let V := ⋃ j ∈ {j | j ≠ i}, A j
  have hv : IsClosed V := (Set.toFinite {j | j ≠ i}).isClosed_biUnion (fun j _ => hc j)
  have hdis : Disjoint (A i) V := disjoint_left.mpr (fun y hy hz => by
    obtain ⟨j,hj,hk⟩ := mem_iUnion₂.mp hz
    exact disjoint_left.mp (hd hj.symm) hy hk)
  have hcov (y) (hy : y ∈ S) : y ∈ A i ∨ y ∈ V := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cov hy)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,he,hj⟩)
  have he : S ∩ (A i ∩ V) = ∅ := by rw [hdis.inter_eq,inter_empty]
  have hsub := isPreconnected_iff_subset_of_disjoint_closed.mp hs.isPreconnected
    _ _ (hc i) hv hcov he
  exact ⟨i,hsub.resolve_right (fun hiV => disjoint_left.mp hdis hi (hiV hx))⟩

private theorem caps_open {S : Set Space} [ChartedSpace Plane S] (J : Moise.PolygonalCircle)
    (t : ℝ) (hc : J.closedRegion ×ˢ ({t} : Set ℝ) ⊆ S) :
    IsOpen (Subtype.val ⁻¹' (J.interiorRegion ×ˢ ({t} : Set ℝ)) : Set S) := by
  let f (x : J.interiorRegion) : S := ⟨(x.val,t),hc ⟨subset_closure x.2,rfl⟩⟩
  have hf : Continuous f := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hi : Function.Injective f := fun x y he => Subtype.ext (congrArg (fun p : S => p.val.1) he)
  have he : range f = (Subtype.val ⁻¹' (J.interiorRegion ×ˢ ({t} : Set ℝ)) : Set S) := by
    ext y
    exact ⟨fun ⟨x,he⟩ => he ▸ ⟨x.2,rfl⟩,fun hy => ⟨⟨y.val.1,hy.1⟩,Subtype.ext (Prod.ext rfl hy.2.symm)⟩⟩
  exact he ▸ open_range_disk J.isOpen_interiorRegion f hf hi

/-- A connected compact surface cut from finitely many disjoint polygonal
cylinders and capped at distinct levels is the boundary of one closed prism.
Caps may enclose the projections of other cylinders. -/
theorem capped_cylinder_family {ι κ : Type*} [Finite ι] [Finite κ]
    {S : Set Space} [ChartedSpace Plane S] (hc : IsCompact S) (hs : IsConnected S)
    (J : ι → Moise.PolygonalCircle) (hd : Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier))
    (owner : κ → ι) (height : κ → ℝ) (ht : Function.Injective height)
    (caps : ∀ k, (J (owner k)).closedRegion ×ˢ ({height k} : Set ℝ) ⊆ S)
    (cover : ∀ x ∈ S, (∃ i, x.1 ∈ (J i).carrier) ∨
      ∃ k, x.1 ∈ (J (owner k)).closedRegion ∧ x.2 = height k) :
    ∃ i a b, a < b ∧ frontier ((J i).closedRegion ×ˢ Icc a b) = S := by
  classical
  let _ := Fintype.ofFinite κ
  let disk (k : κ) := (J (owner k)).closedRegion ×ˢ ({height k} : Set ℝ)
  let O (k : κ) := (J (owner k)).interiorRegion ×ˢ ({height k} : Set ℝ)
  let R := S \ ⋃ k, O k
  have hro : IsOpen (Subtype.val ⁻¹' (⋃ k, O k) : Set S) := by
    rw [preimage_iUnion]
    exact isOpen_iUnion (fun k => caps_open _ _ (caps k))
  have hrc : IsClosed R := by
    let _ := isCompact_iff_compactSpace.mp hc
    have hR : Subtype.val '' (Subtype.val ⁻¹' (⋃ k, O k) : Set S)ᶜ = R := by
      ext x
      exact ⟨fun ⟨z,hz,he⟩ => he ▸ ⟨z.2,hz⟩,fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩
    exact (hR ▸ hro.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  let piece (i : ι) := (R ∩ Prod.fst ⁻¹' (J i).carrier) ∪ ⋃ k ∈ {j | owner j = i}, disk k
  have hpc (i) : IsClosed (piece i) := (hrc.inter ((J i).isClosed_carrier.preimage continuous_fst)).union
    ((Set.toFinite {k | owner k = i}).isClosed_biUnion (fun k _ => (J _).isCompact_closedRegion.isClosed.prod isClosed_singleton))
  have rim {x : Space} {k : κ} (hx : x ∈ R) (hk : x ∈ disk k) : x.1 ∈ (J (owner k)).carrier :=
    ((J (owner k)).closedRegion_eq_union.subset hk.1).resolve_left
      (fun h => hx.2 (mem_iUnion.mpr ⟨k,⟨h,hk.2⟩⟩))
  have hpd : Pairwise (fun i j => Disjoint (piece i) (piece j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact disjoint_left.mp (hd hij) hi.2 hj.2
    · obtain ⟨k,hk,hh⟩ := mem_iUnion₂.mp hj
      exact disjoint_left.mp (hd hij) hi.2 ((show owner k = j from hk) ▸ rim hi.1 hh)
    · obtain ⟨k,hk,hh⟩ := mem_iUnion₂.mp hi
      exact disjoint_left.mp (hd hij) ((show owner k = i from hk) ▸ rim hj.1 hh) hj.2
    · obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp hi
      obtain ⟨l,hl,hl'⟩ := mem_iUnion₂.mp hj
      have eq := ht ((show x.2 = height k from hk'.2).symm.trans hl'.2)
      exact hij ((show owner k = i from hk).symm.trans ((congrArg owner eq).trans hl))
  have all : S ⊆ ⋃ i, piece i := by
    intro x hx
    by_cases ho : x ∈ ⋃ k, O k
    · obtain ⟨k,hk⟩ := mem_iUnion.mp ho
      exact mem_iUnion.mpr ⟨owner k,Or.inr (mem_iUnion₂.mpr ⟨k,rfl,⟨subset_closure hk.1,hk.2⟩⟩)⟩
    · have hr : x ∈ R := ⟨hx,ho⟩
      rcases cover x hx with ⟨i,hi⟩|⟨k,hk⟩
      · exact mem_iUnion.mpr ⟨i,Or.inl ⟨hr,hi⟩⟩
      · exact mem_iUnion.mpr ⟨owner k,Or.inl ⟨hr,rim hr hk⟩⟩
  obtain ⟨i,hi⟩ := connected_closed_cover piece hpc hpd hs all
  let H := (Finset.univ.filter (fun k => owner k = i)).image height
  have hH {v : ℝ} : v ∈ H ↔ ∃ k, owner k = i ∧ height k = v := by simp [H]
  have side (x) (hx : x ∈ S) (hn : x.2 ∉ H) : x.1 ∈ (J i).carrier := by
    rcases hi hx with h|h
    · exact h.2
    · obtain ⟨k,hk,hh⟩ := mem_iUnion₂.mp h
      exact (hn (hH.mpr ⟨k,hk,(show x.2 = height k from hh.2).symm⟩)).elim
  have cap (v) (hv : v ∈ H) : (J i).closedRegion ×ˢ ({v} : Set ℝ) ⊆ S := by
    obtain ⟨k,hk,rfl⟩ := hH.mp hv
    exact hk ▸ caps k
  obtain ⟨a,_,b,_,hab,he⟩ := capped_cylinder hc hs H (J i) side cap
  exact ⟨i,a,b,hab,he⟩

/-- A marked sphere carried by a straightened regular band with finitely many
surviving horizontal caps bounds an embedded PL ball in the original space. -/
theorem bounds_capped_cylinders {ι κ : Type*} [Finite ι] [Finite κ]
    {S : Set Space} (b : AffineBasis (Fin 4) ℝ R3)
    (m : frontier (Submission.Lib.PolyhedralPairs.solid b) ≃ₜ S)
    (g : Space ≃ₜ R3) (hg : Formulas g) (J : ι → Moise.PolygonalCircle)
    (hd : Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier))
    (owner : κ → ι) (height : κ → ℝ) (ht : Function.Injective height)
    (caps : ∀ k, (J (owner k)).closedRegion ×ˢ ({height k} : Set ℝ) ⊆ S)
    (cover : ∀ x ∈ S, (∃ i, x.1 ∈ (J i).carrier) ∨
      ∃ k, x.1 ∈ (J (owner k)).closedRegion ∧ x.2 = height k) :
    BoundsPLBall (g '' S) := by
  let T := Submission.Lib.PolyhedralPairs.solid b
  have hT : IsCompact T := (finite_range b).isCompact_convexHull ℝ
  have hF := hT.of_isClosed_subset isClosed_frontier hT.isClosed.frontier_subset
  let _ := isCompact_iff_compactSpace.mp hF
  obtain ⟨e,_,_,him⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (range b)) ⟨_,b.centroid_mem_interior_convexHull⟩ hT.isBounded
  have hsp : IsConnected (Metric.sphere (0:R3) 1) :=
    isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [R3])) _ zero_le_one
  have hc : IsConnected (frontier T) := e.isConnected_image.mp (him.symm ▸ hsp)
  let _ := isConnected_iff_connectedSpace.mp hc
  have hS := isConnected_iff_connectedSpace.mpr (m.surjective.connectedSpace m.continuous)
  let _ := (charted_tetrahedron_boundary b).some
  let _ : ChartedSpace Plane S := m.chartedSpace
  obtain ⟨i,a,c,hac,he⟩ := capped_cylinder_family (isCompact_iff_compactSpace.mpr m.compactSpace)
    hS J hd owner height ht caps cover
  exact he ▸ polygon_prism_bounds (J i) hac g hg

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
