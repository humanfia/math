-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CylinderFrontierSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnulusFrontierSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCoreBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCircleLevels.lean, DifferentialGeometry/Topology/PiecewiseLinear/NeighborhoodSolidTorus.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34NestedPiercingRegularNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34NestedPiercingSubdivision.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SmallRegularNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SmallSolidTorus.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedNestedAnnuli.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Submission.DG.Topology.Connected.Frontier
import Submission.DG.Topology.PiecewiseLinear.AnnulusOnPolyhedralCylinder
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodManifold
import Submission.DG.Topology.PiecewiseLinear.SubcomplexNhdsWithin
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodPolygon
import Submission.DG.Topology.PiecewiseLinear.CircleHomotopy
import Submission.DG.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
import Submission.DG.Topology.PiecewiseLinear.SurfaceCircleBicollar
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Submission.DG.Topology.PiecewiseLinear.SolidTorusProduct
import Submission.DG.Topology.PiecewiseLinear.NeighborhoodCycle
import Submission.DG.Topology.PiecewiseLinear.DiskBallNeighborhoodImage
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodRestriction
import Submission.DG.Topology.PiecewiseLinear.PieceRestrict
import Submission.DG.Topology.PiecewiseLinear.RelativeSubdivision
import Submission.DG.Topology.PiecewiseLinear.SubdivisionSubordinateToCover
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodSurgery
import Submission.DG.Topology.PiecewiseLinear.IsAnnulusOnCompact

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CylinderFrontierSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

private theorem isConnected_cylinder_interval_image
    {Y X : Type*} [TopologicalSpace Y] [ConnectedSpace Y] [TopologicalSpace X]
    {f : Y × Icc (0 : ℝ) 1 → X} (hf : Continuous f) {I : Set ℝ}
    (hI : IsConnected I) (hI01 : I ⊆ Icc (0 : ℝ) 1) :
    IsConnected (f '' {p | (p.2 : ℝ) ∈ I}) := by
  have : ConnectedSpace I := isConnected_iff_connectedSpace.mp hI
  let g : Y × I → X := fun p => f (p.1, ⟨p.2, hI01 p.2.2⟩)
  have hg : Continuous g := by fun_prop
  have he : range g = f '' {p | (p.2 : ℝ) ∈ I} := by
    apply Subset.antisymm
    · rintro x ⟨p, rfl⟩
      exact ⟨(p.1, ⟨p.2, hI01 p.2.2⟩), p.2.2, rfl⟩
    · rintro x ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
  exact he ▸ isConnected_range hg

theorem continuous_cylinder_frontier_sides
    {Y X : Type*} [TopologicalSpace Y] [ConnectedSpace Y] [TopologicalSpace X]
    {f : Y × Icc (0 : ℝ) 1 → X} (hf : Continuous f) {D : Set X} (hD : IsClosed D)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hfront : ∀ p, f p ∈ frontier D ↔ (p.2 : ℝ) = t)
    (hin : ∃ p, f p ∈ interior D) (hout : ∃ p, f p ∉ D) :
    ((∀ p, f p ∈ interior D ↔ (p.2 : ℝ) < t) ∧
      (∀ p, f p ∈ D ↔ (p.2 : ℝ) ≤ t)) ∨
    ((∀ p, f p ∈ interior D ↔ t < (p.2 : ℝ)) ∧
      ∀ p, f p ∈ D ↔ t ≤ (p.2 : ℝ)) := by
  let L := f '' {p | (p.2 : ℝ) < t}
  let R := f '' {p | t < (p.2 : ℝ)}
  have hL : IsConnected L := by
    change IsConnected (f '' {p | (p.2 : ℝ) < t})
    convert isConnected_cylinder_interval_image hf (isConnected_Ico ht.1)
      (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2.le)) using 1
    congr 1
    ext p
    exact ⟨fun hp => ⟨p.2.2.1, hp⟩, fun hp => hp.2⟩
  have hR : IsConnected R := by
    change IsConnected (f '' {p | t < (p.2 : ℝ)})
    convert isConnected_cylinder_interval_image hf (isConnected_Ioc ht.2)
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1.le le_rfl)) using 1
    congr 1
    ext p
    exact ⟨fun hp => ⟨hp, p.2.2.2⟩, fun hp => hp.1⟩
  have hLf : Disjoint L (frontier D) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ hpf
    exact hp.ne ((hfront p).mp hpf)
  have hRf : Disjoint R (frontier D) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ hpf
    exact hp.ne' ((hfront p).mp hpf)
  have hside (B : Set X) (hB : IsPreconnected B) (hBf : Disjoint B (frontier D)) :
      B ⊆ interior D ∨ B ⊆ Dᶜ := by
    by_cases hmeet : (B ∩ interior D).Nonempty
    · exact Or.inl (subset_interior_of_isPreconnected_of_disjoint_frontier hB hBf hmeet)
    · right
      intro x hxB hxD
      apply disjoint_left.mp hBf hxB
      rw [hD.frontier_eq]
      exact ⟨hxD, fun hxI => hmeet ⟨x, hxB, hxI⟩⟩
  have hlower (hLI : L ⊆ interior D) (hRO : R ⊆ Dᶜ) (p) :
      (f p ∈ interior D ↔ (p.2 : ℝ) < t) ∧ (f p ∈ D ↔ (p.2 : ℝ) ≤ t) := by
    rcases lt_trichotomy (p.2 : ℝ) t with hp | hp | hp
    · have hi := hLI ⟨p, hp, rfl⟩
      exact ⟨iff_of_true hi hp, iff_of_true (interior_subset hi) hp.le⟩
    · have hb := (hfront p).mpr hp
      exact ⟨iff_of_false hb.2 (not_lt.mpr hp.ge), iff_of_true (hD.frontier_subset hb) hp.le⟩
    · have ho := hRO ⟨p, hp, rfl⟩
      exact ⟨iff_of_false (fun hi => ho (interior_subset hi)) (not_lt.mpr hp.le),
        iff_of_false ho (not_le.mpr hp)⟩
  have hupper (hLO : L ⊆ Dᶜ) (hRI : R ⊆ interior D) (p) :
      (f p ∈ interior D ↔ t < (p.2 : ℝ)) ∧ (f p ∈ D ↔ t ≤ (p.2 : ℝ)) := by
    rcases lt_trichotomy (p.2 : ℝ) t with hp | hp | hp
    · have ho := hLO ⟨p, hp, rfl⟩
      exact ⟨iff_of_false (fun hi => ho (interior_subset hi)) (not_lt.mpr hp.le),
        iff_of_false ho (not_le.mpr hp)⟩
    · have hb := (hfront p).mpr hp
      exact ⟨iff_of_false hb.2 (not_lt.mpr hp.le), iff_of_true (hD.frontier_subset hb) hp.ge⟩
    · have hi := hRI ⟨p, hp, rfl⟩
      exact ⟨iff_of_true hi hp, iff_of_true (interior_subset hi) hp.le⟩
  rcases hside L hL.isPreconnected hLf with hLI | hLO <;>
    rcases hside R hR.isPreconnected hRf with hRI | hRO
  · obtain ⟨p, hp⟩ := hout
    apply False.elim
    apply hp
    rcases lt_trichotomy (p.2 : ℝ) t with hl | he | hr
    · exact interior_subset (hLI ⟨p, hl, rfl⟩)
    · exact hD.frontier_subset ((hfront p).mpr he)
    · exact interior_subset (hRI ⟨p, hr, rfl⟩)
  · exact Or.inl ⟨fun p => (hlower hLI hRO p).1, fun p => (hlower hLI hRO p).2⟩
  · exact Or.inr ⟨fun p => (hupper hLO hRI p).1, fun p => (hupper hLO hRI p).2⟩
  · obtain ⟨p, hp⟩ := hin
    apply False.elim
    rcases lt_trichotomy (p.2 : ℝ) t with hl | he | hr
    · exact hLO ⟨p, hl, rfl⟩ (interior_subset hp)
    · exact ((hfront p).mpr he).2 hp
    · exact hRO ⟨p, hr, rfl⟩ (interior_subset hp)

theorem isConnected_range_inter_and_sdiff_of_frontier_level
    {Y X : Type*} [TopologicalSpace Y] [ConnectedSpace Y] [TopologicalSpace X]
    {f : Y × Icc (0 : ℝ) 1 → X} (hf : Continuous f) {D : Set X} (hD : IsClosed D)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hfront : ∀ p, f p ∈ frontier D ↔ (p.2 : ℝ) = t)
    (hin : ∃ p, f p ∈ interior D) (hout : ∃ p, f p ∉ D) :
    IsConnected (range f ∩ D) ∧ IsConnected (range f \ D) := by
  have he (Q : Set X) (I : Set ℝ) (hQI : ∀ p, f p ∈ Q ↔ (p.2 : ℝ) ∈ I) :
      range f ∩ Q = f '' {p | (p.2 : ℝ) ∈ I} := by
    apply Subset.antisymm
    · rintro x ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (hQI p).mp hp, rfl⟩
    · rintro x ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, (hQI p).mpr hp⟩
  rcases continuous_cylinder_frontier_sides hf hD ht hfront hin hout with ⟨-, hlow⟩ | ⟨-, hupp⟩
  · have hDI (p) : f p ∈ D ↔ (p.2 : ℝ) ∈ Icc (0 : ℝ) t := by
      rw [hlow p, mem_Icc, and_iff_right p.2.2.1]
    have hDO (p) : f p ∈ Dᶜ ↔ (p.2 : ℝ) ∈ Ioc t 1 := by
      rw [mem_compl_iff, hlow p, not_le, mem_Ioc, and_iff_left p.2.2.2]
    change IsConnected (range f ∩ D) ∧ IsConnected (range f ∩ Dᶜ)
    rw [he D _ hDI, he Dᶜ _ hDO]
    exact ⟨isConnected_cylinder_interval_image hf (isConnected_Icc ht.1.le)
      (Icc_subset_Icc le_rfl ht.2.le),
      isConnected_cylinder_interval_image hf (isConnected_Ioc ht.2)
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1.le le_rfl))⟩
  · have hDI (p) : f p ∈ D ↔ (p.2 : ℝ) ∈ Icc t (1 : ℝ) := by
      rw [hupp p, mem_Icc, and_iff_left p.2.2.2]
    have hDO (p) : f p ∈ Dᶜ ↔ (p.2 : ℝ) ∈ Ico 0 t := by
      rw [mem_compl_iff, hupp p, not_le, mem_Ico, and_iff_right p.2.2.1]
    change IsConnected (range f ∩ D) ∧ IsConnected (range f ∩ Dᶜ)
    rw [he D _ hDI, he Dᶜ _ hDO]
    exact ⟨isConnected_cylinder_interval_image hf (isConnected_Icc ht.2.le)
      (Icc_subset_Icc ht.1.le le_rfl),
      isConnected_cylinder_interval_image hf (isConnected_Ico ht.1)
        (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2.le))⟩

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CylinderFrontierSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnulusFrontierSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isAnnulusOn_with_frontier_sides
    {X : Type*} [TopologicalSpace X] {A D : Set X} (hD : IsClosed D)
    (φ : (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ≃ₜ A) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hfront : A ∩ frontier D = Subtype.val '' (φ '' {p | p.1.2 = t}))
    (hin : (A ∩ interior D).Nonempty) (hout : (A \ D).Nonempty) :
    ∃ A₀ A₁ : Set X, IsAnnulusOn A A₀ A₁ ∧ A₀ ⊆ interior D ∧ A₁ ∩ D = ∅ ∧
      IsConnected (A ∩ D) ∧ IsConnected (A \ D) := by
  have : ConnectedSpace (stdSimplexBoundary 2) :=
    isConnected_iff_connectedSpace.mp (isConnected_stdSimplexBoundary 0)
  let e := (Homeomorph.Set.prod (stdSimplexBoundary 2) (Icc (0 : ℝ) 1)).symm
  let θ := e.trans φ
  let f : stdSimplexBoundary 2 × Icc (0 : ℝ) 1 → X := fun p => θ p
  have hf : Continuous f := continuous_subtype_val.comp θ.continuous
  have hrange : range f = A := by
    apply Subset.antisymm
    · rintro x ⟨p, rfl⟩
      exact (θ p).2
    · intro x hx
      exact ⟨θ.symm ⟨x, hx⟩, congrArg Subtype.val (θ.apply_symm_apply ⟨x, hx⟩)⟩
  have hfFront (p) : f p ∈ frontier D ↔ (p.2 : ℝ) = t := by
    constructor
    · intro hp
      obtain ⟨y, ⟨q, hq, rfl⟩, hqp⟩ := hfront.subset ⟨(θ p).2, hp⟩
      have heq : q = e p := φ.injective (Subtype.ext hqp)
      rw [heq] at hq
      exact hq
    · intro hp
      exact (hfront.symm.subset ⟨φ (e p), ⟨e p, hp, rfl⟩, rfl⟩).2
  have hfi : ∃ p, f p ∈ interior D := by
    obtain ⟨x, hxA, hxD⟩ := hin
    obtain ⟨p, rfl⟩ := hrange.symm.subset hxA
    exact ⟨p, hxD⟩
  have hfo : ∃ p, f p ∉ D := by
    obtain ⟨x, hxA, hxD⟩ := hout
    obtain ⟨p, rfl⟩ := hrange.symm.subset hxA
    exact ⟨p, hxD⟩
  have hconn := isConnected_range_inter_and_sdiff_of_frontier_level hf hD ht hfFront hfi hfo
  rw [hrange] at hconn
  let A₀ := Subtype.val '' (φ '' {p | p.1.2 = 0})
  let A₁ := Subtype.val '' (φ '' {p | p.1.2 = 1})
  have hA : IsAnnulusOn A A₀ A₁ := isAnnulusOn_of_homeomorph_stdSimplexBoundary_prod φ
  have hval (q : stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) : f (e.symm q) = (φ q : X) :=
    congrArg (fun z => (φ z : X)) (e.apply_symm_apply q)
  rcases continuous_cylinder_frontier_sides hf hD ht hfFront hfi hfo with
    ⟨hlow, hlowD⟩ | ⟨hupp, huppD⟩
  · refine ⟨A₀, A₁, hA, ?_, ?_, hconn⟩
    · rintro x ⟨y, ⟨q, hq, rfl⟩, rfl⟩
      rw [← hval q, hlow]
      change q.1.2 < t
      rw [hq]
      exact ht.1
    · apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨y, ⟨q, hq, rfl⟩, rfl⟩, hxD⟩
      rw [← hval q, hlowD] at hxD
      change q.1.2 ≤ t at hxD
      rw [hq] at hxD
      exact ht.2.not_ge hxD
  · refine ⟨A₁, A₀, hA.symm, ?_, ?_, hconn⟩
    · rintro x ⟨y, ⟨q, hq, rfl⟩, rfl⟩
      rw [← hval q, hupp]
      change t < q.1.2
      rw [hq]
      exact ht.2
    · apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨y, ⟨q, hq, rfl⟩, rfl⟩, hxD⟩
      rw [← hval q, huppD] at hxD
      change t ≤ q.1.2 at hxD
      rw [hq] at hxD
      exact ht.1.not_ge hxD

theorem exists_isAnnulusOn_of_crossing_trace
    {X : Type*} [TopologicalSpace X] {C D F V : Set X} (hD : IsClosed D)
    (hC : C.Nonempty) (hCV : C ⊆ interior V) (hfront : F ∩ frontier D = C)
    (hin : C ⊆ closure (F ∩ interior D)) (hout : C ⊆ closure (F \ D))
    (φ : (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ≃ₜ ↥(V ∩ F))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hlevel : Subtype.val '' (φ '' {p | p.1.2 = t}) = C) :
    ∃ A₀ A₁ : Set X, IsAnnulusOn (V ∩ F) A₀ A₁ ∧
      C ⊆ (V ∩ F) \ (A₀ ∪ A₁) ∧ A₀ ⊆ interior D ∧ A₁ ∩ D = ∅ ∧
      IsConnected ((V ∩ F) ∩ D) ∧ IsConnected ((V ∩ F) \ D) := by
  obtain ⟨x, hx⟩ := hC
  have htrace : (V ∩ F) ∩ frontier D = Subtype.val '' (φ '' {p | p.1.2 = t}) := by
    rw [hlevel, inter_assoc, hfront]
    exact inter_eq_right.mpr (hCV.trans interior_subset)
  have hti : ((V ∩ F) ∩ interior D).Nonempty := by
    obtain ⟨y, hyV, hyF, hyD⟩ :=
      mem_closure_iff.mp (hin hx) (interior V) isOpen_interior (hCV hx)
    exact ⟨y, ⟨interior_subset hyV, hyF⟩, hyD⟩
  have hto : ((V ∩ F) \ D).Nonempty := by
    obtain ⟨y, hyV, hyF, hyD⟩ :=
      mem_closure_iff.mp (hout hx) (interior V) isOpen_interior (hCV hx)
    exact ⟨y, ⟨interior_subset hyV, hyF⟩, hyD⟩
  obtain ⟨A₀, A₁, hA, hA₀, hA₁, hconn⟩ :=
    exists_isAnnulusOn_with_frontier_sides hD φ ht htrace hti hto
  refine ⟨A₀, A₁, hA, ?_, hA₀, hA₁, hconn⟩
  intro y hy
  have hyF := hfront.symm.subset hy
  refine ⟨⟨interior_subset (hCV hy), hyF.1⟩, ?_⟩
  rintro (hy₀ | hy₁)
  · exact hyF.2.2 (hA₀ hy₀)
  · exact notMem_empty y (hA₁.subset ⟨hy₁, hD.frontier_subset hyF.2⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnulusFrontierSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCoreBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCombinatorialManifold.disjoint_derivedNeighborhood_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold (n + 1) K) (hLK : L.faces ⊆ K.faces) :
    Disjoint L.space (boundaryComplex (n + 1) (derivedNeighborhood K L)).space := by
  classical
  have : Finite (derivedNeighborhood K L).faces :=
    (derivedNeighborhood_faces_finite K L).to_subtype
  apply disjoint_left.mpr
  intro x hxL hxB
  have hnhds := derivedNeighborhood_mem_nhdsWithin hLK hxL
  have hxN : x ∈ (derivedNeighborhood K L).space :=
    mem_of_mem_nhdsWithin (space_mono_of_faces_subset hLK hxL) hnhds
  have hx := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K
    (derivedNeighborhood K L) hK.isCombinatorialManifoldWithBoundary
    (hK.isCombinatorialManifoldWithBoundary.derivedNeighborhood L)
    (derivedNeighborhood_space_subset K L) hxN hnhds).mp hxB
  rw [Geometry.SimplicialComplex.space, hK.boundaryComplex_faces_eq_empty K] at hx
  simp at hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCoreBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCircleLevels.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem carriesFundamentalGroupOnto_derivedNeighborhood
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] (hLK : L.faces ⊆ K.faces) :
    CarriesFundamentalGroupOnto L.space (derivedNeighborhood K L).space := by
  classical
  have hsub := subcomplex_space_subset_derivedNeighborhood hLK
  let H := derivedNeighborhoodHomotopyEquiv hLK
  let r := derivedNeighborhoodStrongDeformationRetract hLK
  refine ⟨hsub, fun hsub b => ?_⟩
  apply (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse H
    (⟨inclusion hsub, continuous_inclusion hsub⟩ :
      C(L.space, (derivedNeighborhood K L).space)) ?_ b).2
  intro x
  apply Subtype.ext
  change ((r.retraction (inclusion hsub x) : (derivedNeighborhood K L).space) : E) = (x : E)
  exact congrArg Subtype.val (r.retraction_eq (x := inclusion hsub x) x.2)

open Classical in
theorem IsPLSphere.not_isPLBall_between_derivedNeighborhood
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] (hLK : L.faces ⊆ K.faces)
    (hL : IsPLSphere 1 L.space) {D : Set E} {n : ℕ}
    (hD : IsPLBall n D) (hLD : L.space ⊆ D)
    (hDN : D ⊆ (derivedNeighborhood K L).space) : False := by
  classical
  have : Finite L.faces := ((Set.toFinite K.faces).subset hLK).to_subtype
  let N := (derivedNeighborhood K L).space
  have hNconn : PathConnectedSpace N :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_derivedNeighborhood_space
      hLK hL.isConnected)
  have hDsc : SimplyConnectedSpace D := hD.simplyConnectedSpace
  have hc := carriesFundamentalGroupOnto_derivedNeighborhood hLK
  obtain ⟨b, hb⟩ := hL.isConnected.nonempty
  have hNsc : SimplyConnectedSpace N := by
    refine (simplyConnectedSpace_iff_fundamentalGroup_eq_one (⟨b, hc.1 hb⟩ : N)).mpr ?_
    intro g
    obtain ⟨a, rfl⟩ := hc.2 hc.1 ⟨b, hb⟩ g
    let iLD : C(L.space, D) := ⟨inclusion hLD, continuous_inclusion hLD⟩
    let iDN : C(D, N) := ⟨inclusion hDN, continuous_inclusion hDN⟩
    have he := DFunLike.congr_fun (fundamentalGroup_map_continuousMap_comp
      iLD iDN ⟨b, hb⟩) a
    rw [MonoidHom.comp_apply, Subsingleton.elim (FundamentalGroup.map iLD _ a) 1,
      map_one] at he
    exact he
  exact hL.not_simplyConnectedSpace_one
    (derivedNeighborhoodHomotopyEquiv hLK).symm.simplyConnectedSpace

open Classical in
theorem exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle_level
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsPLSphere 1 L.space) (hor : IsOrientable 2 K) :
    ∃ (φ : (Fin 3 → ℝ) × ℝ → E) (t : ℝ),
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc 0 1) (derivedNeighborhood K L).space ∧
      t ∈ Ioo (0 : ℝ) 1 ∧ φ '' (stdSimplexBoundary 2 ×ˢ {t}) = L.space := by
  classical
  have : Finite L.faces := ((Set.toFinite K.faces).subset hLK).to_subtype
  have : Finite (derivedNeighborhood K L).faces :=
    (derivedNeighborhood_faces_finite K L).to_subtype
  obtain ⟨ψ, hψ⟩ := exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle K L
    hK.isCombinatorialManifoldWithBoundary hLK hL.isCombinatorialManifold hL.isConnected hor
  have : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hJpoly : IsPolyhedron (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPolyhedron_space _
  have hJstd : IsPLSphere 1 (stdSimplexBoundary 2) := ⟨id, hJpoly.isPLHomeomorphOn_id⟩
  have hbd := hψ.boundaryComplex_eq_annulus_ends hJstd zero_lt_one (derivedNeighborhood K L)
  have hcore := hK.disjoint_derivedNeighborhood_boundary K L hLK
  have hCR : L.space ⊆ (derivedNeighborhood K L).space \
      (ψ '' (stdSimplexBoundary 2 ×ˢ {0}) ∪ ψ '' (stdSimplexBoundary 2 ×ˢ {1})) := by
    intro x hx
    refine ⟨subcomplex_space_subset_derivedNeighborhood hLK hx, ?_⟩
    intro he
    apply disjoint_left.mp hcore hx
    rw [hbd, ← singleton_union, prod_union, image_union]
    exact he
  obtain ⟨φ, s, hφ, -, -, hlevel⟩ := hψ.exists_prism_levels_of_essential
    (C := {L.space}) (finite_singleton _) (by intro c hc; simpa using hc ▸ hL)
    (by intro c hc; simpa using hc ▸ hCR) (by
      intro c hc
      rw [mem_singleton_iff] at hc
      subst c
      rintro ⟨D, q, hq, hDN, hqb⟩
      apply hL.not_isPLBall_between_derivedNeighborhood hLK (⟨q, hq⟩ : IsPLBall 2 D) ?_ hDN
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hqb.symm.subset hx
      exact hq.bijOn.mapsTo hy.1)
    (subsingleton_singleton.pairwise _)
  exact ⟨φ, s L.space, hφ, hlevel L.space (mem_singleton _)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCircleLevels.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/NeighborhoodSolidTorus.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_cyclic_derivedNeighborhoodCell_decomposition_disjoint
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ e : Fin n ≃ L.faces,
      (⋃ i, (derivedNeighborhoodCell K (e i).val).space) = (derivedNeighborhood K L).space ∧
      (∀ i, IsPLBall 3 (derivedNeighborhoodCell K (e i).val).space) ∧
      (∀ i j, i ≠ j →
        (((derivedNeighborhoodCell K (e i).val).space ∩
          (derivedNeighborhoodCell K (e j).val).space).Nonempty ↔
            (SimpleGraph.cycleGraph n).Adj i j) ∧
        ((SimpleGraph.cycleGraph n).Adj i j →
          IsPLBall 2 ((derivedNeighborhoodCell K (e i).val).space ∩
            (derivedNeighborhoodCell K (e j).val).space) ∧
          (derivedNeighborhoodCell K (e i).val).space ∩
            (derivedNeighborhoodCell K (e j).val).space ⊆
              (boundaryComplex 3 (derivedNeighborhoodCell K (e i).val)).space ∧
          (derivedNeighborhoodCell K (e i).val).space ∩
            (derivedNeighborhoodCell K (e j).val).space ⊆
              (boundaryComplex 3 (derivedNeighborhoodCell K (e j).val)).space)) ∧
      (∀ i j, i ≠ j → ¬ (SimpleGraph.cycleGraph n).Adj i j →
        Disjoint (derivedNeighborhoodCell K (e i).val).space
          (derivedNeighborhoodCell K (e j).val).space) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        Disjoint ((derivedNeighborhoodCell K (e i).val).space ∩
          (derivedNeighborhoodCell K (e j).val).space)
          (derivedNeighborhoodCell K (e k).val).space := by
  obtain ⟨n, hn, e, hcover, hball, hpair⟩ :=
    exists_cyclic_derivedNeighborhoodCell_decomposition K L hK hLK hL hconn
  refine ⟨n, hn, e, hcover, hball, hpair, ?_, ?_⟩
  · intro i j hij hnot
    exact disjoint_left.mpr fun x hxi hxj => hnot ((hpair i j hij).1.mp ⟨x, hxi, hxj⟩)
  · intro i j k hij hik hjk
    exact disjoint_derivedNeighborhoodCell_inter_of_card_le_two K L hLK
      (fun s hs => hL.card_le L hs) (e i).property (e j).property (e k).property
      (fun h => hij (e.injective (Subtype.ext h)))
      (fun h => hik (e.injective (Subtype.ext h)))
      (fun h => hjk (e.injective (Subtype.ext h)))

open Classical in
theorem isCombinatorialSolidTorus_derivedNeighborhood_of_isOrientable
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space)
    (hor : @IsOrientable E _ _ 3 (derivedNeighborhood K L)
      (derivedNeighborhood_faces_finite K L).to_subtype) :
    IsCombinatorialSolidTorus (derivedNeighborhood K L).space := by
  let _ : Finite (derivedNeighborhood K L).faces :=
    (derivedNeighborhood_faces_finite K L).to_subtype
  obtain ⟨f, hf⟩ := exists_cylindricalDiagram_derivedNeighborhood_circle K L hK hLK hL hconn
  have htor := hf.isTopologicalSolidTorus_of_isOrientable (isPLBall_stdSimplex 2)
    (derivedNeighborhood K L) (hK.derivedNeighborhood L) hor
  obtain ⟨n, hn, e, hcover, hball, hpair, _, _⟩ :=
    exists_cyclic_derivedNeighborhoodCell_decomposition_disjoint K L hK hLK hL hconn
  exact ⟨htor, n, hn, fun i => derivedNeighborhoodCell K (e i).val,
    fun i => derivedNeighborhoodCell_faces_finite K (e i).val, hcover, hball, hpair⟩

open Classical in
theorem isCombinatorialSolidTorus_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) (hor : IsOrientable 3 K) :
    IsCombinatorialSolidTorus (derivedNeighborhood K L).space := by
  obtain ⟨horN, _⟩ := exists_cylindricalDiagram_isOrientable_derivedNeighborhood_circle
    K L hK hLK hL hconn hor
  exact isCombinatorialSolidTorus_derivedNeighborhood_of_isOrientable K L hK hLK hL hconn horN

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/NeighborhoodSolidTorus.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34NestedPiercingRegularNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def LocallyFinitePLPieceIn.finiteRestriction
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {U : Set X}
    (T : LocallyFinitePLPieceIn E n X U)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hsub : L.space ⊆ T.complex.space) : PLPieceIn E n X (T.map '' L.space) := by
  have hbij : BijOn T.map L.space (T.map '' L.space) :=
    (T.bijOn.injOn.mono hsub).bijOn_image
  refine ⟨L, Set.toFinite _, T.map, hbij, T.continuousOn.mono hsub, fun e he => ?_, fun e he => ?_⟩
  · have h := (T.isPiecewiseAffineOn_chart e he).inter_of_isPolyhedron
      (PiecewiseLinear.isPolyhedron_space L)
    have heq : (T.complex.space ∩ T.map ⁻¹' e.source) ∩ L.space =
        L.space ∩ T.map ⁻¹' e.source := by
      ext x
      exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hsub hx.1, hx.2⟩, hx.1⟩⟩
    rwa [heq] at h
  · have h := (T.isPiecewiseAffineOn_chart_symm e he).inter_preimage_of_isPolyhedron
      (PiecewiseLinear.isPolyhedron_space L)
    have heq : (e.target ∩ e.symm ⁻¹' U) ∩
        (Function.invFunOn T.map T.complex.space ∘ e.symm) ⁻¹' L.space =
        e.target ∩ e.symm ⁻¹' (T.map '' L.space) := by
      ext y
      constructor
      · rintro ⟨⟨hy, hyY⟩, hyL⟩
        exact ⟨hy, Function.invFunOn T.map T.complex.space (e.symm y), hyL,
          T.bijOn.invOn_invFunOn.2 hyY⟩
      · rintro ⟨hy, z, hz, hzy⟩
        refine ⟨⟨hy, ?_⟩, ?_⟩
        · change e.symm y ∈ U
          rw [← hzy]
          exact T.bijOn.mapsTo (hsub hz)
        · change Function.invFunOn T.map T.complex.space (e.symm y) ∈ L.space
          rw [← hzy, T.bijOn.invOn_invFunOn.1 (hsub hz)]
          exact hz
    rw [heq] at h
    refine h.congr fun y hy => ?_
    have hmem := hbij.surjOn.mapsTo_invFunOn hy.2
    have hY := (image_mono hsub).trans T.bijOn.mapsTo.image_subset hy.2
    exact T.bijOn.injOn (hsub hmem) (T.bijOn.surjOn.mapsTo_invFunOn hY)
      ((hbij.invOn_invFunOn.2 hy.2).trans (T.bijOn.invOn_invFunOn.2 hY).symm)

theorem LocallyFinitePLPieceIn.exists_derivedNeighborhood_stage
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X}
    (T : LocallyFinitePLPieceIn E 3 X U)
    (A : ℕ → Geometry.SimplicialComplex ℝ E)
    (hA : T.complex.faces = ⋃ i, (A i).faces)
    (hfin : ∀ i, (A i).faces.Finite) (hmono : Monotone fun i => (A i).faces)
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hG : G.faces ⊆ T.complex.faces) :
    ∃ k : ℕ, G.faces ⊆ (A k).faces ∧
      (∀ i, k ≤ i →
        (@derivedNeighborhood E _ _ (Classical.decEq E) (A i) G).space =
          (@derivedNeighborhood E _ _ (Classical.decEq E) T.complex G).space) ∧
      ∀ x ∈ G.space,
        (@derivedNeighborhood E _ _ (Classical.decEq E) (A k) G).space ∈
          𝓝[T.complex.space] x := by
  classical
  let F := {s : Finset E | s ∈ T.complex.faces ∧
    (convexHull ℝ (s : Set E) ∩ G.space).Nonempty}
  have hF : F.Finite := T.finite_faces_inter_of_isCompact
    (isPolyhedron_space G).isCompact (space_mono_of_faces_subset hG)
  have : Finite F := hF.to_subtype
  choose j hj using fun s : F => mem_iUnion.mp (hA ▸ s.2.1)
  obtain ⟨k, hk⟩ := (finite_range j).bddAbove
  have hFA (s : Finset E) (hs : s ∈ F) : s ∈ (A k).faces :=
    hmono (hk (mem_range_self ⟨s, hs⟩)) (hj ⟨s, hs⟩)
  have hsub (i : ℕ) : (A i).faces ⊆ T.complex.faces := by
    rw [hA]
    exact subset_iUnion (fun i => (A i).faces) i
  have hGA : G.faces ⊆ (A k).faces := by
    intro s hs
    have hcent : s.centroid ℝ id ∈ convexHull ℝ (s : Set E) :=
      s.centroid_mem_convexHull (G.nonempty_of_mem_faces hs)
    exact hFA s ⟨hG hs, s.centroid ℝ id, hcent, G.convexHull_subset_space hs hcent⟩
  have hDA : (derivedNeighborhood T.complex G).space ⊆ (A k).space := by
    apply derivedNeighborhood_space_subset_of_forall_face
    intro s hs t ht hst
    exact (A k).convexHull_subset_space (hFA t ⟨ht, s.centroid ℝ id, hst,
      G.convexHull_subset_space hs (s.centroid_mem_convexHull (G.nonempty_of_mem_faces hs))⟩)
  refine ⟨k, hGA, ?_, ?_⟩
  · intro i hki
    have hDAi : (derivedNeighborhood T.complex G).space ⊆ (A i).space :=
      hDA.trans (space_mono_of_faces_subset (hmono hki))
    exact (derivedNeighborhood_space_inter_subcomplex T.complex (A i) G (hsub i)).symm.trans
      (inter_eq_left.mpr hDAi)
  · intro x hx
    let I := {s : T.complex.faces // (s : Finset E) ∉ (A k).faces}
    let C (s : T.complex.faces) :=
      (Subtype.val : T.complex.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E)
    have hclosed : IsClosed (⋃ s : I, C s.1) :=
      (T.locallyFinite.comp_injective Subtype.val_injective).isClosed_iUnion fun s =>
        (s.1.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.preimage
          continuous_subtype_val
    have hxT : x ∈ T.complex.space := space_mono_of_faces_subset hG hx
    have hxnot : (⟨x, hxT⟩ : T.complex.space) ∉ ⋃ s : I, C s.1 := by
      intro h
      obtain ⟨s, hs⟩ := mem_iUnion.mp h
      exact s.2 (hFA s.1 ⟨s.1.2, x, hs, hx⟩)
    have hAn : (Subtype.val : T.complex.space → E) ⁻¹' (A k).space ∈
        𝓝 (⟨x, hxT⟩ : T.complex.space) := by
      apply Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hxnot)
      intro z hz
      obtain ⟨s, hs, hzs⟩ := T.complex.mem_space_iff.mp z.2
      have hsA : s ∈ (A k).faces := by
        by_contra hsA
        exact hz (mem_iUnion.mpr ⟨⟨⟨s, hs⟩, hsA⟩, hzs⟩)
      exact (A k).convexHull_subset_space hsA hzs
    have : Finite (A k).faces := (hfin k).to_subtype
    exact nhdsWithin_le_of_mem (preimage_coe_mem_nhds_subtype.mp hAn)
      (derivedNeighborhood_mem_nhdsWithin hGA hx)

theorem LocallyFinitePLPieceIn.isLocallyFiniteRegularNeighborhoodOf_derivedNeighborhood
    {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X} (hU : IsOpen U)
    (T : LocallyFinitePLPieceIn (EuclideanSpace ℝ (Fin m)) 3 X U)
    (A : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)))
    (hA : T.complex.faces = ⋃ i, (A i).faces)
    (hfin : ∀ i, (A i).faces.Finite) (hmono : Monotone fun i => (A i).faces)
    (hman : ∀ i, IsCombinatorialManifoldWithBoundary 3 (A i))
    (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))) [Finite G.faces]
    (hG : G.faces ⊆ T.complex.faces) (hcard : ∀ s ∈ G.faces, s.card ≤ 2) :
    IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (T.map '' (@derivedNeighborhood _ _ _ (Classical.decEq _) T.complex G).space)
      (T.map '' G.space) U := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin m)) := Classical.decEq _
  obtain ⟨k, hGk, hstable, hnhds⟩ := T.exists_derivedNeighborhood_stage A hA hfin hmono G hG
  have : Finite (A k).faces := (hfin k).to_subtype
  let D := derivedNeighborhood (A k) G
  have hD : D.space = (derivedNeighborhood T.complex G).space := hstable k le_rfl
  let B (i : ℕ) := A (k + i)
  let L (_ : ℕ) := G
  have hBsub (i : ℕ) : (B i).faces ⊆ T.complex.faces := by
    rw [hA]
    exact subset_iUnion (fun j => (A j).faces) (k + i)
  have hcover : T.complex.faces = ⋃ i, (B i).faces := by
    apply Subset.antisymm
    · intro s hs
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hA ▸ hs)
      exact mem_iUnion.mpr ⟨i, hmono (Nat.le_add_left i k) hi⟩
    · exact iUnion_subset hBsub
  have hBG (i : ℕ) : G.faces ⊆ (B i).faces := hGk.trans (hmono (Nat.le_add_right k i))
  have hBstable (i : ℕ) : (derivedNeighborhood (B i) (L i)).space = D.space :=
    (hstable (k + i) (Nat.le_add_right k i)).trans hD.symm
  have hamb : derivedNeighborhoodExhaustionAmbient B L = D.space := by
    simp only [derivedNeighborhoodExhaustionAmbient, hBstable, iUnion_const]
  have hrange : Set.range (fun x : derivedNeighborhoodExhaustionAmbient B L => T.map x) =
      T.map '' D.space := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, hamb ▸ x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hamb.symm ▸ hx⟩, rfl⟩
  have hcore : (fun x : derivedNeighborhoodExhaustionAmbient B L => T.map x) ''
      derivedNeighborhoodExhaustionCore B L = T.map '' G.space := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (x : EuclideanSpace ℝ (Fin m)) ∈ ⋃ i, (L i).space at hx
      simpa only [L, iUnion_const] using mem_image_of_mem T.map hx
    · rintro ⟨x, hx, rfl⟩
      have hxD : x ∈ D.space := subcomplex_space_subset_derivedNeighborhood hGk hx
      let z : derivedNeighborhoodExhaustionAmbient B L := ⟨x, hamb.symm ▸ hxD⟩
      refine ⟨z, ?_, rfl⟩
      change (z : EuclideanSpace ℝ (Fin m)) ∈ ⋃ i, (L i).space
      simpa only [L, iUnion_const] using hx
  have hPL : IsPLDerivedNeighborhoodExhaustion (n := 3)
      (T.map '' D.space) (T.map '' G.space) U := by
    refine ⟨m, T, B, L, hcover, fun i => hfin (k + i), hBG, fun _ => hcard,
      fun i => hman (k + i), ?_, ?_, ?_, ?_, ?_, hrange, hcore⟩
    · intro i
      have : Finite (B i).faces := (hfin (k + i)).to_subtype
      exact (hman (k + i)).derivedNeighborhood G
    · intro i j hij
      exact hmono (Nat.add_le_add_left hij k)
    · intro i j hij
      exact Subset.rfl
    · intro i j hij s hsA hsL
      exact hsL
    · intro i x hx
      rw [hBstable, hamb]
      exact self_mem_nhdsWithin
  have hopen : IsOpenEmbedding (fun x : T.complex.space => T.map x) := by
    refine ⟨T.isEmbedding, ?_⟩
    have hrangeT : Set.range (fun x : T.complex.space => T.map x) = U := by
      exact (Set.image_eq_range T.map T.complex.space).symm.trans T.bijOn.image_eq
    rwa [hrangeT]
  have hN : T.map '' D.space ∈ nhdsSet (T.map '' G.space) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro y ⟨x, hx, rfl⟩
    have hxT := space_mono_of_faces_subset hG hx
    have hDn : (Subtype.val : T.complex.space → _) ⁻¹' D.space ∈
        𝓝 (⟨x, hxT⟩ : T.complex.space) :=
      preimage_coe_mem_nhds_subtype.mpr (hnhds x hx)
    apply Filter.mem_of_superset (hopen.isOpenMap.image_mem_nhds hDn)
    rintro z ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩
  have : Finite D.faces := (derivedNeighborhood_faces_finite (A k) G).to_subtype
  have hDsub : D.space ⊆ T.complex.space := by
    rw [hD]
    exact derivedNeighborhood_space_subset T.complex G
  have hDman : IsCombinatorialManifoldWithBoundary 3 D := (hman k).derivedNeighborhood G
  have hpoly := isPolyhedralManifoldWithBoundary_of_pieceIn
    (T.finiteRestriction D hDsub) hDman
  rw [← hD]
  exact ⟨hPL, hN, hpoly.isLocallyFinite⟩

theorem IsPLDerivedNeighborhoodExhaustion.exists_ambient_derivedNeighborhoods
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {N K U : Set X} (h : IsPLDerivedNeighborhoodExhaustion (n := 3) N K U)
    (hU : IsOpen U) :
    ∃ (m : ℕ) (T : LocallyFinitePLPieceIn (EuclideanSpace ℝ (Fin m)) 3 X U),
      ∀ G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)),
        G.faces.Finite → G.faces ⊆ T.complex.faces →
        (∀ s ∈ G.faces, s.card ≤ 2) →
        IsLocallyFiniteRegularNeighborhoodOf (n := 3)
          (T.map '' (@derivedNeighborhood _ _ _ (Classical.decEq _) T.complex G).space)
          (T.map '' G.space) U := by
  obtain ⟨m, T, A, -, hcover, hfin, -, -, hman, -, hmono, -⟩ := h
  refine ⟨m, T, ?_⟩
  intro G hGfin hG hcard
  have : Finite G.faces := hGfin.to_subtype
  exact T.isLocallyFiniteRegularNeighborhoodOf_derivedNeighborhood hU A hcover hfin hmono
    hman G hG hcard

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34NestedPiercingRegularNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34NestedPiercingSubdivision.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isSubdivision_union_of_preserved_intersection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K B C : Geometry.SimplicialComplex ℝ E)
    (hB : B.faces ⊆ K.faces) (hC : C.faces ⊆ K.faces)
    (hcover : K.faces = B.faces ∪ C.faces)
    (R : Geometry.SimplicialComplex ℝ E) (hR : IsSubdivision R B)
    (hkeep : B.faces ∩ C.faces ⊆ R.faces) :
    ∃ S : Geometry.SimplicialComplex ℝ E,
      IsSubdivision S K ∧ S.faces = R.faces ∪ C.faces := by
  classical
  have hcompat : ∀ s ∈ R.faces, ∀ t ∈ C.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    intro s hs t ht x hx
    obtain ⟨u, hu, hsu⟩ := hR.exists_face_subset hs
    have hxi : x ∈ convexHull ℝ ((u ∩ t : Finset E) : Set E) := by
      simpa only [Finset.coe_inter] using
        K.inter_subset_convexHull (hB hu) (hC ht) ⟨hsu hx.1, hx.2⟩
    have hne : (u ∩ t).Nonempty := by
      by_contra hn
      simp only [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.coe_empty,
        convexHull_empty, mem_empty_iff_false] at hxi
    have hiR : u ∩ t ∈ R.faces := hkeep
      ⟨B.down_closed hu Finset.inter_subset_left hne,
        C.down_closed ht Finset.inter_subset_right hne⟩
    apply convexHull_mono (inter_subset_inter_right (s : Set E)
      (show ((u ∩ t : Finset E) : Set E) ⊆ (t : Set E) from
        Finset.coe_subset.mpr Finset.inter_subset_right))
    exact R.inter_subset_convexHull hs hiR ⟨hx.1, hxi⟩
  let S := unionComplex R C hcompat
  refine ⟨S, ⟨?_, ?_⟩, rfl⟩
  · rw [unionComplex_space, hR.space_eq]
    ext x
    constructor
    · exact fun hx => hx.elim (fun h => space_mono_of_faces_subset hB h)
        (fun h => space_mono_of_faces_subset hC h)
    · intro hx
      obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
      rw [hcover] at hs
      exact hs.elim (fun h => Or.inl (B.convexHull_subset_space h hxs))
        (fun h => Or.inr (C.convexHull_subset_space h hxs))
  · intro s hs
    rcases hs with hs | hs
    · obtain ⟨t, ht, hst⟩ := hR.exists_face_subset hs
      exact ⟨t, hB ht, hst⟩
    · exact ⟨s, hC hs, Subset.rfl⟩

theorem exists_isSubdivision_restrict_space_of_finite_patch
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K B C : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : B.faces ⊆ K.faces) (hC : C.faces ⊆ K.faces)
    (hcover : K.faces = B.faces ∪ C.faces) {Q : Set E} (hQ : IsPolyhedron Q)
    (hQB : Q ⊆ B.space)
    (hdis : Disjoint (regularNeighborhoodIn B (restrict B C.space).space).space Q) :
    ∃ R : Geometry.SimplicialComplex ℝ E,
      IsSubdivision R K ∧ (R.faces \ K.faces).Finite ∧ C.faces ⊆ R.faces ∧
        (restrict R Q).space = Q := by
  obtain ⟨B', hB', hB'fin, hkeep, hQ'⟩ :=
    exists_isSubdivision_restrict_space_preserving_subcomplex B (restrict B C.space)
      (restrict_faces_subset B C.space) hQ hQB hdis
  have hkeep' : B.faces ∩ C.faces ⊆ B'.faces := fun s hs =>
    hkeep ((mem_restrict_faces_iff_of_faces_subset K B C hB hC).mpr hs)
  obtain ⟨R, hR, hfaces⟩ :=
    exists_isSubdivision_union_of_preserved_intersection K B C hB hC hcover B' hB' hkeep'
  have hB'R : B'.faces ⊆ R.faces := by rw [hfaces]; exact subset_union_left
  refine ⟨R, hR, ?_, ?_, Subset.antisymm (restrict_space_subset R Q) ?_⟩
  · apply hB'fin.subset
    rintro s ⟨hs, hsK⟩
    rw [hfaces] at hs
    exact hs.resolve_right fun h => hsK (hC h)
  · rw [hfaces]
    exact subset_union_right
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := (restrict B' Q).mem_space_iff.mp (hQ'.symm ▸ hx)
    exact (restrict R Q).convexHull_subset_space ⟨hB'R hs.1, hs.2⟩ hxs

theorem LocallyFinitePLPieceIn.exists_isSubdivision_restrict_space_finite_change
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X}
    (T : LocallyFinitePLPieceIn E 3 X U)
    (A : ℕ → Geometry.SimplicialComplex ℝ E)
    (hA : T.complex.faces = ⋃ i, (A i).faces)
    (hfin : ∀ i, (A i).faces.Finite) (hmono : Monotone fun i => (A i).faces)
    {Q : Set E} (hQ : IsPolyhedron Q) (hQT : Q ⊆ T.complex.space) :
    ∃ R : Geometry.SimplicialComplex ℝ E,
      IsSubdivision R T.complex ∧ (R.faces \ T.complex.faces).Finite ∧
        (restrict R Q).space = Q := by
  classical
  let F := {s : Finset E | s ∈ T.complex.faces ∧
    (convexHull ℝ (s : Set E) ∩ Q).Nonempty}
  have hF : F.Finite := T.finite_faces_inter_of_isCompact hQ.isCompact hQT
  let P := ⋃ s ∈ F, convexHull ℝ (s : Set E)
  have hP : IsCompact P :=
    hF.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have hPT : P ⊆ T.complex.space := by
    rintro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    exact T.complex.convexHull_subset_space hs.1 hxs
  let F' := {s : Finset E | s ∈ T.complex.faces ∧
    (convexHull ℝ (s : Set E) ∩ P).Nonempty}
  have hF' : F'.Finite := T.finite_faces_inter_of_isCompact hP hPT
  have : Finite F' := hF'.to_subtype
  choose j hj using fun s : F' => mem_iUnion.mp (hA ▸ s.2.1)
  obtain ⟨k, hk⟩ := (finite_range j).bddAbove
  have hFA (s : Finset E) (hs : s ∈ F') : s ∈ (A k).faces :=
    hmono (hk (mem_range_self ⟨s, hs⟩)) (hj ⟨s, hs⟩)
  have hFF' : F ⊆ F' := by
    intro s hs
    obtain ⟨x, hxs, -⟩ := hs.2
    exact ⟨hs.1, x, hxs, mem_iUnion₂.mpr ⟨s, hs, hxs⟩⟩
  have hB : (A k).faces ⊆ T.complex.faces := by
    rw [hA]
    exact subset_iUnion (fun j => (A j).faces) k
  let C := subcomplexGeneratedBy T.complex (A k).facesᶜ
  have hC : C.faces ⊆ T.complex.faces :=
    subcomplexGeneratedBy_faces_subset T.complex (A k).facesᶜ
  have hcover : T.complex.faces = (A k).faces ∪ C.faces := by
    apply Subset.antisymm
    · intro s hs
      by_cases hsA : s ∈ (A k).faces
      · exact Or.inl hsA
      · exact Or.inr ⟨s, ⟨hs, hsA⟩, Finset.Subset.refl s,
          T.complex.nonempty_of_mem_faces hs⟩
    · exact union_subset hB hC
  have hQB : Q ⊆ (A k).space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := T.complex.mem_space_iff.mp (hQT hx)
    exact (A k).convexHull_subset_space (hFA s (hFF' ⟨hs, x, hxs, hx⟩)) hxs
  have hdis : Disjoint (regularNeighborhoodIn (A k) (restrict (A k) C.space).space).space Q := by
    apply Set.disjoint_left.mpr
    intro x hx hxQ
    obtain ⟨s, ⟨-, t, ht, hst, y, hyt, hyI⟩, hxs⟩ :=
      (regularNeighborhoodIn (A k) (restrict (A k) C.space).space).mem_space_iff.mp hx
    have htF : t ∈ F :=
      ⟨hB ht, x, convexHull_mono (Finset.coe_subset.mpr hst) hxs, hxQ⟩
    have hyP : y ∈ P := mem_iUnion₂.mpr ⟨t, htF, hyt⟩
    obtain ⟨u, ⟨v, ⟨hvT, hvA⟩, huv, -⟩, hyu⟩ :=
      C.mem_space_iff.mp (restrict_space_subset (A k) C.space hyI)
    exact hvA (hFA v ⟨hvT, y, convexHull_mono (Finset.coe_subset.mpr huv) hyu, hyP⟩)
  have : Finite (A k).faces := (hfin k).to_subtype
  obtain ⟨R, hR, hnew, -, hRQ⟩ := exists_isSubdivision_restrict_space_of_finite_patch
    T.complex (A k) C hB hC hcover hQ hQB hdis
  exact ⟨R, hR, hnew, hRQ⟩

theorem LocallyFinitePLPieceIn.locallyFinite_of_isSubdivision_of_finite_new_faces
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {U : Set X}
    (T : LocallyFinitePLPieceIn E n X U) {R : Geometry.SimplicialComplex ℝ E}
    (hR : IsSubdivision R T.complex) (hfinite : (R.faces \ T.complex.faces).Finite) :
    LocallyFinite fun s : R.faces =>
      (Subtype.val : R.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E) := by
  rw [hR.space_eq]
  intro x
  obtain ⟨V, hV, hfin⟩ := T.locallyFinite x
  refine ⟨V, hV, ?_⟩
  have hbig := (hfin.image fun s : T.complex.faces => (s : Finset E)).union hfinite
  have hbound := hbig.preimage
    (f := fun s : R.faces => (s : Finset E)) Subtype.val_injective.injOn
  apply hbound.subset
  intro s hs
  by_cases hsK : (s : Finset E) ∈ T.complex.faces
  · exact Or.inl ⟨⟨s, hsK⟩, hs, rfl⟩
  · exact Or.inr ⟨s.2, hsK⟩

theorem restrict_faces_finite_of_finite_new_faces
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K R B : Geometry.SimplicialComplex ℝ E} (hB : B.faces ⊆ K.faces)
    (hfinB : B.faces.Finite) (hnew : (R.faces \ K.faces).Finite) :
    (restrict R B.space).faces.Finite := by
  apply (hfinB.union hnew).subset
  rintro s ⟨hsR, hsB⟩
  by_cases hsK : s ∈ K.faces
  · left
    exact mem_faces_of_mem_openSimplex_of_mem_space hB hsK
      (centroid_mem_openSimplex (K.nonempty_of_mem_faces hsK))
      (hsB (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hsK)))
  · exact Or.inr ⟨hsR, hsK⟩

theorem LocallyFinitePLPieceIn.exists_isSubdivision_restrict_family_finite_change
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X}
    (T : LocallyFinitePLPieceIn E 3 X U)
    (A : ℕ → Geometry.SimplicialComplex ℝ E)
    (hA : T.complex.faces = ⋃ i, (A i).faces)
    (hfin : ∀ i, (A i).faces.Finite) (hmono : Monotone fun i => (A i).faces)
    (s : Finset ι) (P : ι → Set E) (hP : ∀ i ∈ s, IsPolyhedron (P i))
    (hPT : ∀ i ∈ s, P i ⊆ T.complex.space) :
    ∃ R : Geometry.SimplicialComplex ℝ E,
      IsSubdivision R T.complex ∧ (R.faces \ T.complex.faces).Finite ∧
        ∀ i ∈ s, (restrict R (P i)).space = P i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨T.complex, IsSubdivision.refl _, ?_, by simp⟩
    simp
  | @insert a s ha ih =>
    obtain ⟨R, hR, hRnew, hRP⟩ := ih
      (fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (fun i hi => hPT i (Finset.mem_insert_of_mem hi))
    let T' := T.subdivide R hR
      (T.locallyFinite_of_isSubdivision_of_finite_new_faces hR hRnew)
    let B := fun i => restrict R (A i).space
    have hsub (i) : (A i).faces ⊆ T.complex.faces := by
      rw [hA]
      exact subset_iUnion (fun j => (A j).faces) i
    have hB : T'.complex.faces = ⋃ i, (B i).faces := by
      apply Subset.antisymm
      · intro t ht
        obtain ⟨u, hu, htu⟩ := hR.exists_face_subset ht
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hA ▸ hu)
        exact mem_iUnion.mpr ⟨i, ht, htu.trans ((A i).convexHull_subset_space hi)⟩
      · exact iUnion_subset fun i => restrict_faces_subset R (A i).space
    have hBfin (i) : (B i).faces.Finite :=
      restrict_faces_finite_of_finite_new_faces (hsub i) (hfin i) hRnew
    have hBmono : Monotone fun i => (B i).faces := by
      intro i j hij t ht
      exact ⟨ht.1, ht.2.trans (space_mono_of_faces_subset (hmono hij))⟩
    obtain ⟨S, hS, hSnew, hSa⟩ := T'.exists_isSubdivision_restrict_space_finite_change
      B hB hBfin hBmono (hP a (Finset.mem_insert_self a s))
      ((hPT a (Finset.mem_insert_self a s)).trans hR.space_eq.symm.subset)
    refine ⟨S, hS.trans hR, ?_, ?_⟩
    · apply (hSnew.union hRnew).subset
      rintro t ⟨ht, htT⟩
      by_cases htR : t ∈ R.faces
      · exact Or.inr ⟨htR, htT⟩
      · exact Or.inl ⟨ht, htR⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hSa
      · have he := (hS.restrict (restrict R (P i)) (restrict_faces_subset R (P i))).space_eq
        rwa [hRP i hi] at he

theorem LocallyFinitePLPieceIn.exists_isSubdivision_restrict_pair_finite_change
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X}
    (T : LocallyFinitePLPieceIn E 3 X U)
    (A : ℕ → Geometry.SimplicialComplex ℝ E)
    (hA : T.complex.faces = ⋃ i, (A i).faces)
    (hfin : ∀ i, (A i).faces.Finite) (hmono : Monotone fun i => (A i).faces)
    {P Q : Set E} (hP : IsPolyhedron P) (hPT : P ⊆ T.complex.space)
    (hQ : IsPolyhedron Q) (hQT : Q ⊆ T.complex.space) :
    ∃ R : Geometry.SimplicialComplex ℝ E,
      IsSubdivision R T.complex ∧ (R.faces \ T.complex.faces).Finite ∧
        (restrict R P).space = P ∧ (restrict R Q).space = Q := by
  classical
  obtain ⟨R, hR, hnew, hRP⟩ := T.exists_isSubdivision_restrict_family_finite_change
    A hA hfin hmono Finset.univ (fun b : Bool => if b then Q else P)
    (by intro b _; cases b <;> assumption) (by intro b _; cases b <;> assumption)
  exact ⟨R, hR, hnew, hRP false (Finset.mem_univ _), hRP true (Finset.mem_univ _)⟩

theorem LocallyFinitePLPieceIn.isLocallyFiniteRegularNeighborhoodOf_locallyFinite_subdivision
    {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X} (hU : IsOpen U)
    (T : LocallyFinitePLPieceIn (EuclideanSpace ℝ (Fin m)) 3 X U)
    (A : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)))
    (hA : T.complex.faces = ⋃ i, (A i).faces)
    (hfin : ∀ i, (A i).faces.Finite) (hmono : Monotone fun i => (A i).faces)
    (hman : ∀ i, IsCombinatorialManifoldWithBoundary 3 (A i))
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)))
    (hR : IsSubdivision R T.complex)
    (hlf : LocallyFinite fun s : R.faces =>
      (Subtype.val : R.space → _) ⁻¹'
        convexHull ℝ ((s : Finset (EuclideanSpace ℝ (Fin m))) : Set _))
    (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))) [Finite G.faces]
    (hG : G.faces ⊆ R.faces) (hcard : ∀ s ∈ G.faces, s.card ≤ 2) :
    IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (T.map '' (@derivedNeighborhood _ _ _ (Classical.decEq _) R G).space)
      (T.map '' G.space) U := by
  let T' := T.subdivide R hR hlf
  let B (i : ℕ) := restrict R (A i).space
  have hsub (i : ℕ) : (A i).faces ⊆ T.complex.faces := by
    rw [hA]
    exact subset_iUnion (fun j => (A j).faces) i
  have hcover : T'.complex.faces = ⋃ i, (B i).faces := by
    apply Subset.antisymm
    · intro s hs
      obtain ⟨t, ht, hst⟩ := hR.exists_face_subset hs
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hA ▸ ht)
      exact mem_iUnion.mpr ⟨i, hs, hst.trans ((A i).convexHull_subset_space hi)⟩
    · exact iUnion_subset fun i => restrict_faces_subset R (A i).space
  have hBfin (i : ℕ) : (B i).faces.Finite := by
    have : Finite (A i).faces := (hfin i).to_subtype
    apply (T'.finite_faces_inter_of_isCompact (isPolyhedron_space (A i)).isCompact
      ((space_mono_of_faces_subset (hsub i)).trans hR.space_eq.symm.subset)).subset
    rintro s ⟨hs, hsc⟩
    have hx : s.centroid ℝ id ∈ convexHull ℝ (s : Set _) :=
      s.centroid_mem_convexHull (R.nonempty_of_mem_faces hs)
    exact ⟨hs, s.centroid ℝ id, hx, hsc hx⟩
  have hBmono : Monotone fun i => (B i).faces := by
    intro i j hij s hs
    exact ⟨hs.1, hs.2.trans (space_mono_of_faces_subset (hmono hij))⟩
  have hBman (i : ℕ) : IsCombinatorialManifoldWithBoundary 3 (B i) := by
    have : Finite (A i).faces := (hfin i).to_subtype
    have : Finite (B i).faces := (hBfin i).to_subtype
    exact (hman i).of_isSubdivision (hR.restrict (A i) (hsub i))
  exact T'.isLocallyFiniteRegularNeighborhoodOf_derivedNeighborhood hU B hcover hBfin
    hBmono hBman G hG hcard

theorem LocallyFinitePLPieceIn.isLocallyFiniteRegularNeighborhoodOf_subdivision
    {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X} (hU : IsOpen U)
    (T : LocallyFinitePLPieceIn (EuclideanSpace ℝ (Fin m)) 3 X U)
    (A : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)))
    (hA : T.complex.faces = ⋃ i, (A i).faces)
    (hfin : ∀ i, (A i).faces.Finite) (hmono : Monotone fun i => (A i).faces)
    (hman : ∀ i, IsCombinatorialManifoldWithBoundary 3 (A i))
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)))
    (hR : IsSubdivision R T.complex) (hnew : (R.faces \ T.complex.faces).Finite)
    (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))) [Finite G.faces]
    (hG : G.faces ⊆ R.faces) (hcard : ∀ s ∈ G.faces, s.card ≤ 2) :
    IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (T.map '' (@derivedNeighborhood _ _ _ (Classical.decEq _) R G).space)
      (T.map '' G.space) U := by
  exact T.isLocallyFiniteRegularNeighborhoodOf_locallyFinite_subdivision hU A hA hfin hmono
    hman R hR (T.locallyFinite_of_isSubdivision_of_finite_new_faces hR hnew) G hG hcard

theorem LocallyFinitePLPieceIn.exists_stage_of_isCompact
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {U : Set X}
    (T : LocallyFinitePLPieceIn E n X U)
    (A : ℕ → Geometry.SimplicialComplex ℝ E)
    (hA : T.complex.faces = ⋃ i, (A i).faces) (hmono : Monotone fun i => (A i).faces)
    {C : Set X} (hCc : IsCompact C) (hCU : C ⊆ U) :
    ∃ k, T.complex.space ∩ T.map ⁻¹' C ⊆ (A k).space := by
  classical
  have hrange : Set.range (fun x : T.complex.space => T.map x) = U :=
    (Set.image_eq_range T.map T.complex.space).symm.trans T.bijOn.image_eq
  have hpre : IsCompact ((fun x : T.complex.space => T.map x) ⁻¹' C) := by
    apply T.isEmbedding.isCompact_iff.mpr
    rwa [image_preimage_eq_iff.mpr (hrange.symm ▸ hCU)]
  let Q := T.complex.space ∩ T.map ⁻¹' C
  let F := {s : Finset E | s ∈ T.complex.faces ∧
    (convexHull ℝ (s : Set E) ∩ Q).Nonempty}
  have hF : F.Finite := by
    have hf := T.locallyFinite.finite_nonempty_inter_compact hpre
    apply (hf.image fun s : T.complex.faces => (s : Finset E)).subset
    rintro s ⟨hs, x, hxs, hxQ⟩
    exact ⟨⟨s, hs⟩, ⟨⟨x, hxQ.1⟩, hxs, hxQ.2⟩, rfl⟩
  have : Finite F := hF.to_subtype
  choose j hj using fun s : F => mem_iUnion.mp (hA ▸ s.2.1)
  obtain ⟨k, hk⟩ := (finite_range j).bddAbove
  have hQk : Q ⊆ (A k).space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := T.complex.mem_space_iff.mp hx.1
    have hsF : s ∈ F := ⟨hs, x, hxs, hx⟩
    exact (A k).convexHull_subset_space
      (hmono (hk (mem_range_self ⟨s, hsF⟩)) (hj ⟨s, hsF⟩)) hxs
  exact ⟨k, hQk⟩

theorem LocallyFinitePLPieceIn.isPLSphere_preimage_of_isPolyhedralSphere
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X}
    (T : LocallyFinitePLPieceIn E 3 X U)
    (A : ℕ → Geometry.SimplicialComplex ℝ E)
    (hA : T.complex.faces = ⋃ i, (A i).faces)
    (hfin : ∀ i, (A i).faces.Finite) (hmono : Monotone fun i => (A i).faces)
    {d : ℕ} {C : Set X} (hC : IsPolyhedralSphere (n := 3) d C) (hCU : C ⊆ U) :
    IsPLSphere d (T.complex.space ∩ T.map ⁻¹' C) := by
  classical
  obtain ⟨P, hP⟩ := hC
  have hCc : IsCompact C := by
    rw [← P.piece.bijOn.image_eq]
    exact P.piece.isPolyhedron_space.isCompact.image_of_continuousOn P.piece.continuousOn
  obtain ⟨k, hQk⟩ := T.exists_stage_of_isCompact A hA hmono hCc hCU
  let Q := T.complex.space ∩ T.map ⁻¹' C
  have hsub : (A k).space ⊆ T.complex.space := space_mono_of_faces_subset (by
    rw [hA]
    exact subset_iUnion (fun i => (A i).faces) k)
  have : Finite (A k).faces := (hfin k).to_subtype
  let S := T.finiteRestriction (A k) hsub
  have hCS : C ⊆ T.map '' (A k).space := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := T.bijOn.surjOn (hCU hx)
    exact ⟨y, hQk ⟨hy, hx⟩, rfl⟩
  have htransition := P.piece.isPLHomeomorphOn_transition_of_subset S hCS
  have heq : (A k).space ∩ T.map ⁻¹' C = Q :=
    Subset.antisymm (fun x hx => ⟨hsub hx.1, hx.2⟩) (fun x hx => ⟨hQk hx, hx.2⟩)
  change IsPLSphere d Q
  rw [← heq]
  exact hP.of_isPLHomeomorphOn htransition

theorem LocallyFinitePLPieceIn.isPLBall_preimage_of_isPolyhedralBall
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X}
    (T : LocallyFinitePLPieceIn E 3 X U)
    (A : ℕ → Geometry.SimplicialComplex ℝ E)
    (hA : T.complex.faces = ⋃ i, (A i).faces)
    (hfin : ∀ i, (A i).faces.Finite) (hmono : Monotone fun i => (A i).faces)
    {d : ℕ} {C : Set X} (hC : IsPolyhedralBall (n := 3) d C) (hCU : C ⊆ U) :
    IsPLBall d (T.complex.space ∩ T.map ⁻¹' C) := by
  classical
  obtain ⟨P, hP⟩ := hC
  have hCc : IsCompact C := by
    rw [← P.piece.bijOn.image_eq]
    exact P.piece.isPolyhedron_space.isCompact.image_of_continuousOn P.piece.continuousOn
  obtain ⟨k, hQk⟩ := T.exists_stage_of_isCompact A hA hmono hCc hCU
  let Q := T.complex.space ∩ T.map ⁻¹' C
  have hsub : (A k).space ⊆ T.complex.space := space_mono_of_faces_subset (by
    rw [hA]
    exact subset_iUnion (fun i => (A i).faces) k)
  have : Finite (A k).faces := (hfin k).to_subtype
  let S := T.finiteRestriction (A k) hsub
  have hCS : C ⊆ T.map '' (A k).space := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := T.bijOn.surjOn (hCU hx)
    exact ⟨y, hQk ⟨hy, hx⟩, rfl⟩
  have htransition := P.piece.isPLHomeomorphOn_transition_of_subset S hCS
  have heq : (A k).space ∩ T.map ⁻¹' C = Q :=
    Subset.antisymm (fun x hx => ⟨hsub hx.1, hx.2⟩) (fun x hx => ⟨hQk hx, hx.2⟩)
  change IsPLBall d Q
  rw [← heq]
  exact hP.of_isPLHomeomorphOn htransition

theorem IsPLDerivedNeighborhoodExhaustion.exists_regularNeighborhood_of_isPolyhedralSphere
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {N K U C : Set X} (h : IsPLDerivedNeighborhoodExhaustion (n := 3) N K U)
    (hU : IsOpen U) (hC : IsPolyhedralSphere (n := 3) 1 C) (hCU : C ⊆ U) :
    ∃ S : Set X, IsLocallyFiniteRegularNeighborhoodOf (n := 3) S C U := by
  classical
  obtain ⟨m, T, A, -, hcover, hfin, -, -, hman, -, hmono, -⟩ := h
  let _ : DecidableEq (EuclideanSpace ℝ (Fin m)) := Classical.decEq _
  let Q := T.complex.space ∩ T.map ⁻¹' C
  have hQ : IsPLSphere 1 Q :=
    T.isPLSphere_preimage_of_isPolyhedralSphere A hcover hfin hmono hC hCU
  obtain ⟨R, hR, hnew, hRQ⟩ := T.exists_isSubdivision_restrict_space_finite_change
    A hcover hfin hmono hQ.isPolyhedron inter_subset_left
  let T' := T.subdivide R hR
    (T.locallyFinite_of_isSubdivision_of_finite_new_faces hR hnew)
  let G := restrict R Q
  have hQR : Q ⊆ R.space := inter_subset_left.trans hR.space_eq.symm.subset
  have hfaces : G.faces.Finite := by
    apply (T'.finite_faces_inter_of_isCompact hQ.isPolyhedron.isCompact hQR).subset
    rintro s ⟨hs, hsQ⟩
    have hcent : s.centroid ℝ id ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin m))) :=
      s.centroid_mem_convexHull (R.nonempty_of_mem_faces hs)
    exact ⟨hs, s.centroid ℝ id, hcent, hsQ hcent⟩
  have : Finite G.faces := hfaces.to_subtype
  have hG : IsPLSphere 1 G.space := hRQ.symm ▸ hQ
  have hcard : ∀ s ∈ G.faces, s.card ≤ 2 := fun s hs => card_le_of_isPLSphere G hG hs
  have hreg := T.isLocallyFiniteRegularNeighborhoodOf_subdivision hU A hcover hfin hmono
    hman R hR hnew G (restrict_faces_subset R Q) hcard
  have himage : T.map '' G.space = C := by
    rw [hRQ]
    change T.map '' (T.complex.space ∩ T.map ⁻¹' C) = C
    rw [image_inter_preimage, T.bijOn.image_eq, inter_eq_right.mpr hCU]
  exact ⟨_, himage ▸ hreg⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34NestedPiercingSubdivision.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SmallRegularNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLDerivedNeighborhoodExhaustion.exists_regularNeighborhood_subset_open
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {N K U C O : Set X} (h : IsPLDerivedNeighborhoodExhaustion (n := 3) N K U)
    (hU : IsOpen U) (hC : IsPolyhedralSphere (n := 3) 1 C) (hCU : C ⊆ U)
    (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ S : Set X, IsLocallyFiniteRegularNeighborhoodOf (n := 3) S C U ∧ S ⊆ O := by
  classical
  obtain ⟨m, T, A, -, hcover, hfin, -, -, hman, -, hmono, -⟩ := h
  let _ : DecidableEq (EuclideanSpace ℝ (Fin m)) := Classical.decEq _
  let Q := T.complex.space ∩ T.map ⁻¹' C
  have hQ : IsPLSphere 1 Q :=
    T.isPLSphere_preimage_of_isPolyhedralSphere A hcover hfin hmono hC hCU
  obtain ⟨R, hR, hnew, hRQ⟩ := T.exists_isSubdivision_restrict_space_finite_change
    A hcover hfin hmono hQ.isPolyhedron inter_subset_left
  let T₁ := T.subdivide R hR
    (T.locallyFinite_of_isSubdivision_of_finite_new_faces hR hnew)
  have hcardT : ∀ s ∈ T.complex.faces, s.card ≤ 3 + 1 := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ hs)
    have : Finite (A i).faces := (hfin i).to_subtype
    exact (hman i).card_le (A i) hi
  have hCc : IsCompact C := by
    obtain ⟨P, -⟩ := hC
    rw [← P.piece.bijOn.image_eq]
    exact P.piece.isPolyhedron_space.isCompact.image_of_continuousOn P.piece.continuousOn
  let W : Bool → Set X := fun b => if b then O else Cᶜ
  have hW : ∀ b, IsOpen (W b) := by
    intro b
    cases b
    · exact hCc.isClosed.isOpen_compl
    · exact hO
  have hUW : U ⊆ ⋃ b, W b := by
    intro x _
    by_cases hxC : x ∈ C
    · exact mem_iUnion.mpr ⟨true, hCO hxC⟩
    · exact mem_iUnion.mpr ⟨false, hxC⟩
  obtain ⟨S, hS, hSLF, hstar⟩ := T₁.exists_isSubdivision_forall_image_subset
    (fun s hs => hR.card_le hcardT hs) W hW hUW
  have hST : IsSubdivision S T.complex := hS.trans hR
  let T₂ := T.subdivide S hST hSLF
  let G := restrict S Q
  have hGspace : G.space = Q := by
    have he := (hS.restrict (restrict R Q) (restrict_faces_subset R Q)).space_eq
    rwa [hRQ] at he
  have hQS : Q ⊆ S.space := inter_subset_left.trans hST.space_eq.symm.subset
  have hGfin : G.faces.Finite := by
    apply (T₂.finite_faces_inter_of_isCompact hQ.isPolyhedron.isCompact hQS).subset
    rintro s ⟨hs, hsc⟩
    have hx : s.centroid ℝ id ∈ convexHull ℝ (s : Set _) :=
      s.centroid_mem_convexHull (S.nonempty_of_mem_faces hs)
    exact ⟨hs, s.centroid ℝ id, hx, hsc hx⟩
  have : Finite G.faces := hGfin.to_subtype
  have hG : IsPLSphere 1 G.space := hGspace.symm ▸ hQ
  have hcardG : ∀ s ∈ G.faces, s.card ≤ 2 := fun s hs => card_le_of_isPLSphere G hG hs
  have hreg := T.isLocallyFiniteRegularNeighborhoodOf_locallyFinite_subdivision
    hU A hcover hfin hmono hman S hST hSLF G (restrict_faces_subset S Q) hcardG
  have himage : T.map '' G.space = C := by
    rw [hGspace]
    change T.map '' (T.complex.space ∩ T.map ⁻¹' C) = C
    rw [image_inter_preimage, T.bijOn.image_eq, inter_eq_right.mpr hCU]
  refine ⟨T.map '' (derivedNeighborhood S G).space, himage ▸ hreg, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  obtain ⟨s, hs, ⟨y, hys, hyG⟩, hzs⟩ := exists_face_meets_of_mem_derivedNeighborhood_space hz
  obtain ⟨b, hb⟩ := hstar s hs
  obtain ⟨v, hv⟩ := S.nonempty_of_mem_faces hs
  have hyW := hb v hv s hs hv (mem_image_of_mem T.map hys)
  have hzW := hb v hv s hs hv (mem_image_of_mem T.map hzs)
  cases b
  · exact (hyW ((hGspace.subset hyG).2)).elim
  · exact hzW

theorem IsPLDerivedNeighborhoodExhaustion.exists_nested_regularNeighborhoods_subset_open
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {N K U C O : Set X} (h : IsPLDerivedNeighborhoodExhaustion (n := 3) N K U)
    (hU : IsOpen U) (hC : IsPolyhedralSphere (n := 3) 1 C) (hCU : C ⊆ U)
    (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ S T : Set X, IsLocallyFiniteRegularNeighborhoodOf (n := 3) S C U ∧
      IsLocallyFiniteRegularNeighborhoodOf (n := 3) T C U ∧ T ⊆ interior S ∧ S ⊆ O := by
  obtain ⟨S, hS, hSO⟩ := h.exists_regularNeighborhood_subset_open hU hC hCU hO hCO
  have hCS : C ⊆ interior S := subset_interior_iff_mem_nhdsSet.mpr hS.mem_nhdsSet
  obtain ⟨T, hT, hTS⟩ :=
    h.exists_regularNeighborhood_subset_open hU hC hCU isOpen_interior hCS
  exact ⟨S, T, hS, hT, hTS, hSO⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SmallRegularNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SmallSolidTorus.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLDerivedNeighborhoodExhaustion.exists_solidTorus_regularNeighborhood_with_circle_levels
    {X ι : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {N K U C O D : Set X} (h : IsPLDerivedNeighborhoodExhaustion (n := 3) N K U)
    (hU : IsOpen U) (hC : IsPolyhedralSphere (n := 3) 1 C)
    (hD : IsPolyhedralBall (n := 3) 3 D) (hDU : D ⊆ U) (hCD : C ⊆ interior D)
    (hO : IsOpen O) (hCO : C ⊆ O) (F : ι → Set X)
    (hF : ∀ i, IsPolyhedralSphere (n := 3) 2 (F i)) (hFU : ∀ i, F i ⊆ U)
    (hCF : ∀ i, C ⊆ F i) :
    ∃ S : Set X, IsLocallyFiniteRegularNeighborhoodOf (n := 3) S C U ∧
      IsTopologicalSolidTorus S ∧ S ⊆ O ∩ interior D ∧
      ∀ i, ∃ (φ : (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ≃ₜ ↥(S ∩ F i)) (t : ℝ),
        t ∈ Ioo (0 : ℝ) 1 ∧ Subtype.val '' (φ '' {p | p.1.2 = t}) = C := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨m, T, A, -, hcover, hfin, -, -, hman, -, hmono, -⟩ := h
  let _ : DecidableEq (EuclideanSpace ℝ (Fin m)) := Classical.decEq _
  have hCU : C ⊆ U := hCD.trans (interior_subset.trans hDU)
  let Q := T.complex.space ∩ T.map ⁻¹' C
  have hQ : IsPLSphere 1 Q :=
    T.isPLSphere_preimage_of_isPolyhedralSphere A hcover hfin hmono hC hCU
  let P := T.complex.space ∩ T.map ⁻¹' D
  have hP : IsPLBall 3 P :=
    T.isPLBall_preimage_of_isPolyhedralBall A hcover hfin hmono hD hDU
  have hQP : Q ⊆ P := inter_subset_inter_right _ (preimage_mono (hCD.trans interior_subset))
  let F' := fun i => T.complex.space ∩ T.map ⁻¹' F i
  have hF' (i) : IsPLSphere 2 (F' i) :=
    T.isPLSphere_preimage_of_isPolyhedralSphere A hcover hfin hmono (hF i) (hFU i)
  let V : Option (Option ι) → Set (EuclideanSpace ℝ (Fin m)) := fun j =>
    match j with
    | none => P
    | some none => Q
    | some (some i) => F' i
  have hVP (j) : IsPolyhedron (V j) := by
    rcases j with _ | (_ | i)
    · exact hP.isPolyhedron
    · exact hQ.isPolyhedron
    · exact (hF' i).isPolyhedron
  have hVT (j) : V j ⊆ T.complex.space := by
    rcases j with _ | (_ | i) <;> exact inter_subset_left
  obtain ⟨R, hR, hnew, hRV⟩ := T.exists_isSubdivision_restrict_family_finite_change
    A hcover hfin hmono Finset.univ V (fun j _ => hVP j) (fun j _ => hVT j)
  have hRP : (restrict R P).space = P := hRV none (Finset.mem_univ _)
  have hRQ : (restrict R Q).space = Q := hRV (some none) (Finset.mem_univ _)
  have hRF (i) : (restrict R (F' i)).space = F' i :=
    hRV (some (some i)) (Finset.mem_univ _)
  let T₁ := T.subdivide R hR
    (T.locallyFinite_of_isSubdivision_of_finite_new_faces hR hnew)
  have hcardT : ∀ s ∈ T.complex.faces, s.card ≤ 3 + 1 := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ hs)
    have : Finite (A i).faces := (hfin i).to_subtype
    exact (hman i).card_le (A i) hi
  have hCc : IsCompact C := by
    obtain ⟨P, -⟩ := hC
    rw [← P.piece.bijOn.image_eq]
    exact P.piece.isPolyhedron_space.isCompact.image_of_continuousOn P.piece.continuousOn
  let W : Bool → Set X := fun b => if b then O ∩ interior D else Cᶜ
  have hW : ∀ b, IsOpen (W b) := by
    intro b
    cases b
    · exact hCc.isClosed.isOpen_compl
    · exact hO.inter isOpen_interior
  have hUW : U ⊆ ⋃ b, W b := by
    intro x _
    by_cases hxC : x ∈ C
    · exact mem_iUnion.mpr ⟨true, hCO hxC, hCD hxC⟩
    · exact mem_iUnion.mpr ⟨false, hxC⟩
  obtain ⟨S, hS, hSLF, hstar⟩ := T₁.exists_isSubdivision_forall_image_subset
    (fun s hs => hR.card_le hcardT hs) W hW hUW
  have hST : IsSubdivision S T.complex := hS.trans hR
  let T₂ := T.subdivide S hST hSLF
  let G := restrict S Q
  have hGspace : G.space = Q := by
    have he := (hS.restrict (restrict R Q) (restrict_faces_subset R Q)).space_eq
    rwa [hRQ] at he
  have hQS : Q ⊆ S.space := inter_subset_left.trans hST.space_eq.symm.subset
  have hGfin : G.faces.Finite := by
    apply (T₂.finite_faces_inter_of_isCompact hQ.isPolyhedron.isCompact hQS).subset
    rintro s ⟨hs, hsc⟩
    have hx : s.centroid ℝ id ∈ convexHull ℝ (s : Set _) :=
      s.centroid_mem_convexHull (S.nonempty_of_mem_faces hs)
    exact ⟨hs, s.centroid ℝ id, hx, hsc hx⟩
  have : Finite G.faces := hGfin.to_subtype
  have hG : IsPLSphere 1 G.space := hGspace.symm ▸ hQ
  have hcardG : ∀ s ∈ G.faces, s.card ≤ 2 := fun s hs => card_le_of_isPLSphere G hG hs
  have hreg := T.isLocallyFiniteRegularNeighborhoodOf_locallyFinite_subdivision
    hU A hcover hfin hmono hman S hST hSLF G (restrict_faces_subset S Q) hcardG
  have himage : T.map '' G.space = C := by
    rw [hGspace]
    change T.map '' (T.complex.space ∩ T.map ⁻¹' C) = C
    rw [image_inter_preimage, T.bijOn.image_eq, inter_eq_right.mpr hCU]
  have hsmall : T.map '' (derivedNeighborhood S G).space ⊆ O ∩ interior D := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨s, hs, ⟨y, hys, hyG⟩, hzs⟩ := exists_face_meets_of_mem_derivedNeighborhood_space hz
    obtain ⟨b, hb⟩ := hstar s hs
    obtain ⟨v, hv⟩ := S.nonempty_of_mem_faces hs
    have hyW := hb v hv s hs hv (mem_image_of_mem T.map hys)
    have hzW := hb v hv s hs hv (mem_image_of_mem T.map hzs)
    cases b
    · exact (hyW ((hGspace.subset hyG).2)).elim
    · exact hzW
  let B := restrict S P
  have hBspace : B.space = P := by
    have he := (hS.restrict (restrict R P) (restrict_faces_subset R P)).space_eq
    rwa [hRP] at he
  have hPS : P ⊆ S.space := inter_subset_left.trans hST.space_eq.symm.subset
  have hBfin : B.faces.Finite := by
    apply (T₂.finite_faces_inter_of_isCompact hP.isPolyhedron.isCompact hPS).subset
    rintro s ⟨hs, hsc⟩
    have hx : s.centroid ℝ id ∈ convexHull ℝ (s : Set _) :=
      s.centroid_mem_convexHull (S.nonempty_of_mem_faces hs)
    exact ⟨hs, s.centroid ℝ id, hx, hsc hx⟩
  have : Finite B.faces := hBfin.to_subtype
  have hBball : IsPLBall 3 B.space := hBspace.symm ▸ hP
  have hGB : G.faces ⊆ B.faces := fun _ hs => ⟨hs.1, hs.2.trans hQP⟩
  have hNB : (derivedNeighborhood S G).space ⊆ B.space := by
    intro x hx
    apply hBspace.symm.subset
    exact ⟨hST.space_eq.subset (derivedNeighborhood_space_subset S G hx),
      (interior_subset : interior D ⊆ D) (hsmall (mem_image_of_mem T.map hx)).2⟩
  have hNspace : (derivedNeighborhood S G).space = (derivedNeighborhood B G).space := by
    have he := derivedNeighborhood_space_inter_subcomplex S B G (restrict_faces_subset S P)
    rwa [inter_eq_left.mpr hNB] at he
  have hsolid : IsTopologicalSolidTorus (derivedNeighborhood S G).space := by
    rw [hNspace]
    exact (isCombinatorialSolidTorus_derivedNeighborhood_circle B G
      hBball.isCombinatorialManifoldWithBoundary hGB hG.isCombinatorialManifold
      hG.isConnected (isOrientable_of_isPLBall hBball)).1
  have hNT : (derivedNeighborhood S G).space ⊆ T.complex.space :=
    (derivedNeighborhood_space_subset S G).trans hST.space_eq.subset
  let f : (derivedNeighborhood S G).space → X := fun x => T.map x
  have hf : IsEmbedding f := T.isEmbedding.comp (IsEmbedding.inclusion hNT)
  have hrange : range f = T.map '' (derivedNeighborhood S G).space := by
    exact (Set.image_eq_range T.map (derivedNeighborhood S G).space).symm
  obtain ⟨φ⟩ := hsolid
  refine ⟨T.map '' (derivedNeighborhood S G).space, himage ▸ hreg,
    ⟨((hf.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm).trans φ⟩, hsmall, ?_⟩
  intro i
  let H := restrict S (F' i)
  have hHspace : H.space = F' i := by
    have he := (hS.restrict (restrict R (F' i)) (restrict_faces_subset R (F' i))).space_eq
    rwa [hRF i] at he
  have hHS : F' i ⊆ S.space := inter_subset_left.trans hST.space_eq.symm.subset
  have hHfin : H.faces.Finite := by
    apply (T₂.finite_faces_inter_of_isCompact (hF' i).isPolyhedron.isCompact hHS).subset
    rintro t ⟨ht, htc⟩
    have hx : t.centroid ℝ id ∈ convexHull ℝ (t : Set _) :=
      t.centroid_mem_convexHull (S.nonempty_of_mem_faces ht)
    exact ⟨ht, t.centroid ℝ id, hx, htc hx⟩
  have : Finite H.faces := hHfin.to_subtype
  have hHsphere : IsPLSphere 2 H.space := hHspace.symm ▸ hF' i
  have hGH : G.faces ⊆ H.faces := by
    intro t ht
    exact ⟨ht.1, fun x hx => ⟨(ht.2 hx).1, hCF i (ht.2 hx).2⟩⟩
  obtain ⟨ψ, t, hψ, ht, hψG⟩ :=
    exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle_level H G
      hHsphere.isCombinatorialManifold hGH hG (isOrientable_of_isPLSphere hHsphere)
  have htrace : (derivedNeighborhood S G).space ∩ F' i =
      (derivedNeighborhood H G).space := by
    have he := derivedNeighborhood_space_inter_subcomplex S H G
      (restrict_faces_subset S (F' i))
    rwa [hHspace] at he
  have htraceT : (derivedNeighborhood H G).space ⊆ T.complex.space := by
    rw [← htrace]
    exact inter_subset_left.trans hNT
  let g : (derivedNeighborhood H G).space → X := fun x => T.map x
  have hg : IsEmbedding g := T.isEmbedding.comp (IsEmbedding.inclusion htraceT)
  have hgimage : T.map '' (derivedNeighborhood H G).space =
      (T.map '' (derivedNeighborhood S G).space) ∩ F i := by
    rw [← htrace]
    apply Subset.antisymm
    · rintro x ⟨z, ⟨hzN, hzF⟩, rfl⟩
      exact ⟨mem_image_of_mem T.map hzN, hzF.2⟩
    · rintro x ⟨⟨z, hzN, rfl⟩, hzF⟩
      exact ⟨z, ⟨hzN, hNT hzN, hzF⟩, rfl⟩
  have hgrange : range g = (T.map '' (derivedNeighborhood S G).space) ∩ F i :=
    (Set.image_eq_range T.map (derivedNeighborhood H G).space).symm.trans hgimage
  let θ := hψ.homeomorph.trans (hg.toHomeomorph.trans (Homeomorph.setCongr hgrange))
  refine ⟨θ, t, ht, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    change T.map (ψ p.1) ∈ C
    exact (hGspace.subset (hψG.subset ⟨p.1, ⟨p.2.1, hp⟩, rfl⟩)).2
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := himage.symm.subset hx
    obtain ⟨p, hp, hpz⟩ := hψG.symm.subset hz
    have hpI : p.2 ∈ Icc (0 : ℝ) 1 := hp.2 ▸ ⟨ht.1.le, ht.2.le⟩
    let p' : stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := ⟨p, hp.1, hpI⟩
    refine ⟨θ p', ⟨p', hp.2, rfl⟩, ?_⟩
    change T.map (ψ p) = x
    rw [hpz]
    exact hzx

theorem IsPLDerivedNeighborhoodExhaustion.exists_solidTorus_regularNeighborhood_with_annular_cores
    {X ι : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {N K U C O D : Set X} (h : IsPLDerivedNeighborhoodExhaustion (n := 3) N K U)
    (hU : IsOpen U) (hC : IsPolyhedralSphere (n := 3) 1 C)
    (hD : IsPolyhedralBall (n := 3) 3 D) (hDU : D ⊆ U) (hCD : C ⊆ interior D)
    (hO : IsOpen O) (hCO : C ⊆ O) (F : ι → Set X)
    (hF : ∀ i, IsPolyhedralSphere (n := 3) 2 (F i)) (hFU : ∀ i, F i ⊆ U)
    (hCF : ∀ i, C ⊆ F i) :
    ∃ S : Set X, IsLocallyFiniteRegularNeighborhoodOf (n := 3) S C U ∧
      IsTopologicalSolidTorus S ∧ S ⊆ O ∩ interior D ∧
      ∀ i, ∃ F₀ F₁ : Set X, IsAnnulusOn (S ∩ F i) F₀ F₁ ∧
        C ⊆ (S ∩ F i) \ (F₀ ∪ F₁) := by
  obtain ⟨S, hS, htS, hSO, hSF⟩ := h.exists_solidTorus_regularNeighborhood_with_circle_levels
    hU hC hD hDU hCD hO hCO F hF hFU hCF
  refine ⟨S, hS, htS, hSO, fun i => ?_⟩
  obtain ⟨φ, t, ht, hlevel⟩ := hSF i
  refine ⟨_, _, isAnnulusOn_of_homeomorph_stdSimplexBoundary_prod φ, ?_⟩
  rw [← hlevel]
  exact annulus_level_subset_sdiff_ends φ ht

theorem IsPLDerivedNeighborhoodExhaustion.exists_solidTorus_regularNeighborhood_with_annular_traces
    {X ι : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {N K U C O D : Set X} (h : IsPLDerivedNeighborhoodExhaustion (n := 3) N K U)
    (hU : IsOpen U) (hC : IsPolyhedralSphere (n := 3) 1 C)
    (hD : IsPolyhedralBall (n := 3) 3 D) (hDU : D ⊆ U) (hCD : C ⊆ interior D)
    (hO : IsOpen O) (hCO : C ⊆ O) (F : ι → Set X)
    (hF : ∀ i, IsPolyhedralSphere (n := 3) 2 (F i)) (hFU : ∀ i, F i ⊆ U)
    (hCF : ∀ i, C ⊆ F i) :
    ∃ S : Set X, IsLocallyFiniteRegularNeighborhoodOf (n := 3) S C U ∧
      IsTopologicalSolidTorus S ∧ S ⊆ O ∩ interior D ∧
      ∀ i, ∃ F₀ F₁ : Set X, IsAnnulusOn (S ∩ F i) F₀ F₁ := by
  obtain ⟨S, hS, htS, hSO, hSF⟩ := h.exists_solidTorus_regularNeighborhood_with_annular_cores
    hU hC hD hDU hCD hO hCO F hF hFU hCF
  refine ⟨S, hS, htS, hSO, fun i => ?_⟩
  obtain ⟨F₀, F₁, hF, -⟩ := hSF i
  exact ⟨F₀, F₁, hF⟩

theorem IsPLDerivedNeighborhoodExhaustion.exists_solidTorus_regularNeighborhood_subset_open
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {N K U C O D : Set X} (h : IsPLDerivedNeighborhoodExhaustion (n := 3) N K U)
    (hU : IsOpen U) (hC : IsPolyhedralSphere (n := 3) 1 C)
    (hD : IsPolyhedralBall (n := 3) 3 D) (hDU : D ⊆ U) (hCD : C ⊆ interior D)
    (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ S : Set X, IsLocallyFiniteRegularNeighborhoodOf (n := 3) S C U ∧
      IsTopologicalSolidTorus S ∧ S ⊆ O ∩ interior D := by
  obtain ⟨S, hS, htS, hSO, -⟩ := h.exists_solidTorus_regularNeighborhood_with_annular_traces
    hU hC hD hDU hCD hO hCO (fun i : Empty => i.elim)
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  exact ⟨S, hS, htS, hSO⟩

theorem IsPLDerivedNeighborhoodExhaustion.exists_nested_regularNeighborhoods_with_annular_traces
    {X ι : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {N K U C O D : Set X} (h : IsPLDerivedNeighborhoodExhaustion (n := 3) N K U)
    (hU : IsOpen U) (hC : IsPolyhedralSphere (n := 3) 1 C)
    (hD : IsPolyhedralBall (n := 3) 3 D) (hDU : D ⊆ U) (hCD : C ⊆ interior D)
    (hO : IsOpen O) (hCO : C ⊆ O) (F : ι → Set X)
    (hF : ∀ i, IsPolyhedralSphere (n := 3) 2 (F i)) (hFU : ∀ i, F i ⊆ U)
    (hCF : ∀ i, C ⊆ F i) :
    ∃ S T : Set X, IsLocallyFiniteRegularNeighborhoodOf (n := 3) S C U ∧
      IsLocallyFiniteRegularNeighborhoodOf (n := 3) T C U ∧
      IsTopologicalSolidTorus S ∧ IsTopologicalSolidTorus T ∧
      T ⊆ interior S ∧ S ⊆ O ∩ interior D ∧
      (∀ i, ∃ F₀ F₁ : Set X, IsAnnulusOn (S ∩ F i) F₀ F₁) ∧
      ∀ i, ∃ F₀ F₁ : Set X, IsAnnulusOn (T ∩ F i) F₀ F₁ := by
  obtain ⟨S, hS, htS, hSO, hSF⟩ :=
    h.exists_solidTorus_regularNeighborhood_with_annular_traces
      hU hC hD hDU hCD hO hCO F hF hFU hCF
  have hCS : C ⊆ interior S := subset_interior_iff_mem_nhdsSet.mpr hS.mem_nhdsSet
  obtain ⟨T, hT, htT, hTS, hTF⟩ := h.exists_solidTorus_regularNeighborhood_with_annular_traces
    hU hC hD hDU hCD isOpen_interior hCS F hF hFU hCF
  exact ⟨S, T, hS, hT, htS, htT, hTS.trans inter_subset_left, hSO, hSF, hTF⟩

theorem IsPLDerivedNeighborhoodExhaustion.exists_nested_solidTorus_regularNeighborhoods
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {N K U C O D : Set X} (h : IsPLDerivedNeighborhoodExhaustion (n := 3) N K U)
    (hU : IsOpen U) (hC : IsPolyhedralSphere (n := 3) 1 C)
    (hD : IsPolyhedralBall (n := 3) 3 D) (hDU : D ⊆ U) (hCD : C ⊆ interior D)
    (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ S T : Set X, IsLocallyFiniteRegularNeighborhoodOf (n := 3) S C U ∧
      IsLocallyFiniteRegularNeighborhoodOf (n := 3) T C U ∧
      IsTopologicalSolidTorus S ∧ IsTopologicalSolidTorus T ∧
      T ⊆ interior S ∧ S ⊆ O ∩ interior D := by
  obtain ⟨S, T, hS, hT, htS, htT, hTS, hSO, -⟩ :=
    h.exists_nested_regularNeighborhoods_with_annular_traces
      hU hC hD hDU hCD hO hCO (fun i : Empty => i.elim)
      (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  exact ⟨S, T, hS, hT, htS, htT, hTS, hSO⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SmallSolidTorus.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedNestedAnnuli.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLDerivedNeighborhoodExhaustion.exists_marked_nested_piercing_annuli
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {N K U C O D F₀ F₁ D₀ D₁ : Set X} (h : IsPLDerivedNeighborhoodExhaustion (n := 3) N K U)
    (hU : IsOpen U) (hC : IsPolyhedralSphere (n := 3) 1 C)
    (hD : IsPolyhedralBall (n := 3) 3 D) (hDU : D ⊆ U) (hCD : C ⊆ interior D)
    (hO : IsOpen O) (hCO : C ⊆ O)
    (hF₀ : IsPolyhedralSphere (n := 3) 2 F₀) (hF₁ : IsPolyhedralSphere (n := 3) 2 F₁)
    (hF₀U : F₀ ⊆ U) (hF₁U : F₁ ⊆ U) (hCF₀ : C ⊆ F₀) (hCF₁ : C ⊆ F₁)
    (hD₀ : IsClosed D₀) (hD₁ : IsClosed D₁)
    (hfront₀ : F₀ ∩ frontier D₁ = C) (hfront₁ : F₁ ∩ frontier D₀ = C)
    (hin₀ : C ⊆ closure (F₀ ∩ interior D₁)) (hout₀ : C ⊆ closure (F₀ \ D₁))
    (hin₁ : C ⊆ closure (F₁ ∩ interior D₀)) (hout₁ : C ⊆ closure (F₁ \ D₀)) :
    ∃ S T A A₀ A₁ B B₀ B₁ L L₀ L₁ : Set X,
      IsLocallyFiniteRegularNeighborhoodOf (n := 3) S C U ∧
      IsLocallyFiniteRegularNeighborhoodOf (n := 3) T C U ∧
      T ⊆ interior S ∧ IsTopologicalSolidTorus S ∧ IsTopologicalSolidTorus T ∧ S ⊆ O ∧
      (A = F₀ ∩ T ∧ IsAnnulusOn A A₀ A₁ ∧ C ⊆ A \ (A₀ ∪ A₁)) ∧
      (B ⊆ F₁ ∧ IsAnnulusOn B B₀ B₁) ∧
      T ∩ F₁ ⊆ B \ (B₀ ∪ B₁) ∧
      (B ⊆ interior S ∧ B₀ ∪ B₁ ⊆ S \ T) ∧
      (IsAnnulusOn L L₀ L₁ ∧ L ⊆ B ∩ interior T) ∧ (C ⊆ L \ (L₀ ∪ L₁)) ∧
      (A₀ ⊆ interior D₁ ∧ A₁ ∩ D₁ = ∅) ∧ IsConnected (B ∩ D₀) ∧ IsConnected (B \ D₀) := by
  have hCne : C.Nonempty := by
    obtain ⟨P, hP⟩ := hC
    obtain ⟨x, hx⟩ := hP.nonempty
    exact ⟨P.piece.map x, P.piece.bijOn.mapsTo hx⟩
  obtain ⟨S, hS, htS, hSO⟩ :=
    h.exists_solidTorus_regularNeighborhood_subset_open hU hC hD hDU hCD hO hCO
  have hCS : C ⊆ interior S := subset_interior_iff_mem_nhdsSet.mpr hS.mem_nhdsSet
  obtain ⟨V, hV, -, hVS, hVB⟩ := h.exists_solidTorus_regularNeighborhood_with_circle_levels
    hU hC hD hDU hCD isOpen_interior hCS (fun _ : Unit => F₁)
    (fun _ => hF₁) (fun _ => hF₁U) (fun _ => hCF₁)
  have hCV : C ⊆ interior V := subset_interior_iff_mem_nhdsSet.mpr hV.mem_nhdsSet
  obtain ⟨φB, tB, htB, hlevelB⟩ := hVB ()
  obtain ⟨B₀, B₁, hB, hCB, -, -, hconn⟩ :=
    exists_isAnnulusOn_of_crossing_trace hD₀ hCne hCV hfront₁ hin₁ hout₁ φB htB hlevelB
  have hBV : B₀ ∪ B₁ ⊆ V ∩ F₁ := union_subset hB.first_subset hB.second_subset
  have hBo : IsOpen (B₀ ∪ B₁)ᶜ :=
    (hB.isCompact_first.isClosed.union hB.isCompact_second.isClosed).isOpen_compl
  have hCO' : C ⊆ interior V ∩ (B₀ ∪ B₁)ᶜ := fun x hx => ⟨hCV hx, (hCB hx).2⟩
  obtain ⟨T, hT, htT, hTV, hTA⟩ := h.exists_solidTorus_regularNeighborhood_with_circle_levels
    hU hC hD hDU hCD (isOpen_interior.inter hBo) hCO' (fun _ : Unit => F₀)
    (fun _ => hF₀) (fun _ => hF₀U) (fun _ => hCF₀)
  have hCT : C ⊆ interior T := subset_interior_iff_mem_nhdsSet.mpr hT.mem_nhdsSet
  obtain ⟨φA, tA, htA, hlevelA⟩ := hTA ()
  obtain ⟨A₀, A₁, hA, hCA, hA₀, hA₁, -⟩ :=
    exists_isAnnulusOn_of_crossing_trace hD₁ hCne hCT hfront₀ hin₀ hout₀ φA htA hlevelA
  obtain ⟨W, -, -, hWT, hWL⟩ := h.exists_solidTorus_regularNeighborhood_with_annular_cores
    hU hC hD hDU hCD isOpen_interior hCT (fun _ : Unit => F₁)
    (fun _ => hF₁) (fun _ => hF₁U) (fun _ => hCF₁)
  obtain ⟨L₀, L₁, hL, hCL⟩ := hWL ()
  have hTS : T ⊆ interior S := fun x hx => (hVS (interior_subset (hTV hx).1.1)).1
  refine ⟨S, T, T ∩ F₀, A₀, A₁, V ∩ F₁, B₀, B₁, W ∩ F₁, L₀, L₁,
    hS, hT, hTS, htS, htT, hSO.trans inter_subset_left,
    ⟨inter_comm _ _, hA, hCA⟩, ⟨inter_subset_right, hB⟩, ?_, ?_, ?_, hCL,
    ⟨hA₀, hA₁⟩, hconn⟩
  · intro x hx
    exact ⟨⟨interior_subset (hTV hx.1).1.1, hx.2⟩, (hTV hx.1).1.2⟩
  · refine ⟨fun x hx => (hVS hx.1).1, fun x hx => ?_⟩
    exact ⟨interior_subset (hVS (hBV hx).1).1, fun hxT => (hTV hxT).1.2 hx⟩
  · refine ⟨hL, fun x hx => ?_⟩
    have hxT : x ∈ interior T := (hWT hx.1).1
    exact ⟨⟨interior_subset (hTV (interior_subset hxT)).1.1, hx.2⟩, hxT⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedNestedAnnuli.lean ======
