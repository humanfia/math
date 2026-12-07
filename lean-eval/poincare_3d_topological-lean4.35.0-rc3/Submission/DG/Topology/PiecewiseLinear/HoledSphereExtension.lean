-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BallComplementFamily.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCollarExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarHoledCollars.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarDiskFamilyMove.lean, DifferentialGeometry/Topology/PiecewiseLinear/HoledDiskBoundaryExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/HoledSphereExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BallComplement
import Submission.DG.Topology.PiecewiseLinear.CircleAnnulusOrientation
import Submission.DG.Topology.PiecewiseLinear.DisjointGluing
import Mathlib.Order.Filter.Finite
import Submission.DG.Topology.PiecewiseLinear.PlanarBoundaryCollars
import Submission.DG.Topology.PiecewiseLinear.PlanarOuterCollar
import Submission.DG.Topology.PiecewiseLinear.PlanarDiskMove
import Submission.DG.Topology.PiecewiseLinear.HandleDecompositionOfEdgeCollars
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscut
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskComplement
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.BallReplacement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BallComplementFamily.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPolyhedron.sdiff_iUnion_interior_of_isPLBall
    {n : ℕ} {ι : Type*} [Finite ι]
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : ι → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hD : IsPolyhedron D) (hH : ∀ i, IsPLBall (n + 1) (H i)) :
    IsPolyhedron (D \ ⋃ i, interior (H i)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hind : ∀ d : Finset ι, IsPolyhedron (D \ ⋃ i ∈ d, interior (H i)) := by
    intro d
    induction d using Finset.induction_on with
    | empty => simpa using hD
    | @insert i d _ ih =>
      rw [Finset.set_biUnion_insert]
      convert ih.sdiff_interior_of_isPLBall (hH i) using 1
      ext x
      simp only [mem_sdiff, mem_union]
      tauto
  simpa only [Finset.mem_univ, iUnion_true] using hind Finset.univ

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BallComplementFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCollarExtension.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_annulus_of_isPLCirclePositive
    {S : Set E} {A : Set F} {ρ : E × ℝ → F} {u : E → E}
    (hS : IsPLSphere 1 S) (hρ : IsPLHomeomorphOn ρ (S ×ˢ Icc (0 : ℝ) 1) A)
    (hu : IsPLHomeomorphOn u S S) (hpos : IsPLCirclePositive S u) :
    ∃ g : F → F, IsPLHomeomorphOn g A A ∧
      (∀ x ∈ S, g (ρ (x, 0)) = ρ (x, 0)) ∧
      (∀ x ∈ S, g (ρ (x, 1)) = ρ (u x, 1)) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1⟩ := isPLPseudoIsotopicToId_of_isPLCirclePositive hS hu hpos
  refine ⟨ρ ∘ Φ ∘ Function.invFunOn ρ (S ×ˢ Icc (0 : ℝ) 1),
    (hρ.symm.trans hΦ).trans hρ, ?_, ?_⟩
  · intro x hx
    change ρ (Φ (Function.invFunOn ρ (S ×ˢ Icc (0 : ℝ) 1) (ρ (x, 0)))) = ρ (x, 0)
    rw [hρ.bijOn.invOn_invFunOn.1 ⟨hx, by norm_num⟩, hΦ0 x hx]
  · intro x hx
    change ρ (Φ (Function.invFunOn ρ (S ×ˢ Icc (0 : ℝ) 1) (ρ (x, 1)))) = ρ (u x, 1)
    rw [hρ.bijOn.invOn_invFunOn.1 ⟨hx, by norm_num⟩, hΦ1 x hx]

theorem exists_isPLHomeomorphOn_of_circle_collars
    {ι : Type*} [Finite ι] {S : ι → Set E} {A : ι → Set F} {B : Set F}
    {ρ : ι → E × ℝ → F} {u : ι → E → E}
    (hS : ∀ i, IsPLSphere 1 (S i)) (hB : IsPolyhedron B)
    (hρ : ∀ i, IsPLHomeomorphOn (ρ i) (S i ×ˢ Icc (0 : ℝ) 1) (A i))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hinter : ∀ i, A i ∩ B ⊆ ρ i '' (S i ×ˢ ({0} : Set ℝ)))
    (hu : ∀ i, IsPLHomeomorphOn (u i) (S i) (S i))
    (hpos : ∀ i, IsPLCirclePositive (S i) (u i)) :
    ∃ g : F → F, IsPLHomeomorphOn g (B ∪ ⋃ i, A i) (B ∪ ⋃ i, A i) ∧
      EqOn g id B ∧
      (∀ i, EqOn g id (ρ i '' (S i ×ˢ ({0} : Set ℝ)))) ∧
      (∀ i x, x ∈ S i → g (ρ i (x, 1)) = ρ i (u i x, 1)) ∧
      ∀ i, g '' A i = A i := by
  classical
  have hA (i : ι) : IsPolyhedron (A i) := by
    rw [← (hρ i).image_eq]
    exact ((hS i).isPolyhedron.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      (hρ i).isPiecewiseAffineOn (hρ i).bijOn.injOn
  have hlocal (i : ι) :=
    exists_isPLHomeomorphOn_annulus_of_isPLCirclePositive (hS i) (hρ i) (hu i) (hpos i)
  choose f hf hf0 hf1 using hlocal
  obtain ⟨q, hq, hqf⟩ :=
    exists_isPLHomeomorphOn_iUnion_of_pairwise_disjoint hA hf hdis hdis
  have hq0 (i : ι) : EqOn q id (ρ i '' (S i ×ˢ ({0} : Set ℝ))) := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht0 : t = 0 := ht
    subst t
    exact (hqf i ((hρ i).bijOn.mapsTo ⟨hx, by norm_num⟩)).trans (hf0 i x hx)
  have hqB : EqOn q id ((⋃ i, A i) ∩ B) := by
    rintro x ⟨hx, hxB⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hq0 i (hinter i ⟨hi, hxB⟩)
  have hidq : EqOn id q (B ∩ ⋃ i, A i) := by
    intro x hx
    exact (hqB ⟨hx.2, hx.1⟩).symm
  obtain ⟨g, hg, hgB, hgq⟩ := exists_isPLHomeomorphOn_union hB (IsPolyhedron.iUnion hA)
    hB.isPLHomeomorphOn_id hq hidq (fun x hx => ⟨x, hx, rfl⟩)
  refine ⟨g, hg, hgB, ?_, ?_, ?_⟩
  · intro i x hx
    have hxA : x ∈ A i := by
      obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hx
      have ht0 : t = 0 := ht
      subst t
      exact (hρ i).bijOn.mapsTo ⟨hy, by norm_num⟩
    exact (hgq (mem_iUnion.mpr ⟨i, hxA⟩)).trans (hq0 i hx)
  · intro i x hx
    have hxA := (hρ i).bijOn.mapsTo (show (x, (1 : ℝ)) ∈ S i ×ˢ Icc (0 : ℝ) 1 from
      ⟨hx, by norm_num⟩)
    exact (hgq (mem_iUnion.mpr ⟨i, hxA⟩)).trans ((hqf i hxA).trans (hf1 i x hx))
  · intro i
    calc
      g '' A i = f i '' A i := image_congr fun x hx =>
        (hgq (mem_iUnion.mpr ⟨i, hx⟩)).trans (hqf i hx)
      _ = A i := (hf i).image_eq

theorem IsPLHomeomorphOn.exists_extension_of_positive_boundary_corrections
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {ι : Type*} [Finite ι] {S : ι → Set E} {A : ι → Set F} {B : Set F} {P : Set D}
    {ρ : ι → E × ℝ → F} {u : ι → E → E} {σ : ι → E → D} {f : D → F}
    (hf : IsPLHomeomorphOn f P (B ∪ ⋃ i, A i))
    (hS : ∀ i, IsPLSphere 1 (S i)) (hB : IsPolyhedron B)
    (hρ : ∀ i, IsPLHomeomorphOn (ρ i) (S i ×ˢ Icc (0 : ℝ) 1) (A i))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hinter : ∀ i, A i ∩ B ⊆ ρ i '' (S i ×ˢ ({0} : Set ℝ)))
    (hu : ∀ i, IsPLHomeomorphOn (u i) (S i) (S i))
    (hpos : ∀ i, IsPLCirclePositive (S i) (u i))
    (hboundary : ∀ i x, x ∈ S i → f (σ i x) = ρ i (x, 1)) :
    ∃ g : D → F, IsPLHomeomorphOn g P (B ∪ ⋃ i, A i) ∧
      EqOn g f (f ⁻¹' B) ∧
      ∀ i x, x ∈ S i → g (σ i x) = ρ i (u i x, 1) := by
  obtain ⟨q, hq, hqB, -, hq1, -⟩ :=
    exists_isPLHomeomorphOn_of_circle_collars hS hB hρ hdis hinter hu hpos
  refine ⟨q ∘ f, hf.trans hq, ?_, ?_⟩
  · intro x hx
    exact hqB hx
  · intro i x hx
    change q (f (σ i x)) = ρ i (u i x, 1)
    rw [hboundary i x hx]
    exact hq1 i x hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCollarExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarHoledCollars.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_boundary_collars_holed_disk
    {ι : Type*} [Finite ι] {D : Set Plane} {H : ι → Set Plane}
    (hD : IsPLBall 2 D) (hH : ∀ i, IsPLBall 2 (H i))
    (hHD : ∀ i, H i ⊆ interior D)
    (hdis : Pairwise fun i j => Disjoint (H i) (H j)) :
    let J : Option ι → Set Plane := fun i => Option.elim i (frontier D) (fun j => frontier (H j))
    ∃ (A : Option ι → Set Plane) (B : Set Plane) (ρ : Option ι → Plane × ℝ → Plane),
      IsPolyhedron B ∧ (D \ ⋃ i, interior (H i)) = B ∪ ⋃ i, A i ∧
      (∀ i, IsPLHomeomorphOn (ρ i) (J i ×ˢ Icc (0 : ℝ) 1) (A i)) ∧
      (∀ i x, x ∈ J i → ρ i (x, 1) = x) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, A i ∩ B ⊆ ρ i '' (J i ×ˢ ({0} : Set ℝ)) := by
  classical
  let J : Option ι → Set Plane := fun i => Option.elim i (frontier D) (fun j => frontier (H j))
  let P := D \ ⋃ i, interior (H i)
  let C : Option ι → Set Plane := fun i => Option.elim i (interior D)ᶜ H
  have hC : ∀ i, IsClosed (C i) := by
    rintro (_ | i)
    · exact isOpen_interior.isClosed_compl
    · exact (hH i).isPolyhedron.isClosed
  have hCd : Pairwise fun i j => Disjoint (C i) (C j) := by
    rintro (_ | i) (_ | j) hne
    · exact (hne rfl).elim
    · exact disjoint_left.mpr fun x hx hy => hx (hHD j hy)
    · exact disjoint_left.mpr fun x hx hy => hy (hHD i hx)
    · exact hdis (fun hij => hne (congrArg some hij))
  have hfilters : Pairwise fun i j => Disjoint (𝓝ˢ (C i)) (𝓝ˢ (C j)) :=
    fun i j hij => disjoint_nhdsSet_nhdsSet (hC i) (hC j) (hCd hij)
  obtain ⟨V, hV, hVdis⟩ := hfilters.exists_mem_filter_of_disjoint
  let U := fun i => interior (V i)
  have hU (i : Option ι) : IsOpen (U i) := isOpen_interior
  have hCU (i : Option ι) : C i ⊆ U i := subset_interior_iff_mem_nhdsSet.mpr (hV i)
  have hUdis : Pairwise fun i j => Disjoint (U i) (U j) :=
    fun i j hij => (hVdis hij).mono interior_subset interior_subset
  have hJC (i : Option ι) : J i ⊆ C i := by
    cases i with
    | none => exact fun _ hx => hx.2
    | some i => exact (hH i).isPolyhedron.isClosed.frontier_subset
  let Q : Option ι → Set Plane := fun i => Option.elim i D (fun j => D \ interior (H j))
  have hlocal (i : Option ι) : ∃ (A R : Set Plane) (ρ : Plane × ℝ → Plane),
      IsPolyhedron A ∧ IsPolyhedron R ∧ A ⊆ U i ∧ Q i = R ∪ A ∧
      IsPLHomeomorphOn ρ (J i ×ˢ Icc (0 : ℝ) 1) A ∧
      (∀ x ∈ J i, ρ (x, 1) = x) ∧
      A ∩ R = ρ '' (J i ×ˢ ({0} : Set ℝ)) := by
    cases i with
    | none =>
      obtain ⟨r, hr⟩ := id hD
      have hUn : U none ∈ 𝓝ˢ[D] (r '' stdSimplexBoundary 2) := by
        rw [hr.image_stdSimplexBoundary]
        exact mem_nhdsSetWithin.mpr
          ⟨U none, hU none, (hJC none).trans (hCU none), inter_subset_left⟩
      obtain ⟨A, R, ρ, hA, hR, hAU, hcover, hρ, hfix, hmeet, -, -⟩ :=
        hr.exists_disk_boundary_collar hUn
      rw [hr.image_stdSimplexBoundary] at hρ hfix hmeet
      exact ⟨A, R, ρ, hA, hR.isPolyhedron, hAU, hcover, hρ, hfix, hmeet⟩
    | some i =>
      obtain ⟨A, R, ρ, hA, hR, hAU, hcover, hρ, hfix, hmeet, -⟩ :=
        hD.exists_outer_boundary_collar (hH i) (hHD i) (hU (some i))
          ((hJC (some i)).trans (hCU (some i)))
      exact ⟨A, R, ρ, hA, hR, hAU.trans inter_subset_left, hcover, hρ, hfix, hmeet⟩
  choose A R ρ hA hR hAU hcover hρ hfix hmeet using hlocal
  have hPQ (i : Option ι) : P ⊆ Q i := by
    cases i with
    | none => exact sdiff_subset
    | some i => exact fun x hx => ⟨hx.1, fun hi => hx.2 (mem_iUnion.mpr ⟨i, hi⟩)⟩
  have hAP (i : Option ι) : A i ⊆ P := by
    intro x hx
    have hxQ : x ∈ Q i := (hcover i).symm ▸ Or.inr hx
    refine ⟨?_, ?_⟩
    · cases i with
      | none => exact hxQ
      | some i => exact hxQ.1
    · intro hxhole
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxhole
      by_cases hij : i = some j
      · subst i
        exact hxQ.2 hj
      · exact disjoint_left.mp (hUdis hij) (hAU i hx)
          (hCU (some j) (interior_subset hj))
  have hAdis : Pairwise fun i j => Disjoint (A i) (A j) :=
    fun i j hij => (hUdis hij).mono (hAU i) (hAU j)
  have hP : IsPolyhedron P := hD.isPolyhedron.sdiff_iUnion_interior_of_isPLBall hH
  let B := closure (P \ ⋃ i, A i)
  have hB : IsPolyhedron B := hP.closure_sdiff (IsPolyhedron.iUnion hA)
  have hBP : B ⊆ P := closure_minimal sdiff_subset hP.isClosed
  have hBR (i : Option ι) : B ⊆ R i := by
    apply closure_minimal _ (hR i).isClosed
    rintro x ⟨hxP, hxA⟩
    exact ((hcover i) ▸ hPQ i hxP).resolve_right fun hi => hxA (mem_iUnion.mpr ⟨i, hi⟩)
  have hPcover : P = B ∪ ⋃ i, A i := by
    apply Subset.antisymm ?_ (union_subset hBP (iUnion_subset hAP))
    intro x hx
    by_cases hxA : x ∈ ⋃ i, A i
    · exact Or.inr hxA
    · exact Or.inl (subset_closure ⟨hx, hxA⟩)
  refine ⟨A, B, ρ, hB, hPcover, hρ, hfix, hAdis, ?_⟩
  intro i x hx
  exact (hmeet i).subset ⟨hx.1, hBR i hx.2⟩

theorem exists_isPLHomeomorphOn_holed_disk_of_positive_boundary_maps
    {ι : Type*} [Finite ι] {D : Set Plane} {H : ι → Set Plane}
    (hD : IsPLBall 2 D) (hH : ∀ i, IsPLBall 2 (H i))
    (hHD : ∀ i, H i ⊆ interior D)
    (hdis : Pairwise fun i j => Disjoint (H i) (H j))
    {u : Option ι → Plane → Plane}
    (hu : ∀ i, IsPLHomeomorphOn (u i)
      (Option.elim i (frontier D) (fun j => frontier (H j)))
      (Option.elim i (frontier D) (fun j => frontier (H j))))
    (hpos : ∀ i, IsPLCirclePositive
      (Option.elim i (frontier D) (fun j => frontier (H j))) (u i)) :
    ∃ g : Plane → Plane,
      IsPLHomeomorphOn g (D \ ⋃ i, interior (H i)) (D \ ⋃ i, interior (H i)) ∧
      ∀ i, EqOn g (u i) (Option.elim i (frontier D) (fun j => frontier (H j))) := by
  let J : Option ι → Set Plane := fun i => Option.elim i (frontier D) (fun j => frontier (H j))
  have hJ : ∀ i, IsPLSphere 1 (J i) := by
    rintro (_ | i)
    · exact hD.isPLSphere_frontier
    · exact (hH i).isPLSphere_frontier
  obtain ⟨A, B, ρ, hB, hcover, hρ, hfix, hAdis, hmeet⟩ :=
    exists_boundary_collars_holed_disk hD hH hHD hdis
  obtain ⟨g, hg, -, -, hgu, -⟩ :=
    exists_isPLHomeomorphOn_of_circle_collars hJ hB hρ hAdis hmeet hu hpos
  refine ⟨g, hcover.symm ▸ hg, ?_⟩
  intro i x hx
  have h := hgu i x hx
  rw [hfix i x hx, hfix i (u i x) ((hu i).bijOn.mapsTo hx)] at h
  exact h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarHoledCollars.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarDiskFamilyMove.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem IsPLBall.isConnected_compl {D : Set Plane} (hD : IsPLBall 2 D) :
    IsConnected Dᶜ := by
  obtain ⟨J, rfl⟩ := exists_polygonalCircle_of_isPLBall_two hD
  have heq : J.closedRegionᶜ = J.exteriorRegion := by
    rw [J.closedRegion_eq_union]
    ext x
    constructor
    · intro hx
      have hxJ : x ∈ J.carrierᶜ := fun h => hx (Or.inr h)
      exact (J.interior_union_exterior.symm ▸ hxJ).resolve_left fun h => hx (Or.inl h)
    · intro hx hxunion
      rcases hxunion with hxI | hxJ
      · exact disjoint_left.mp J.disjoint_interior_exterior hxI hx
      · exact J.interior_union_exterior.subset (Or.inr hx) hxJ
  rw [heq]
  exact J.isConnected_exteriorRegion

theorem isPreconnected_sdiff_iUnion_of_disjoint_isPLBall_two
    {ι : Type*} [Finite ι] {U : Set Plane} {D : ι → Set Plane}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hD : ∀ i, IsPLBall 2 (D i)) (hDU : ∀ i, D i ⊆ U)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) :
    IsPreconnected (U \ ⋃ i, D i) := by
  let C : Option ι → Set Plane := fun i => Option.elim i Uᶜ D
  have hC : ∀ i, IsClosed (C i) := by
    rintro (_ | i)
    · exact hU.isClosed_compl
    · exact (hD i).isPolyhedron.isClosed
  have hCd : Pairwise fun i j => Disjoint (C i) (C j) := by
    rintro (_ | i) (_ | j) hne
    · exact (hne rfl).elim
    · exact disjoint_left.mpr fun x hx hxD => hx (hDU j hxD)
    · exact disjoint_left.mpr fun x hxD hx => hx (hDU i hxD)
    · exact hdis (fun hij => hne (congrArg some hij))
  have hCc : ∀ i, IsPreconnected (C i)ᶜ := by
    rintro (_ | i)
    · change IsPreconnected (Uᶜ)ᶜ
      simpa only [compl_compl] using hconn
    · exact (hD i).isConnected_compl.isPreconnected
  have h := isPreconnected_compl_iUnion_of_isPreconnected_compl hC hCd hCc
  have heq : (⋃ i, C i)ᶜ = U \ ⋃ i, D i := by
    rw [iUnion_option]
    change (Uᶜ ∪ ⋃ i, D i)ᶜ = U \ ⋃ i, D i
    simp only [compl_union, compl_compl, sdiff_eq]
  exact heq ▸ h

theorem exists_isPLHomeomorphOn_map_disk_family_eqOn_compl
    {ι : Type*} [Finite ι] {A B : ι → Set Plane} {U : Set Plane}
    (hA : ∀ i, IsPLBall 2 (A i)) (hB : ∀ i, IsPLBall 2 (B i))
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hAU : ∀ i, A i ⊆ U) (hBU : ∀ i, B i ⊆ U)
    (hAdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hBdis : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ f : Plane ≃ₜ Plane, IsPLHomeomorphOn f univ univ ∧
      EqOn f id Uᶜ ∧ ∀ i, f '' A i = B i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hind : ∀ d : Finset ι, ∃ f : Plane ≃ₜ Plane,
      IsPLHomeomorphOn f univ univ ∧ EqOn f id Uᶜ ∧ ∀ i ∈ d, f '' A i = B i := by
    intro d
    induction d using Finset.induction_on with
    | empty =>
      have hid : IsPiecewiseAffineOn (id : Plane → Plane) univ :=
        isPiecewiseAffineOn_id isOpen_univ
      refine ⟨Homeomorph.refl Plane, ⟨bijOn_id univ, hid, ?_⟩,
        fun _ _ => rfl, fun i hi => (Finset.notMem_empty i hi).elim⟩
      exact hid.congr fun _ hx => (bijOn_id univ).invOn_invFunOn.1 hx
    | @insert i d hi ih =>
      obtain ⟨f, hf, hfix, hmatch⟩ := ih
      let V : Set Plane := U \ ⋃ j : d, B j
      have hV : IsOpen V :=
        hU.sdiff (isClosed_iUnion_of_finite fun j : d => (hB j).isPolyhedron.isClosed)
      have hVconn : IsPreconnected V :=
        isPreconnected_sdiff_iUnion_of_disjoint_isPLBall_two hU hconn
          (fun j : d => hB j) (fun j : d => hBU j)
          (fun j k hjk => hBdis (fun hjk' => hjk (Subtype.ext hjk')))
      have hfU : f '' U = U := by
        have hcompl : f '' Uᶜ = Uᶜ := hfix.image_eq.trans (image_id _)
        have h := f.image_compl Uᶜ
        simpa only [compl_compl, hcompl] using h
      have hAi : IsPLBall 2 (f '' A i) :=
        (hA i).of_isPLHomeomorphOn (hf.restrict (hA i).isPolyhedron (subset_univ _))
      have hAiV : f '' A i ⊆ V := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨hfU.subset ⟨x, hAU i hx, rfl⟩, ?_⟩
        intro hmem
        obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
        obtain ⟨y, hy, heq⟩ := (hmatch j j.2).symm ▸ hj
        have hyx : y = x := f.injective heq
        exact disjoint_left.mp (hAdis (Ne.symm (ne_of_mem_of_not_mem j.2 hi))) hx (hyx ▸ hy)
      have hBiV : B i ⊆ V := by
        intro x hx
        refine ⟨hBU i hx, ?_⟩
        intro hmem
        obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
        exact disjoint_left.mp (hBdis (Ne.symm (ne_of_mem_of_not_mem j.2 hi))) hx hj
      obtain ⟨g, hg, hgfix, hgmatch⟩ :=
        exists_isPLHomeomorphOn_map_disk_eqOn_compl hAi (hB i) hV hVconn hAiV hBiV
      refine ⟨f.trans g, hf.trans hg, ?_, ?_⟩
      · intro x hx
        change g (f x) = x
        rw [hfix hx]
        exact hgfix (fun hxV => hx hxV.1)
      · intro j hj
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          exact (image_comp g f (A i)).trans hgmatch
        · have hgB : EqOn g id (B j) := by
            intro x hx
            exact hgfix (fun hxV => hxV.2 (mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩))
          change (g ∘ f) '' A j = B j
          rw [image_comp, hmatch j hj]
          exact hgB.image_eq.trans (image_id _)
  obtain ⟨f, hf, hfix, hmatch⟩ := hind Finset.univ
  exact ⟨f, hf, hfix, fun i => hmatch i (Finset.mem_univ i)⟩

theorem exists_isPLHomeomorphOn_holed_disk_eqOn_outer_boundary
    {ι : Type*} [Finite ι] {D D' : Set Plane} {A B : ι → Set Plane} {φ : Plane → Plane}
    (hD : IsPLBall 2 D) (hD' : IsPLBall 2 D')
    (hA : ∀ i, IsPLBall 2 (A i)) (hB : ∀ i, IsPLBall 2 (B i))
    (hAD : ∀ i, A i ⊆ interior D) (hBD : ∀ i, B i ⊆ interior D')
    (hAdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hBdis : Pairwise fun i j => Disjoint (B i) (B j))
    (hφ : IsPLHomeomorphOn φ (frontier D) (frontier D')) :
    ∃ f : Plane → Plane, IsPLHomeomorphOn f D D' ∧
      IsPLHomeomorphOn f (D \ ⋃ i, interior (A i)) (D' \ ⋃ i, interior (B i)) ∧
      EqOn f φ (frontier D) ∧
      ∀ i, f '' A i = B i ∧ f '' frontier (A i) = frontier (B i) := by
  obtain ⟨r, hr⟩ := id hD
  obtain ⟨r', hr'⟩ := id hD'
  have hφ' : IsPLHomeomorphOn φ (r '' stdSimplexBoundary 2) (r' '' stdSimplexBoundary 2) := by
    rwa [hr.image_stdSimplexBoundary, hr'.image_stdSimplexBoundary]
  obtain ⟨q, hq, hqφ⟩ := exists_isPLHomeomorphOn_of_stdSimplexBoundary hr hr' hφ'
  rw [hr.image_stdSimplexBoundary] at hqφ
  have hAq (i : ι) : IsPLBall 2 (q '' A i) :=
    (hA i).of_isPLHomeomorphOn
      (hq.restrict (hA i).isPolyhedron ((hAD i).trans interior_subset))
  have hAqD (i : ι) : q '' A i ⊆ interior D' :=
    (image_mono (hAD i)).trans (hq.image_interior rfl).subset
  have hAqdis : Pairwise fun i j => Disjoint (q '' A i) (q '' A j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hyx : y = x :=
      hq.bijOn.injOn (interior_subset (hAD j hy)) (interior_subset (hAD i hx)) heq
    exact disjoint_left.mp (hAdis hij) hx (hyx ▸ hy)
  obtain ⟨g, hg, hgfix, hgmatch⟩ := exists_isPLHomeomorphOn_map_disk_family_eqOn_compl
    hAq hB isOpen_interior hD'.isConnected_interior.isPreconnected hAqD hBD hAqdis hBdis
  have hgD : g '' D' = D' := by
    have hcompl : g '' (interior D')ᶜ = (interior D')ᶜ :=
      hgfix.image_eq.trans (image_id _)
    have hinterior : g '' interior D' = interior D' := by
      have h := g.image_compl (interior D')ᶜ
      simpa only [compl_compl, hcompl] using h
    rw [← hD'.closure_interior, g.image_closure, hinterior]
  have hgD' : IsPLHomeomorphOn g D' D' := by
    have h := hg.restrict hD'.isPolyhedron (subset_univ D')
    rwa [hgD] at h
  let f := g ∘ q
  have hf : IsPLHomeomorphOn f D D' := hq.trans hgD'
  have hmatch (i : ι) : f '' A i = B i := (image_comp g q (A i)).trans (hgmatch i)
  have hfi (i : ι) : IsPLHomeomorphOn f (A i) (B i) := by
    rw [← hmatch i]
    exact hf.restrict (hA i).isPolyhedron ((hAD i).trans interior_subset)
  have hinner : f '' (⋃ i, interior (A i)) = ⋃ i, interior (B i) := by
    rw [image_iUnion]
    congr 1
    funext i
    exact (hfi i).image_interior rfl
  have himage : f '' (D \ ⋃ i, interior (A i)) = D' \ ⋃ i, interior (B i) := by
    rw [hf.bijOn.injOn.image_sdiff_subset
      (iUnion_subset fun i => interior_subset.trans ((hAD i).trans interior_subset)),
      hf.image_eq, hinner]
  have hholes := hf.restrict (hD.isPolyhedron.sdiff_iUnion_interior_of_isPLBall hA) sdiff_subset
  rw [himage] at hholes
  refine ⟨f, hf, hholes, ?_, fun i => ⟨hmatch i, ?_⟩⟩
  · intro x hx
    have hqx : q x ∈ frontier D' := by
      rw [hqφ hx]
      exact hφ.bijOn.mapsTo hx
    exact (hgfix hqx.2).trans (hqφ hx)
  · exact (hfi i).image_frontier rfl (hA i).isPolyhedron.isClosed (hB i).isPolyhedron.isClosed

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarDiskFamilyMove.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HoledDiskBoundaryExtension.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem isPLCirclePositive_of_eqOn {S : Set Plane} {u v : Plane → Plane}
    (hu : IsPLCirclePositive S u) (hvu : EqOn v u S) : IsPLCirclePositive S v := by
  obtain ⟨c, hc, hcb, hcu⟩ := hu
  refine ⟨c, hc, hcb, hcu.congr fun t => ?_⟩
  change Function.invFunOn c univ (v (c t)) = Function.invFunOn c univ (u (c t))
  rw [hvu (hcb.mapsTo (mem_univ t))]

private theorem invFunOn_eqOn_image_of_subset {D A : Set Plane} {f : Plane → Plane}
    (hf : InjOn f D) (hAD : A ⊆ D) :
    EqOn (Function.invFunOn f D) (Function.invFunOn f A) (f '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [hf.leftInvOn_invFunOn (hAD hx), (hf.mono hAD).leftInvOn_invFunOn hx]

theorem IsPLHomeomorphOn.exists_holed_disk_extension_of_positive_boundary_corrections
    {ι : Type*} [Finite ι] {D D' : Set Plane} {A B : ι → Set Plane}
    {f : Plane → Plane} {ψ : ι → Plane → Plane}
    (hf : IsPLHomeomorphOn f D D') (hD : IsPLBall 2 D) (hD' : IsPLBall 2 D')
    (hA : ∀ i, IsPLBall 2 (A i)) (hB : ∀ i, IsPLBall 2 (B i))
    (hAD : ∀ i, A i ⊆ D) (hBD : ∀ i, B i ⊆ interior D')
    (hBdis : Pairwise fun i j => Disjoint (B i) (B j))
    (hmatch : ∀ i, f '' A i = B i)
    (hψ : ∀ i, IsPLHomeomorphOn (ψ i) (frontier (A i)) (frontier (B i)))
    (hpos : ∀ i, IsPLCirclePositive (frontier (B i)) (ψ i ∘ Function.invFunOn f D)) :
    ∃ g : Plane → Plane,
      IsPLHomeomorphOn g (D \ ⋃ i, interior (A i)) (D' \ ⋃ i, interior (B i)) ∧
      EqOn g f (frontier D) ∧ ∀ i, EqOn g (ψ i) (frontier (A i)) := by
  have hfi (i : ι) : IsPLHomeomorphOn f (A i) (B i) := by
    rw [← hmatch i]
    exact hf.restrict (hA i).isPolyhedron (hAD i)
  have hfront (i : ι) : f '' frontier (A i) = frontier (B i) :=
    (hfi i).image_frontier rfl (hA i).isPolyhedron.isClosed (hB i).isPolyhedron.isClosed
  have hfinv (i : ι) :
      IsPLHomeomorphOn (Function.invFunOn f D) (frontier (B i)) (frontier (A i)) := by
    have himage : Function.invFunOn f D '' frontier (B i) = frontier (A i) := by
      rw [← hfront i]
      exact hf.bijOn.injOn.invFunOn_image ((hA i).isPolyhedron.isClosed.frontier_subset.trans
        (hAD i))
    have h := hf.symm.restrict (hB i).isPLSphere_frontier.isPolyhedron
      ((hB i).isPolyhedron.isClosed.frontier_subset.trans ((hBD i).trans interior_subset))
    rwa [himage] at h
  let u : Option ι → Plane → Plane :=
    fun i => Option.elim i id (fun j => ψ j ∘ Function.invFunOn f D)
  have hu : ∀ i, IsPLHomeomorphOn (u i)
      (Option.elim i (frontier D') (fun j => frontier (B j)))
      (Option.elim i (frontier D') (fun j => frontier (B j))) := by
    rintro (_ | i)
    · exact hD'.isPLSphere_frontier.isPolyhedron.isPLHomeomorphOn_id
    · exact (hfinv i).trans (hψ i)
  have hupos : ∀ i, IsPLCirclePositive
      (Option.elim i (frontier D') (fun j => frontier (B j))) (u i) := by
    rintro (_ | i)
    · exact isPLCirclePositive_id hD'.isPLSphere_frontier
    · exact hpos i
  obtain ⟨q, hq, hqbd⟩ :=
    exists_isPLHomeomorphOn_holed_disk_of_positive_boundary_maps hD' hB hBD hBdis hu hupos
  have hinner : f '' (⋃ i, interior (A i)) = ⋃ i, interior (B i) := by
    rw [image_iUnion]
    congr 1
    funext i
    exact (hfi i).image_interior rfl
  have himage : f '' (D \ ⋃ i, interior (A i)) = D' \ ⋃ i, interior (B i) := by
    rw [hf.bijOn.injOn.image_sdiff_subset
      (iUnion_subset fun i => interior_subset.trans (hAD i)), hf.image_eq, hinner]
  have hholes := hf.restrict
    (hD.isPolyhedron.sdiff_iUnion_interior_of_isPLBall hA) sdiff_subset
  rw [himage] at hholes
  refine ⟨q ∘ f, hholes.trans hq, ?_, ?_⟩
  · intro x hx
    have hfx : f x ∈ frontier D' :=
      (hf.image_frontier rfl hD.isPolyhedron.isClosed hD'.isPolyhedron.isClosed).subset
        ⟨x, hx, rfl⟩
    exact hqbd none hfx
  · intro i x hx
    change q (f x) = ψ i x
    rw [hqbd (some i) ((hfront i).subset ⟨x, hx, rfl⟩)]
    change ψ i (Function.invFunOn f D (f x)) = ψ i x
    rw [hf.bijOn.invOn_invFunOn.1 (hAD i ((hA i).isPolyhedron.isClosed.frontier_subset hx))]

theorem exists_isPLHomeomorphOn_holed_disk_with_boundary_extension
    {ι : Type*} [Finite ι] {D D' : Set Plane} {A B : ι → Set Plane} {φ : Plane → Plane}
    (hD : IsPLBall 2 D) (hD' : IsPLBall 2 D')
    (hA : ∀ i, IsPLBall 2 (A i)) (hB : ∀ i, IsPLBall 2 (B i))
    (hAD : ∀ i, A i ⊆ interior D) (hBD : ∀ i, B i ⊆ interior D')
    (hAdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hBdis : Pairwise fun i j => Disjoint (B i) (B j))
    (hφ : IsPLHomeomorphOn φ (frontier D) (frontier D')) :
    ∃ f : Plane → Plane, IsPLHomeomorphOn f D D' ∧ EqOn f φ (frontier D) ∧
      (∀ i, f '' A i = B i) ∧
      ∀ ψ : ι → Plane → Plane,
        (∀ i, IsPLHomeomorphOn (ψ i) (frontier (A i)) (frontier (B i))) →
        (∀ i, IsPLCirclePositive (frontier (B i))
          (ψ i ∘ Function.invFunOn f (frontier (A i)))) →
        ∃ g : Plane → Plane,
          IsPLHomeomorphOn g (D \ ⋃ i, interior (A i)) (D' \ ⋃ i, interior (B i)) ∧
          EqOn g φ (frontier D) ∧ ∀ i, EqOn g (ψ i) (frontier (A i)) := by
  obtain ⟨f, hf, -, hfφ, hmatch⟩ :=
    exists_isPLHomeomorphOn_holed_disk_eqOn_outer_boundary
      hD hD' hA hB hAD hBD hAdis hBdis hφ
  refine ⟨f, hf, hfφ, fun i => (hmatch i).1, ?_⟩
  intro ψ hψ hpos
  have hcorrection (i : ι) :
      IsPLCirclePositive (frontier (B i)) (ψ i ∘ Function.invFunOn f D) := by
    apply isPLCirclePositive_of_eqOn (hpos i)
    intro y hy
    have hsub : frontier (A i) ⊆ D :=
      (hA i).isPolyhedron.isClosed.frontier_subset.trans ((hAD i).trans interior_subset)
    have hinv := invFunOn_eqOn_image_of_subset hf.bijOn.injOn hsub
    change ψ i (Function.invFunOn f D y) = ψ i (Function.invFunOn f (frontier (A i)) y)
    rw [hinv ((hmatch i).2.symm ▸ hy)]
  obtain ⟨g, hg, hgf, hgψ⟩ := hf.exists_holed_disk_extension_of_positive_boundary_corrections
    hD hD' hA hB (fun i => (hAD i).trans interior_subset) hBD hBdis
    (fun i => (hmatch i).1) hψ hcorrection
  exact ⟨g, hg, hgf.trans hfφ, hgψ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HoledDiskBoundaryExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HoledSphereExtension.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

section Positivity

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem IsPLCirclePositive.of_eqOn {S : Set E} {u v : E → E}
    (hu : IsPLCirclePositive S u) (hvu : EqOn v u S) : IsPLCirclePositive S v := by
  obtain ⟨c, hc, hcb, hcu⟩ := hu
  refine ⟨c, hc, hcb, hcu.congr fun t => ?_⟩
  change Function.invFunOn c univ (v (c t)) = Function.invFunOn c univ (u (c t))
  rw [hvu (hcb.mapsTo (mem_univ t))]

theorem IsPLCirclePositive.conj {S : Set E} {S' : Set F} {u : E → E} {h : E → F}
    (hu : IsPLCirclePositive S u) (hmu : MapsTo u S S) (hh : ContinuousOn h S)
    (hbij : BijOn h S S') :
    IsPLCirclePositive S' (h ∘ u ∘ Function.invFunOn h S) := by
  obtain ⟨g, hgc, hgb, hlift⟩ := hu
  have hg' : BijOn (h ∘ g) univ S' := hbij.comp hgb
  have hmap : MapsTo (h ∘ u ∘ Function.invFunOn h S) S' S' := fun y hy =>
    hbij.mapsTo (hmu (hbij.surjOn.mapsTo_invFunOn hy))
  refine ⟨h ∘ g, hh.comp_continuous hgc fun θ => hgb.mapsTo (mem_univ θ), hg', ?_⟩
  refine hlift.congr fun θ => ?_
  apply hg'.injOn (mem_univ _) (mem_univ _)
  rw [circleConj_spec hg' hmap θ]
  change h (u (Function.invFunOn h S (h (g θ)))) = h (g (circleConj g u θ))
  rw [circleConj_spec hgb hmu θ, hbij.invOn_invFunOn.1 (hgb.mapsTo (mem_univ θ))]

end Positivity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsPLSphere.exists_holed_chart {ι : Type*} {S : Set E} (hS : IsPLSphere 2 S)
    {D : ι → Set E} {q : ι → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i)) (hDS : ∀ i, D i ⊆ S)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (i₀ : ι) :
    ∃ (χ : E → Plane) (Δ : Set Plane), IsPLBall 2 Δ ∧
      IsPLHomeomorphOn χ (S \ (D i₀ \ q i₀ '' stdSimplexBoundary 2)) Δ ∧
      χ '' (q i₀ '' stdSimplexBoundary 2) = frontier Δ ∧
      ∀ i, i ≠ i₀ → D i ⊆ S \ (D i₀ \ q i₀ '' stdSimplexBoundary 2) ∧
        χ '' D i ⊆ interior Δ ∧ IsPLHomeomorphOn χ (D i) (χ '' D i) ∧
        χ '' (q i '' stdSimplexBoundary 2) = frontier (χ '' D i) := by
  classical
  have hD₀ : IsPLBall 2 (D i₀) := ⟨q i₀, hq i₀⟩
  have hcl := hS.closure_sdiff_eq_sdiff_image_stdSimplexBoundary (hq i₀) (hDS i₀)
  obtain ⟨u, hu⟩ := hS.isPLBall_closure_sdiff hD₀ (hDS i₀)
  have hJ := hS.image_stdSimplexBoundary_complement hD₀ (hDS i₀) hu
  have hJ₀ := hS.inter_closure_sdiff_eq_image_stdSimplexBoundary (hq i₀) (hDS i₀)
  have hubd : u '' stdSimplexBoundary 2 = q i₀ '' stdSimplexBoundary 2 := by
    rw [hJ, inter_comm, hJ₀]
  rw [hcl] at hu
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (by simp : Module.finrank ℝ Plane = 1 + 1) (0 : Plane)
    (Filter.univ_mem : univ ∈ nhds (0 : Plane))
  obtain ⟨v, hv⟩ : IsPLBall 2 (convexHull ℝ (T : Set Plane)) :=
    isPLBall_convexHull_of_affineIndependent T hT hcard
  set C := S \ (D i₀ \ q i₀ '' stdSimplexBoundary 2) with hCdef
  set Δ := convexHull ℝ (T : Set Plane) with hΔdef
  have hχ : IsPLHomeomorphOn (v ∘ Function.invFunOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))) C Δ :=
    hu.symm.trans hv
  have hbd : stdSimplexBoundary 2 ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := fun x hx => hx.1
  have hfront : (v ∘ Function.invFunOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))) ''
      (q i₀ '' stdSimplexBoundary 2) = frontier Δ := by
    rw [← hubd, image_comp, hu.bijOn.injOn.invFunOn_image hbd]
    exact hv.image_stdSimplexBoundary_eq_frontier (n := 1)
  have hc₀C : q i₀ '' stdSimplexBoundary 2 ⊆ C := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hDS i₀ ((hq i₀).bijOn.mapsTo hy.1), fun h => h.2 ⟨y, hy, rfl⟩⟩
  refine ⟨v ∘ Function.invFunOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)), Δ, ⟨v, hv⟩, hχ, hfront, ?_⟩
  intro i hi
  have hDiC : D i ⊆ C := fun x hx =>
    ⟨hDS i hx, fun h => disjoint_left.mp (hdis hi) hx h.1⟩
  have hχi := hχ.restrict (IsPLBall.isPolyhedron ⟨q i, hq i⟩) hDiC
  refine ⟨hDiC, ?_, hχi, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hmem : (v ∘ Function.invFunOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))) x ∈ Δ :=
      hχ.bijOn.mapsTo (hDiC hx)
    by_contra hint
    have hfr : (v ∘ Function.invFunOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))) x ∈ frontier Δ :=
      ⟨subset_closure hmem, hint⟩
    rw [← hfront] at hfr
    obtain ⟨y, hy, hyx⟩ := hfr
    have hyx' := hχ.bijOn.injOn (hc₀C hy) (hDiC hx) hyx
    obtain ⟨z, hz, rfl⟩ := hy
    exact disjoint_left.mp (hdis hi) hx (hyx' ▸ (hq i₀).bijOn.mapsTo hz.1)
  · have h := ((hq i).trans hχi).image_stdSimplexBoundary_eq_frontier (n := 1)
    rwa [image_comp] at h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem image_sdiff_iUnion_sdiff_eq {ι : Type*} {S C : Set E} {Δ : Set Plane} {χ : E → Plane}
    {D c : ι → Set E} (i₀ : ι) (hχ : BijOn χ C Δ) (hC : C = S \ (D i₀ \ c i₀))
    (hDC : ∀ i, i ≠ i₀ → D i ⊆ C) (hcD : ∀ i, c i ⊆ D i)
    (hint : ∀ i, i ≠ i₀ → interior (χ '' D i) = χ '' D i \ χ '' c i) :
    χ '' (S \ ⋃ i, (D i \ c i)) = Δ \ ⋃ k : {i // i ≠ i₀}, interior (χ '' D k) ∧
      S \ ⋃ i, (D i \ c i) ⊆ C := by
  have hsub : S \ ⋃ i, (D i \ c i) ⊆ C := by
    rintro x ⟨hxS, hx⟩
    rw [hC]
    exact ⟨hxS, fun h => hx (mem_iUnion.mpr ⟨i₀, h⟩)⟩
  refine ⟨Subset.antisymm ?_ ?_, hsub⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hχ.mapsTo (hsub hx), ?_⟩
    simp only [mem_iUnion, not_exists]
    intro k hk
    rw [hint k.1 k.2] at hk
    obtain ⟨⟨y, hy, hyx⟩, hnc⟩ := hk
    have hxy : y = x := hχ.injOn (hDC k.1 k.2 hy) (hsub hx) hyx
    subst hxy
    exact hx.2 (mem_iUnion.mpr ⟨k.1, hy, fun hyc => hnc ⟨y, hyc, rfl⟩⟩)
  · rintro z ⟨hzΔ, hz⟩
    obtain ⟨x, hxC, rfl⟩ := hχ.surjOn hzΔ
    have hxC' : x ∈ S \ (D i₀ \ c i₀) := hC ▸ hxC
    refine ⟨x, ⟨hxC'.1, ?_⟩, rfl⟩
    simp only [mem_iUnion, not_exists]
    intro i hi
    by_cases hii : i = i₀
    · subst hii
      exact hxC'.2 hi
    · refine hz (mem_iUnion.mpr ⟨⟨i, hii⟩, ?_⟩)
      rw [hint i hii]
      refine ⟨⟨x, hi.1, rfl⟩, fun ⟨y, hy, hyx⟩ => hi.2 ?_⟩
      have hyx' := hχ.injOn (hDC i hii (hcD i hy)) hxC hyx
      exact hyx' ▸ hy

theorem IsPLSphere.exists_isPLHomeomorphOn_holed {ι : Type*} [Finite ι]
    {S : Set E} {S' : Set F} (hS : IsPLSphere 2 S) (hS' : IsPLSphere 2 S')
    {D : ι → Set E} {D' : ι → Set F} {q : ι → (Fin 3 → ℝ) → E} {q' : ι → (Fin 3 → ℝ) → F}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hq' : ∀ i, IsPLHomeomorphOn (q' i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D' i))
    (hDS : ∀ i, D i ⊆ S) (hD'S' : ∀ i, D' i ⊆ S')
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hdis' : Pairwise fun i j => Disjoint (D' i) (D' j)) (i₀ : ι) {φ : E → F}
    (hφ : IsPLHomeomorphOn φ (q i₀ '' stdSimplexBoundary 2) (q' i₀ '' stdSimplexBoundary 2)) :
    ∃ G₀ : E → F,
      IsPLHomeomorphOn G₀ (S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2))
        (S' \ ⋃ i, (D' i \ q' i '' stdSimplexBoundary 2)) ∧
      EqOn G₀ φ (q i₀ '' stdSimplexBoundary 2) ∧
      (∀ i, G₀ '' (q i '' stdSimplexBoundary 2) = q' i '' stdSimplexBoundary 2) ∧
      ∀ ψ : ι → E → F,
        (∀ i, i ≠ i₀ → IsPLHomeomorphOn (ψ i) (q i '' stdSimplexBoundary 2)
          (q' i '' stdSimplexBoundary 2)) →
        (∀ i, i ≠ i₀ → IsPLCirclePositive (q' i '' stdSimplexBoundary 2)
          (ψ i ∘ Function.invFunOn G₀ (q i '' stdSimplexBoundary 2))) →
        ∃ G : E → F,
          IsPLHomeomorphOn G (S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2))
            (S' \ ⋃ i, (D' i \ q' i '' stdSimplexBoundary 2)) ∧
          EqOn G φ (q i₀ '' stdSimplexBoundary 2) ∧
          ∀ i, i ≠ i₀ → EqOn G (ψ i) (q i '' stdSimplexBoundary 2) := by
  classical
  obtain ⟨χ, Δ, hΔ, hχ, hχ0, hχi⟩ := hS.exists_holed_chart hq hDS hdis i₀
  obtain ⟨χ', Δ', hΔ', hχ', hχ'0, hχ'i⟩ := hS'.exists_holed_chart hq' hD'S' hdis' i₀
  have hcD : ∀ i, q i '' stdSimplexBoundary 2 ⊆ D i := fun i => by
    rintro _ ⟨y, hy, rfl⟩
    exact (hq i).bijOn.mapsTo hy.1
  have hc'D' : ∀ i, q' i '' stdSimplexBoundary 2 ⊆ D' i := fun i => by
    rintro _ ⟨y, hy, rfl⟩
    exact (hq' i).bijOn.mapsTo hy.1
  have hcS : ∀ i, q i '' stdSimplexBoundary 2 ⊆ S \ (D i₀ \ q i₀ '' stdSimplexBoundary 2) := by
    intro i x hx
    by_cases hi : i = i₀
    · subst hi
      exact ⟨hDS i (hcD i hx), fun h => h.2 hx⟩
    · exact (hχi i hi).1 (hcD i hx)
  have hc'S' : ∀ i, q' i '' stdSimplexBoundary 2 ⊆
      S' \ (D' i₀ \ q' i₀ '' stdSimplexBoundary 2) := by
    intro i x hx
    by_cases hi : i = i₀
    · subst hi
      exact ⟨hD'S' i (hc'D' i hx), fun h => h.2 hx⟩
    · exact (hχ'i i hi).1 (hc'D' i hx)
  have hcpoly : ∀ i, IsPolyhedron (q i '' stdSimplexBoundary 2) := fun i =>
    ((hq i).isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron
  have hc'poly : ∀ i, IsPolyhedron (q' i '' stdSimplexBoundary 2) := fun i =>
    ((hq' i).isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron
  have hintA : ∀ i, i ≠ i₀ → interior (χ '' D i) =
      χ '' D i \ χ '' (q i '' stdSimplexBoundary 2) := by
    intro i hi
    have hcl : IsClosed (χ '' D i) :=
      (IsPLBall.of_isPLHomeomorphOn ⟨q i, hq i⟩ (hχi i hi).2.2.1).isPolyhedron.isClosed
    rw [(hχi i hi).2.2.2, hcl.frontier_eq, sdiff_sdiff_right_self,
      inter_eq_right.mpr interior_subset]
  have hintB : ∀ i, i ≠ i₀ → interior (χ' '' D' i) =
      χ' '' D' i \ χ' '' (q' i '' stdSimplexBoundary 2) := by
    intro i hi
    have hcl : IsClosed (χ' '' D' i) :=
      (IsPLBall.of_isPLHomeomorphOn ⟨q' i, hq' i⟩ (hχ'i i hi).2.2.1).isPolyhedron.isClosed
    rw [(hχ'i i hi).2.2.2, hcl.frontier_eq, sdiff_sdiff_right_self,
      inter_eq_right.mpr interior_subset]
  obtain ⟨hPeq, hPC⟩ := image_sdiff_iUnion_sdiff_eq (S := S) i₀ hχ.bijOn rfl
    (fun i hi => (hχi i hi).1) hcD hintA
  obtain ⟨hP'eq, hP'C'⟩ := image_sdiff_iUnion_sdiff_eq (S := S') i₀ hχ'.bijOn rfl
    (fun i hi => (hχ'i i hi).1) hc'D' hintB
  let A : {i // i ≠ i₀} → Set Plane := fun k => χ '' D k.1
  let B : {i // i ≠ i₀} → Set Plane := fun k => χ' '' D' k.1
  have hA : ∀ k, IsPLBall 2 (A k) := fun k =>
    IsPLBall.of_isPLHomeomorphOn ⟨q k.1, hq k.1⟩ (hχi k.1 k.2).2.2.1
  have hB : ∀ k, IsPLBall 2 (B k) := fun k =>
    IsPLBall.of_isPLHomeomorphOn ⟨q' k.1, hq' k.1⟩ (hχ'i k.1 k.2).2.2.1
  have hAdis : Pairwise fun k l => Disjoint (A k) (A l) := by
    intro k l hkl
    exact (hdis fun h => hkl (Subtype.ext h)).image hχ.bijOn.injOn (hχi k.1 k.2).1
      (hχi l.1 l.2).1
  have hBdis : Pairwise fun k l => Disjoint (B k) (B l) := by
    intro k l hkl
    exact (hdis' fun h => hkl (Subtype.ext h)).image hχ'.bijOn.injOn (hχ'i k.1 k.2).1
      (hχ'i l.1 l.2).1
  have hPc : IsPolyhedron (Δ \ ⋃ k, interior (A k)) :=
    hΔ.isPolyhedron.sdiff_iUnion_interior_of_isPLBall (n := 1) hA
  have hPc' : IsPolyhedron (Δ' \ ⋃ k, interior (B k)) :=
    hΔ'.isPolyhedron.sdiff_iUnion_interior_of_isPLBall (n := 1) hB
  have hχP : IsPLHomeomorphOn χ (S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2))
      (Δ \ ⋃ k, interior (A k)) := by
    have hinv := hχ.symm.restrict hPc sdiff_subset
    have hPpoly : IsPolyhedron (S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2)) := by
      have h := hPc.image_of_isPiecewiseAffineOn hinv.isPiecewiseAffineOn hinv.bijOn.injOn
      rwa [← hPeq, hχ.bijOn.injOn.invFunOn_image hPC] at h
    have h := hχ.restrict hPpoly hPC
    rwa [hPeq] at h
  have hχ'inv : IsPLHomeomorphOn (Function.invFunOn χ' (S' \ (D' i₀ \ q' i₀ ''
      stdSimplexBoundary 2))) (Δ' \ ⋃ k, interior (B k))
      (S' \ ⋃ i, (D' i \ q' i '' stdSimplexBoundary 2)) := by
    have hinv := hχ'.symm.restrict hPc' sdiff_subset
    have himg : Function.invFunOn χ' (S' \ (D' i₀ \ q' i₀ '' stdSimplexBoundary 2)) ''
        (Δ' \ ⋃ k, interior (B k)) = S' \ ⋃ i, (D' i \ q' i '' stdSimplexBoundary 2) := by
      rw [← hP'eq, hχ'.bijOn.injOn.invFunOn_image hP'C']
    rwa [himg] at hinv
  have hχc : ∀ i, IsPLHomeomorphOn χ (q i '' stdSimplexBoundary 2)
      (χ '' (q i '' stdSimplexBoundary 2)) := fun i => hχ.restrict (hcpoly i) (hcS i)
  have hχ'c : ∀ i, IsPLHomeomorphOn χ' (q' i '' stdSimplexBoundary 2)
      (χ' '' (q' i '' stdSimplexBoundary 2)) := fun i => hχ'.restrict (hc'poly i) (hc'S' i)
  have hφpl : IsPLHomeomorphOn
      (χ' ∘ (φ ∘ Function.invFunOn χ (q i₀ '' stdSimplexBoundary 2)))
      (frontier Δ) (frontier Δ') := by
    have h1 := hχc i₀
    have h2 := hχ'c i₀
    rw [hχ0] at h1
    rw [hχ'0] at h2
    exact (h1.symm.trans hφ).trans h2
  obtain ⟨f, hf, hfhol, hfφ, hfA⟩ := exists_isPLHomeomorphOn_holed_disk_eqOn_outer_boundary
    hΔ hΔ' hA hB (fun k => (hχi k.1 k.2).2.1) (fun k => (hχ'i k.1 k.2).2.1) hAdis hBdis hφpl
  have hback : ∀ i, ∀ y ∈ q' i '' stdSimplexBoundary 2,
      Function.invFunOn χ' (S' \ (D' i₀ \ q' i₀ '' stdSimplexBoundary 2)) (χ' y) = y :=
    fun i y hy => hχ'.bijOn.invOn_invFunOn.1 (hc'S' i hy)
  have hG₀φ : EqOn (Function.invFunOn χ' (S' \ (D' i₀ \ q' i₀ '' stdSimplexBoundary 2)) ∘
      f ∘ χ) φ (q i₀ '' stdSimplexBoundary 2) := by
    intro y hy
    have hχy : χ y ∈ frontier Δ := hχ0 ▸ mem_image_of_mem χ hy
    change Function.invFunOn χ' _ (f (χ y)) = φ y
    rw [hfφ hχy]
    change Function.invFunOn χ' _ (χ' (φ (Function.invFunOn χ _ (χ y)))) = φ y
    rw [(hχc i₀).bijOn.invOn_invFunOn.1 hy]
    exact hback i₀ (φ y) (hφ.bijOn.mapsTo hy)
  have hG₀c : ∀ i, i ≠ i₀ →
      (Function.invFunOn χ' (S' \ (D' i₀ \ q' i₀ '' stdSimplexBoundary 2)) ∘ f ∘ χ) ''
        (q i '' stdSimplexBoundary 2) = q' i '' stdSimplexBoundary 2 := by
    intro i hi
    rw [image_comp, image_comp, (hχi i hi).2.2.2]
    have hfr := (hfA ⟨i, hi⟩).2
    change f '' frontier (χ '' D i) = frontier (χ' '' D' i) at hfr
    rw [hfr, ← (hχ'i i hi).2.2.2, hχ'.bijOn.injOn.invFunOn_image (hc'S' i)]
  refine ⟨Function.invFunOn χ' (S' \ (D' i₀ \ q' i₀ '' stdSimplexBoundary 2)) ∘ f ∘ χ,
    (hχP.trans hfhol).trans hχ'inv, hG₀φ, ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi
      rw [image_congr hG₀φ, hφ.image_eq]
    · exact hG₀c i hi
  · intro ψ hψ hpos
    set G₀ := Function.invFunOn χ' (S' \ (D' i₀ \ q' i₀ '' stdSimplexBoundary 2)) ∘ f ∘ χ
      with hG₀def
    have hG₀inj : InjOn G₀ (S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2)) :=
      ((hχP.trans hfhol).trans hχ'inv).bijOn.injOn
    have hcP : ∀ i, q i '' stdSimplexBoundary 2 ⊆
        S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2) := by
      intro i x hx
      refine ⟨hDS i (hcD i hx), ?_⟩
      simp only [mem_iUnion, not_exists]
      intro j hj
      by_cases hij : j = i
      · subst hij
        exact hj.2 hx
      · exact disjoint_left.mp (hdis hij) hj.1 (hcD i hx)
    have hψpl : ∀ k : {i // i ≠ i₀}, IsPLHomeomorphOn
        (χ' ∘ (ψ k.1 ∘ Function.invFunOn χ (q k.1 '' stdSimplexBoundary 2)))
        (frontier (A k)) (frontier (B k)) := by
      intro k
      have h1 := hχc k.1
      have h2 := hχ'c k.1
      rw [(hχi k.1 k.2).2.2.2] at h1
      rw [(hχ'i k.1 k.2).2.2.2] at h2
      exact (h1.symm.trans (hψ k.1 k.2)).trans h2
    have hcorr : ∀ k : {i // i ≠ i₀}, IsPLCirclePositive (frontier (B k))
        ((χ' ∘ (ψ k.1 ∘ Function.invFunOn χ (q k.1 '' stdSimplexBoundary 2))) ∘
          Function.invFunOn f Δ) := by
      intro k
      have hmaps : MapsTo (ψ k.1 ∘ Function.invFunOn G₀ (q k.1 '' stdSimplexBoundary 2))
          (q' k.1 '' stdSimplexBoundary 2) (q' k.1 '' stdSimplexBoundary 2) := by
        intro z hz
        have hsurj : SurjOn G₀ (q k.1 '' stdSimplexBoundary 2)
            (q' k.1 '' stdSimplexBoundary 2) := hG₀c k.1 k.2 ▸ surjOn_image G₀ _
        exact (hψ k.1 k.2).bijOn.mapsTo (hsurj.mapsTo_invFunOn hz)
      have h1 := (hpos k.1 k.2).conj hmaps
        (hχ'.isPiecewiseAffineOn.continuousOn.mono (hc'S' k.1)) (hχ'c k.1).bijOn
      rw [(hχ'i k.1 k.2).2.2.2] at h1
      refine h1.of_eqOn fun z hz => ?_
      have hz' : z ∈ f '' frontier (A k) := (hfA k).2.symm ▸ hz
      obtain ⟨w, hw, rfl⟩ := hz'
      have hwΔ : w ∈ Δ :=
        interior_subset ((hχi k.1 k.2).2.1 ((hA k).isPolyhedron.isClosed.frontier_subset hw))
      rw [show frontier (A k) = χ '' (q k.1 '' stdSimplexBoundary 2) from
        ((hχi k.1 k.2).2.2.2).symm] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      have hfinv : Function.invFunOn f Δ (f (χ y)) = χ y :=
        hf.bijOn.invOn_invFunOn.1 hwΔ
      have hfχy : f (χ y) ∈ χ' '' (q' k.1 '' stdSimplexBoundary 2) := by
        rw [(hχ'i k.1 k.2).2.2.2]
        exact hz
      have hy'c : Function.invFunOn χ' (q' k.1 '' stdSimplexBoundary 2) (f (χ y)) ∈
          q' k.1 '' stdSimplexBoundary 2 := (hχ'c k.1).bijOn.surjOn.mapsTo_invFunOn hfχy
      have hχ'y' : χ' (Function.invFunOn χ' (q' k.1 '' stdSimplexBoundary 2) (f (χ y))) =
          f (χ y) := (hχ'c k.1).bijOn.surjOn.rightInvOn_invFunOn hfχy
      have hG₀y : G₀ y = Function.invFunOn χ' (q' k.1 '' stdSimplexBoundary 2) (f (χ y)) := by
        change Function.invFunOn χ' _ (f (χ y)) = _
        conv_lhs => rw [← hχ'y']
        exact hback k.1 _ hy'c
      have hGinv : Function.invFunOn G₀ (q k.1 '' stdSimplexBoundary 2)
          (Function.invFunOn χ' (q' k.1 '' stdSimplexBoundary 2) (f (χ y))) = y := by
        rw [← hG₀y]
        exact (hG₀inj.mono (hcP k.1)).leftInvOn_invFunOn hy
      change χ' (ψ k.1 (Function.invFunOn χ _ (Function.invFunOn f Δ (f (χ y))))) =
        χ' (ψ k.1 (Function.invFunOn G₀ _
          (Function.invFunOn χ' (q' k.1 '' stdSimplexBoundary 2) (f (χ y)))))
      rw [hfinv, (hχc k.1).bijOn.invOn_invFunOn.1 hy, hGinv]
    obtain ⟨g, hg, hgf, hgψ⟩ := hf.exists_holed_disk_extension_of_positive_boundary_corrections
      hΔ hΔ' hA hB (fun k => (hχi k.1 k.2).2.1.trans interior_subset)
      (fun k => (hχ'i k.1 k.2).2.1) hBdis (fun k => (hfA k).1) hψpl hcorr
    refine ⟨Function.invFunOn χ' (S' \ (D' i₀ \ q' i₀ '' stdSimplexBoundary 2)) ∘ g ∘ χ,
      (hχP.trans hg).trans hχ'inv, ?_, ?_⟩
    · intro y hy
      have hχy : χ y ∈ frontier Δ := hχ0 ▸ mem_image_of_mem χ hy
      change Function.invFunOn χ' _ (g (χ y)) = φ y
      rw [hgf hχy]
      exact hG₀φ hy
    · intro i hi y hy
      have hχy : χ y ∈ frontier (A ⟨i, hi⟩) :=
        (hχi i hi).2.2.2 ▸ mem_image_of_mem χ hy
      change Function.invFunOn χ' _ (g (χ y)) = ψ i y
      rw [hgψ ⟨i, hi⟩ hχy]
      change Function.invFunOn χ' _ (χ' (ψ i (Function.invFunOn χ _ (χ y)))) = ψ i y
      rw [(hχc i).bijOn.invOn_invFunOn.1 hy]
      exact hback i (ψ i y) ((hψ i hi).bijOn.mapsTo hy)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HoledSphereExtension.lean ======
