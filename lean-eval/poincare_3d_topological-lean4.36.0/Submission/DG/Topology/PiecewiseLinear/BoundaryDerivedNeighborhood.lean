-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodAttachments.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDerivedNeighborhood.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SubcomplexBallGluing
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodCells
import Submission.DG.Topology.PiecewiseLinear.DiskUnion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodAttachments.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem iInter_derivedNeighborhoodCell_space (K : Geometry.SimplicialComplex ℝ E)
    {d : Finset (Finset E)} (hd : IsFlag K d) (hne : d.Nonempty) :
    (⋂ s ∈ d, (derivedNeighborhoodCell K s).space) =
      (dualCell (barycentricSubdivision K) (d.image fun s => s.centroid ℝ id)
        ⟨d, hd, hne, rfl⟩).space := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs⟩ := hne
    have hxs := mem_iInter₂.mp hx s hs
    obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex (derivedNeighborhoodCell K s) hxs
    have huK := derivedNeighborhoodCell_faces_subset K s hu
    have hucell (t : Finset E) (ht : t ∈ d) : u ∈ (derivedNeighborhoodCell K t).faces :=
      mem_faces_of_mem_openSimplex_of_mem_space (derivedNeighborhoodCell_faces_subset K t)
        huK hxu (mem_iInter₂.mp hx t ht)
    obtain ⟨D, hD, hDne, rfl⟩ := huK
    refine (dualCell (barycentricSubdivision K) _ _).convexHull_subset_space ?_
      (openSimplex_subset_convexHull _ hxu)
    apply (mem_dualCell_faces_iff_of_flag _ hD hDne).mpr
    intro e he y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    exact (mem_derivedNeighborhoodCell_faces_iff_of_flag (hd.mem_faces ht) hD hDne).mp
      (hucell t ht) e he
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := (dualCell (barycentricSubdivision K) _ _).mem_space_iff.mp hx
    obtain ⟨D, hD, hDne, hsub, rfl⟩ := (mem_dualCell_faces_iff _ _).mp hu
    apply mem_iInter₂.mpr
    intro s hs
    apply (derivedNeighborhoodCell K s).convexHull_subset_space ?_ hxu
    exact (mem_derivedNeighborhoodCell_faces_iff_of_flag (hd.mem_faces hs) hD hDne).mpr
      fun e he => hsub e he (Finset.mem_image_of_mem _ hs)

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_iInter_derivedNeighborhoodCell
    [FiniteDimensional ℝ E] {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {d : Finset (Finset E)}
    (hd : IsFlag K d) {k : ℕ} (hcard : d.card = k + 1) (hk : k ≤ n) :
    IsPLBall (n - k + 1) (⋂ s ∈ d, (derivedNeighborhoodCell K s).space) := by
  classical
  have hne : d.Nonempty := Finset.card_pos.mp (by omega)
  rw [iInter_derivedNeighborhoodCell_space K hd hne]
  apply hK.barycentricSubdivision.isPLBall_dualCell _ _ (k := k) _ hk
  rw [Finset.card_image_of_injOn (hd.injOn K (centroid_mem_openSimplex_of_mem_faces K)), hcard]

open Classical in
theorem space_subset_iUnion_derivedNeighborhoodCell_space
    (K L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ K.faces) :
    L.space ⊆ ⋃ s ∈ L.faces, (derivedNeighborhoodCell K s).space := by
  classical
  rw [iUnion_derivedNeighborhoodCell_space K L hL]
  intro x hx
  have hxK : x ∈ (secondDerived K).space :=
    (secondDerived_isSubdivision K).space_eq.symm ▸ space_mono_of_faces_subset hL hx
  obtain ⟨u, hu, hxu⟩ := (secondDerived K).mem_space_iff.mp hxK
  exact closedStar_subset_derivedNeighborhood hL hx (mem_iUnion₂.mpr ⟨u, ⟨hu, hxu⟩, hxu⟩)

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_union_derivedNeighborhoodCells
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {s : Finset E} (hs : s ∈ K.faces)
    (d : Finset (Finset E))
    (hd : ∀ t ∈ d, t ∈ K.faces) (hds : ∀ t ∈ d, t ≠ s)
    (hcomp : ∀ t ∈ d, s ⊆ t ∨ t ⊆ s)
    (hincomp : ∀ t ∈ d, ∀ u ∈ d, t ≠ u → ¬t ⊆ u ∧ ¬u ⊆ t) :
    IsPLBall 3 ((derivedNeighborhoodCell K s).space ∪
      ⋃ t ∈ d, (derivedNeighborhoodCell K t).space) := by
  classical
  induction d using Finset.induction_on with
  | empty => simpa using hK.isPLBall_derivedNeighborhoodCell hs
  | @insert t d ht ih =>
    have hd' : ∀ u ∈ d, u ∈ K.faces := fun u hu => hd u (Finset.mem_insert_of_mem hu)
    have hds' : ∀ u ∈ d, u ≠ s := fun u hu => hds u (Finset.mem_insert_of_mem hu)
    have hc' : ∀ u ∈ d, s ⊆ u ∨ u ⊆ s := fun u hu => hcomp u (Finset.mem_insert_of_mem hu)
    have hi' : ∀ u ∈ d, ∀ v ∈ d, u ≠ v → ¬u ⊆ v ∧ ¬v ⊆ u :=
      fun u hu v hv huv => hincomp u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
          huv
    have hball := ih hd' hds' hc' hi'
    have htK := hd t (Finset.mem_insert_self _ _)
    have hts := hds t (Finset.mem_insert_self _ _)
    have hinter : ((derivedNeighborhoodCell K s).space ∪
        ⋃ u ∈ d, (derivedNeighborhoodCell K u).space) ∩ (derivedNeighborhoodCell K t).space =
        (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space := by
      apply Subset.antisymm
      · rintro x ⟨hx | hx, hxt⟩
        · exact ⟨hx, hxt⟩
        · obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
          have hut : u ≠ t := ne_of_mem_of_not_mem hu ht
          have hi := hincomp u (Finset.mem_insert_of_mem hu) t (Finset.mem_insert_self _ _) hut
          exact ((disjoint_derivedNeighborhoodCell_space K (hd' u hu) htK hi.1 hi.2).le_bot
            ⟨hxu, hxt⟩).elim
      · rintro x ⟨hxs, hxt⟩
        exact ⟨Or.inl hxs, hxt⟩
    have hI : IsPLBall 2 (((derivedNeighborhoodCell K s).space ∪
        ⋃ u ∈ d, (derivedNeighborhoodCell K u).space) ∩ (derivedNeighborhoodCell K t).space) := by
      rw [hinter]
      exact hK.isPLBall_derivedNeighborhoodCell_inter hs htK hts.symm
        (hcomp t (Finset.mem_insert_self _ _))
    have htball := hK.isPLBall_derivedNeighborhoodCell htK
    have hsub : ((derivedNeighborhoodCell K s).space ∪
        ⋃ u ∈ d, (derivedNeighborhoodCell K u).space) ⊆ K.space :=
      union_subset (derivedNeighborhoodCell_space_subset K s)
        (iUnion₂_subset fun u _ => derivedNeighborhoodCell_space_subset K u)
    have h := hK.isPLBall_union_of_inter_isPLBall_two hball htball hsub
      (derivedNeighborhoodCell_space_subset K t) hI
    simpa only [Finset.set_biUnion_insert, union_assoc, union_left_comm, union_comm] using h

theorem IsCombinatorialManifoldWithBoundary.isPLBall_union_derivedNeighborhoodCells_of_card
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {s : Finset E} (hs : s ∈ K.faces)
    (d : Finset (Finset E)) {k : ℕ} (hk : 0 < k)
    (hks : k < s.card) (hsub : ∀ t ∈ d, t ⊆ s) (hcard : ∀ t ∈ d, t.card = k) :
    IsPLBall 3 ((derivedNeighborhoodCell K s).space ∪
      ⋃ t ∈ d, (derivedNeighborhoodCell K t).space) := by
  apply hK.isPLBall_union_derivedNeighborhoodCells hs d
  · intro t ht
    exact K.down_closed hs (hsub t ht) (Finset.card_pos.mp (hcard t ht ▸ hk))
  · intro t ht heq
    have hc := hcard t ht
    rw [heq] at hc
    omega
  · exact fun t ht => Or.inr (hsub t ht)
  · intro t ht u hu hne
    exact ⟨fun h => hne (Finset.eq_of_subset_of_card_le h (by rw [hcard t ht, hcard u hu])),
      fun h => hne (Finset.eq_of_subset_of_card_le h (by rw [hcard t ht, hcard u hu])).symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodAttachments.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDerivedNeighborhood.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
noncomputable def derivedNeighborhoodCellBase (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) :
    Geometry.SimplicialComplex ℝ E :=
  upperLink (PiecewiseLinear.barycentricSubdivision K) {s.centroid ℝ id}

open Classical in
theorem dualCell_faces_subset_upperLink (K : Geometry.SimplicialComplex ℝ E)
    {s t : Finset E} (ht : t ∈ K.faces) (hst : s ⊂ t) :
    (dualCell K t ht).faces ⊆ (upperLink K s).faces := by
  classical
  intro u hu
  obtain ⟨d, hd, hne, hsub, rfl⟩ := (mem_dualCell_faces_iff K ht).mp hu
  exact ⟨d, hd, hne, fun e he => hst.trans_le (hsub e he), rfl⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_upperLink_of_mem_boundaryComplex
    [FiniteDimensional ℝ E] {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {s : Finset E}
    (hs : s ∈ (boundaryComplex (n + 1) K).faces) {k : ℕ} (hcard : s.card = k + 1) :
    IsPLBall (n - k) (upperLink K s).space := by
  classical
  obtain ⟨hsK, _, hball⟩ := (hK.mem_boundaryComplex_faces_iff K).mp hs
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_upperLink K hsK
  rw [hcard, Nat.add_sub_add_right] at hball
  exact hball.of_isPLHomeomorphOn hf.symm

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCellBase
    [FiniteDimensional ℝ E] {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {s : Finset E}
    (hs : s ∈ (boundaryComplex (n + 1) K).faces) :
    IsPLBall n (derivedNeighborhoodCellBase K s).space := by
  classical
  have hsK := boundaryComplex_faces_subset (n + 1) K hs
  have hv := singleton_centroid_mem_barycentricSubdivision K hsK
  have hx : s.centroid ℝ id ∈ (boundaryComplex (n + 1) (PiecewiseLinear.barycentricSubdivision
      K)).space := by
    rw [boundaryComplex_space_of_isSubdivision K _ hK (barycentricSubdivision_isSubdivision K)]
    exact (boundaryComplex (n + 1) K).convexHull_subset_space hs
      (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hsK))
  have hvB : {s.centroid ℝ id} ∈ (boundaryComplex (n + 1) (PiecewiseLinear.barycentricSubdivision
      K)).faces :=
    mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset (n + 1) _)
      hv (by simpa only [Finset.centroid_singleton, id_eq] using
        centroid_mem_openSimplex (Finset.singleton_nonempty (s.centroid ℝ id))) hx
  exact hK.barycentricSubdivision.isPLBall_upperLink_of_mem_boundaryComplex _ hvB
    (k := 0) (Finset.card_singleton _)

theorem derivedNeighborhoodCell_inter_subset_base (K : Geometry.SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ≠ t) :
    (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space ⊆
      (derivedNeighborhoodCellBase K s).space := by
  classical
  intro x hx
  have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K hs ht ⟨x, hx⟩
  rw [derivedNeighborhoodCell_space_inter K hs ht hcomp] at hx
  have hcent : s.centroid ℝ id ≠ t.centroid ℝ id := fun h => hst
    (injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K) hs ht h)
  apply space_mono_of_faces_subset (dualCell_faces_subset_upperLink _
    (pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hs ht hcomp) ?_) hx
  refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp, ?_⟩
  intro heq
  have hmem : t.centroid ℝ id ∈ ({s.centroid ℝ id} : Finset E) :=
    heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact hcent (Finset.mem_singleton.mp hmem).symm

theorem IsCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCell_inter_inter
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {s t u : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hcst : s ⊆ t ∨ t ⊆ s) (hcsu : s ⊆ u ∨ u ⊆ s) (hctu : t ⊆ u ∨ u ⊆ t) :
    IsPLBall 1 ((derivedNeighborhoodCell K s).space ∩
      (derivedNeighborhoodCell K t).space ∩ (derivedNeighborhoodCell K u).space) := by
  classical
  have hd : IsFlag K {s, t, u} := by
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · intro v hv w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        first | exact Or.inl subset_rfl | exact hcst | exact hcst.symm |
          exact hcsu | exact hcsu.symm | exact hctu | exact hctu.symm
  have hcard : ({s, t, u} : Finset (Finset E)).card = 2 + 1 := by simp [hst, hsu, htu]
  have h := hK.isPLBall_iInter_derivedNeighborhoodCell hd hcard (by decide : 2 ≤ 2)
  simpa [inter_assoc] using h

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCell_inter_union
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {s t : Finset E}
    (hs : s ∈ (boundaryComplex 3 K).faces) (ht : t ∈ K.faces) (hst : s ≠ t)
    (hcst : s ⊆ t ∨ t ⊆ s) (d : Finset (Finset E)) (hd : ∀ u ∈ d, u ∈ K.faces)
    (hne : ∀ u ∈ d, u ≠ s ∧ u ≠ t)
    (hcomp : ∀ u ∈ d, (s ⊆ u ∨ u ⊆ s) ∧ (t ⊆ u ∨ u ⊆ t))
    (hincomp : ∀ u ∈ d, ∀ v ∈ d, u ≠ v → ¬u ⊆ v ∧ ¬v ⊆ u) :
    IsPLBall 2 ((derivedNeighborhoodCell K s).space ∩
      ((derivedNeighborhoodCell K t).space ∪ ⋃ u ∈ d, (derivedNeighborhoodCell K u).space)) := by
  classical
  have hsK := boundaryComplex_faces_subset 3 K hs
  have hbase := hK.isPLBall_derivedNeighborhoodCellBase hs
  have hcenter := hK.isPLBall_derivedNeighborhoodCell_inter hsK ht hst hcst
  let A := fun u => (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K u).space
  have hA (u : Finset E) (hu : u ∈ d) : IsPLBall 2 (A u) :=
    hK.isPLBall_derivedNeighborhoodCell_inter hsK (hd u hu) (hne u hu).1.symm (hcomp u hu).1
  have hAB (u : Finset E) (hu : u ∈ d) : A u ⊆ (derivedNeighborhoodCellBase K s).space :=
    derivedNeighborhoodCell_inter_subset_base K hsK (hd u hu) (hne u hu).1.symm
  have hI (u : Finset E) (hu : u ∈ d) :
      IsPLBall 1 (((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) ∩ A u)
          := by
    have heq : ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) ∩ A u =
        (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space ∩
          (derivedNeighborhoodCell K u).space := by
      ext x
      simp only [A, mem_inter_iff]
      tauto
    rw [heq]
    exact hK.isPLBall_derivedNeighborhoodCell_inter_inter hsK ht (hd u hu) hst
      (hne u hu).1.symm (hne u hu).2.symm hcst (hcomp u hu).1 (hcomp u hu).2
  have hdis (u : Finset E) (hu : u ∈ d) (v : Finset E) (hv : v ∈ d) (hneuv : u ≠ v) :
      Disjoint (A u) (A v) :=
    (disjoint_derivedNeighborhoodCell_space K (hd u hu) (hd v hv)
      (hincomp u hu v hv hneuv).1 (hincomp u hu v hv hneuv).2).mono
        inter_subset_right inter_subset_right
  have h := isPLBall_union_iUnion_of_pairwiseDisjoint_in_ball hbase hcenter
    (derivedNeighborhoodCell_inter_subset_base K hsK ht hst) d A hA hAB hI hdis
  simpa only [inter_union_distrib_left, inter_iUnion] using h

open Classical in
theorem IsCombinatorialManifoldWithBoundary.derivedNeighborhoodCell_inter_subset_boundaryComplex
    [FiniteDimensional ℝ E] {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t) :
    (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space ⊆
      (boundaryComplex (n + 2) (derivedNeighborhoodCell K s)).space := by
  classical
  let _ : Finite (derivedNeighborhoodCell K s).faces :=
    (derivedNeighborhoodCell_faces_finite K s).to_subtype
  let _ : Finite (derivedNeighborhoodCell K t).faces :=
    (derivedNeighborhoodCell_faces_finite K t).to_subtype
  by_cases hnon : ((derivedNeighborhoodCell K s).space ∩
      (derivedNeighborhoodCell K t).space).Nonempty
  · exact
      _root_.DifferentialGeometry.Topology.PiecewiseLinear.inter_subset_boundaryComplex_of_isPLBall
      (PiecewiseLinear.secondDerived K)
      (derivedNeighborhoodCell K s) (derivedNeighborhoodCell K t) hK.secondDerived
      (hK.isPLBall_derivedNeighborhoodCell hs) (hK.isPLBall_derivedNeighborhoodCell ht)
      (derivedNeighborhoodCell_faces_subset K s) (derivedNeighborhoodCell_faces_subset K t)
      (hK.isPLBall_derivedNeighborhoodCell_inter_of_nonempty hs ht hne hnon)
  · exact fun x hx => (hnon ⟨x, hx⟩).elim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDerivedNeighborhood.lean ======
