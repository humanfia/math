-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ArcDerivedNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/ArcCellTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/ArcChainCells.lean, DifferentialGeometry/Topology/PiecewiseLinear/ArcCellBoundaryExample.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BallChain
import Submission.DG.Topology.PiecewiseLinear.BoundaryDerivedNeighborhood
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodCells
import Submission.DG.Topology.PiecewiseLinear.DerivedCellCone
import Submission.DG.Topology.PiecewiseLinear.StarIntersection
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhood
import Submission.DG.Topology.PiecewiseLinear.SimplexBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcDerivedNeighborhood.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Faces

variable {E : Type*}

open Classical in
noncomputable def arcChainFace (v : ℕ → E) (j : ℕ) : Finset E :=
  {v (j / 2), v ((j + 1) / 2)}

open Classical in
theorem mem_arcChainFace_iff {v : ℕ → E} {j : ℕ} {x : E} :
    x ∈ arcChainFace v j ↔ x = v (j / 2) ∨ x = v ((j + 1) / 2) := by
  simp only [arcChainFace, Finset.mem_insert, Finset.mem_singleton]

open Classical in
theorem arcChainFace_two_mul (v : ℕ → E) (k : ℕ) : arcChainFace v (2 * k) = {v k} := by
  have h₁ : 2 * k / 2 = k := by omega
  have h₂ : (2 * k + 1) / 2 = k := by omega
  simp only [arcChainFace, h₁, h₂, Finset.pair_eq_singleton]

open Classical in
theorem arcChainFace_two_mul_add_one (v : ℕ → E) (k : ℕ) :
    arcChainFace v (2 * k + 1) = {v k, v (k + 1)} := by
  have h₁ : (2 * k + 1) / 2 = k := by omega
  have h₂ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [arcChainFace, h₁, h₂]

theorem eq_of_subset_pair [DecidableEq E] {a b : E} {t : Finset E}
    (ht : t ⊆ ({a, b} : Finset E)) (hne : t.Nonempty) :
    t = {a} ∨ t = {b} ∨ t = ({a, b} : Finset E) := by
  have hmem : ∀ x ∈ t, x = a ∨ x = b := fun x hx => by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using ht hx
  by_cases ha : a ∈ t
  · by_cases hb : b ∈ t
    · refine Or.inr (Or.inr (Finset.Subset.antisymm ht (fun x hx => ?_)))
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · rcases Finset.mem_singleton.mp hx with rfl
        exact hb
    · refine Or.inl (Finset.Subset.antisymm (fun x hx => ?_) (Finset.singleton_subset_iff.mpr ha))
      rcases hmem x hx with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd hx hb
  · by_cases hb : b ∈ t
    · refine Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx => ?_)
        (Finset.singleton_subset_iff.mpr hb)))
      rcases hmem x hx with rfl | rfl
      · exact absurd hx ha
      · exact Finset.mem_singleton_self _
    · obtain ⟨y, hy⟩ := hne
      rcases hmem y hy with rfl | rfl
      · exact absurd hy ha
      · exact absurd hy hb

open Classical in
theorem exists_eq_arcChainFace_of_subset {n : ℕ} {v : ℕ → E} {j : ℕ} (hj : j ≤ 2 * n)
    {t : Finset E} (ht : t ⊆ arcChainFace v j) (hne : t.Nonempty) :
    ∃ k ≤ 2 * n, t = arcChainFace v k := by
  have ht' : t ⊆ ({v (j / 2), v ((j + 1) / 2)} : Finset E) := ht
  rcases eq_of_subset_pair ht' hne with h | h | h
  · exact ⟨2 * (j / 2), by omega, by rw [h, arcChainFace_two_mul]⟩
  · exact ⟨2 * ((j + 1) / 2), by omega, by rw [h, arcChainFace_two_mul]⟩
  · exact ⟨j, hj, h⟩

open Classical in
theorem arcChainFace_subset_iff {n : ℕ} {v : ℕ → E}
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n) :
    arcChainFace v i ⊆ arcChainFace v j ↔
      ((i / 2 = j / 2 ∨ i / 2 = (j + 1) / 2) ∧
        ((i + 1) / 2 = j / 2 ∨ (i + 1) / 2 = (j + 1) / 2)) := by
  constructor
  · intro h
    have h₁ := mem_arcChainFace_iff.mp (h (mem_arcChainFace_iff.mpr (Or.inl rfl)))
    have h₂ := mem_arcChainFace_iff.mp (h (mem_arcChainFace_iff.mpr (Or.inr rfl)))
    exact ⟨h₁.imp (fun hx => hinj _ (by omega) _ (by omega) hx)
        (fun hx => hinj _ (by omega) _ (by omega) hx),
      h₂.imp (fun hx => hinj _ (by omega) _ (by omega) hx)
        (fun hx => hinj _ (by omega) _ (by omega) hx)⟩
  · rintro ⟨h₁, h₂⟩ x hx
    rcases mem_arcChainFace_iff.mp hx with rfl | rfl
    · exact mem_arcChainFace_iff.mpr (h₁.imp (fun h => by rw [h]) (fun h => by rw [h]))
    · exact mem_arcChainFace_iff.mpr (h₂.imp (fun h => by rw [h]) (fun h => by rw [h]))

end Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifoldWithBoundary.isPLBall_iUnion_derivedNeighborhoodCell_of_chain
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {m : ℕ} (F : Fin (m + 1) → Finset E)
    (hF : ∀ j, F j ∈ K.faces)
    (hne : ∀ j : Fin m, F j.castSucc ≠ F j.succ)
    (hcmp : ∀ j : Fin m, F j.castSucc ⊆ F j.succ ∨ F j.succ ⊆ F j.castSucc)
    (hfar : ∀ i j : Fin (m + 1), i.val + 1 < j.val → ¬F i ⊆ F j ∧ ¬F j ⊆ F i) :
    IsPLBall 3 (⋃ j, (derivedNeighborhoodCell K (F j)).space) :=
  hK.isPLBall_iUnion_of_chain (fun j => (derivedNeighborhoodCell K (F j)).space)
    (fun j => hK.isPLBall_derivedNeighborhoodCell (n := 2) (hF j))
    (fun j => derivedNeighborhoodCell_space_subset K (F j))
    (fun j => hK.isPLBall_derivedNeighborhoodCell_inter (n := 1) (hF _) (hF _) (hne j) (hcmp j))
    (fun i j hij => disjoint_derivedNeighborhoodCell_space K (hF i) (hF j)
      (hfar i j hij).1 (hfar i j hij).2)

omit [FiniteDimensional ℝ E] in
open Classical in
theorem arcChainFace_mem_faces {K : Geometry.SimplicialComplex ℝ E} {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    {j : ℕ} (hj : j ≤ 2 * n) : arcChainFace v j ∈ K.faces := by
  obtain ⟨k, hk | hk⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
  · subst hk
    rw [arcChainFace_two_mul]
    exact hvert k (by omega)
  · subst hk
    rw [arcChainFace_two_mul_add_one]
    exact hedge k (by omega)

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_iUnion_arcChainFace
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) :
    IsPLBall 3 (⋃ j : Fin (2 * n + 1),
      (derivedNeighborhoodCell K (arcChainFace v j.val)).space) := by
  refine hK.isPLBall_iUnion_derivedNeighborhoodCell_of_chain
    (fun j : Fin (2 * n + 1) => arcChainFace v j.val)
    (fun j => arcChainFace_mem_faces hvert hedge (by omega))
    (fun j => ?_) (fun j => ?_) (fun i j hij => ?_)
  · have hlt := j.isLt
    have hc : j.castSucc.val = j.val := Fin.val_castSucc j
    have hs : j.succ.val = j.val + 1 := Fin.val_succ j
    intro heq
    have hsub₁ : arcChainFace v j.castSucc.val ⊆ arcChainFace v j.succ.val := heq ▸ subset_rfl
    have hsub₂ : arcChainFace v j.succ.val ⊆ arcChainFace v j.castSucc.val := heq ▸ subset_rfl
    rw [arcChainFace_subset_iff hinj (by omega) (by omega), hc, hs] at hsub₁
    rw [arcChainFace_subset_iff hinj (by omega) (by omega), hc, hs] at hsub₂
    omega
  · have hlt := j.isLt
    have hc : j.castSucc.val = j.val := Fin.val_castSucc j
    have hs : j.succ.val = j.val + 1 := Fin.val_succ j
    rw [arcChainFace_subset_iff hinj (by omega) (by omega),
      arcChainFace_subset_iff hinj (by omega) (by omega), hc, hs]
    omega
  · have hi := i.isLt
    have hjlt := j.isLt
    rw [arcChainFace_subset_iff hinj (by omega) (by omega),
      arcChainFace_subset_iff hinj (by omega) (by omega)]
    omega

open Classical in
noncomputable def arcComplexIn (K : Geometry.SimplicialComplex ℝ E) (v : ℕ → E) (n : ℕ) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s ∈ K.faces | ∃ j ≤ 2 * n, s = arcChainFace v j}
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
  isRelLowerSet_faces := by
    rintro t ⟨ht, j, hj, rfl⟩
    exact ⟨K.nonempty_of_mem_faces ht, fun t' ht't ht' =>
      ⟨K.down_closed ht ht't ht', exists_eq_arcChainFace_of_subset hj ht't ht'⟩⟩

omit [FiniteDimensional ℝ E] in
open Classical in
theorem arcComplexIn_faces_subset (K : Geometry.SimplicialComplex ℝ E) (v : ℕ → E) (n : ℕ) :
    (arcComplexIn K v n).faces ⊆ K.faces :=
  fun _ hs => hs.1

open Classical in
instance (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (v : ℕ → E) (n : ℕ) :
    Finite (arcComplexIn K v n).faces :=
  ((Set.toFinite K.faces).subset (t := (arcComplexIn K v n).faces) fun _ hs => hs.1).to_subtype

omit [FiniteDimensional ℝ E] in
open Classical in
theorem iUnion_derivedNeighborhoodCell_arcChainFace_eq
    {K : Geometry.SimplicialComplex ℝ E} {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces) :
    (⋃ j : Fin (2 * n + 1), (derivedNeighborhoodCell K (arcChainFace v j.val)).space) =
      (PiecewiseLinear.derivedNeighborhood K (arcComplexIn K v n)).space := by
  rw [← iUnion_derivedNeighborhoodCell_space K (arcComplexIn K v n)
    (arcComplexIn_faces_subset K v n)]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hlt := j.isLt
    exact mem_iUnion₂.mpr ⟨arcChainFace v j.val,
      ⟨arcChainFace_mem_faces hvert hedge (by omega), j.val, by omega, rfl⟩, hj⟩
  · intro x hx
    obtain ⟨s, ⟨-, j, hj, rfl⟩, hxs⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨⟨j, by omega⟩, hxs⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhood_arcComplexIn
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) :
    IsPLBall 3 (PiecewiseLinear.derivedNeighborhood K (arcComplexIn K v n)).space := by
  rw [← iUnion_derivedNeighborhoodCell_arcChainFace_eq hvert hedge]
  exact hK.isPLBall_iUnion_arcChainFace hvert hedge hinj

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLBall_containing_arcComplexIn
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {n : ℕ} {v : ℕ → E}
    (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) :
    ∃ C : Set E, IsPLBall 3 C ∧ C ⊆ K.space ∧ (arcComplexIn K v n).space ⊆ C := by
  refine ⟨(PiecewiseLinear.derivedNeighborhood K (arcComplexIn K v n)).space,
    hK.isPLBall_derivedNeighborhood_arcComplexIn hvert hedge hinj,
    derivedNeighborhood_space_subset K (arcComplexIn K v n), ?_⟩
  rw [← iUnion_derivedNeighborhoodCell_space K (arcComplexIn K v n)
    (arcComplexIn_faces_subset K v n)]
  exact space_subset_iUnion_derivedNeighborhoodCell_space K (arcComplexIn K v n)
    (arcComplexIn_faces_subset K v n)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcDerivedNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcCellTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsFlag.card_le_two {G : Geometry.SimplicialComplex ℝ E} {d : Finset (Finset E)}
    (hd : IsFlag G d) (hG : ∀ f ∈ G.faces, f.card ≤ 2) : d.card ≤ 2 := by
  have hinj : Set.InjOn Finset.card (d : Set (Finset E)) := by
    intro s hs t ht hst
    rcases hd.subset_or_subset hs ht with h | h
    · exact Finset.eq_of_subset_of_card_le h hst.ge
    · exact (Finset.eq_of_subset_of_card_le h hst.le).symm
  have hmaps : Set.MapsTo Finset.card (d : Set (Finset E)) (({1, 2} : Finset ℕ) : Set ℕ) := by
    intro s hs
    have h1 : 0 < s.card := Finset.card_pos.mpr (G.nonempty_of_mem_faces (hd.mem_faces hs))
    have h2 : s.card ≤ 2 := hG s (hd.mem_faces hs)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  exact (Finset.card_le_card_of_injOn Finset.card hmaps hinj).trans (by decide)

open Classical in
theorem barycentricSubdivision_card_le_two (G : Geometry.SimplicialComplex ℝ E)
    (hG : ∀ f ∈ G.faces, f.card ≤ 2) :
    ∀ f ∈ (barycentricSubdivision G).faces, f.card ≤ 2 := by
  rintro f ⟨d, hd, -, rfl⟩
  exact Finset.card_image_le.trans (hd.card_le_two hG)

open Classical in
theorem upperLink_singleton_space_of_card_le_two (G : Geometry.SimplicialComplex ℝ E)
    (hG : ∀ f ∈ G.faces, f.card ≤ 2) (x : E) :
    (upperLink G {x}).space = {c | ∃ e ∈ G.faces, {x} ⊂ e ∧ c = e.centroid ℝ id} := by
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu, hyu⟩ := (upperLink G {x}).mem_space_iff.mp hy
    obtain ⟨d, hd, hne, hlt, rfl⟩ := (mem_upperLink_faces_iff G {x}).mp hu
    obtain ⟨e, he, htop⟩ := hd.exists_top hne
    have hde : ∀ s ∈ d, s = e := by
      intro s hs
      have hcard_e : e.card ≤ 2 := hG e (hd.mem_faces he)
      have hcard_s : ({x} : Finset E).card < s.card := Finset.card_lt_card (hlt s hs)
      rw [Finset.card_singleton] at hcard_s
      exact Finset.eq_of_subset_of_card_le (htop s hs) (by omega)
    have himg : d.image (fun s => s.centroid ℝ id) = {e.centroid ℝ id} := by
      ext c
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rw [hde s hs]
      · rintro rfl
        exact ⟨e, he, rfl⟩
    rw [himg, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hyu
    exact ⟨e, hd.mem_faces he, hlt e he, hyu⟩
  · rintro ⟨e, he, hxe, rfl⟩
    have hflag : IsFlag G {e} := by
      refine ⟨fun s hs => ?_, fun s hs t ht => ?_⟩
      · rw [Finset.mem_singleton.mp hs]
        exact he
      · rw [Finset.mem_singleton.mp hs, Finset.mem_singleton.mp ht]
        exact Or.inl subset_rfl
    have hu : ({e.centroid ℝ id} : Finset E) ∈ (upperLink G {x}).faces :=
      (mem_upperLink_faces_iff G {x}).mpr ⟨{e}, hflag, Finset.singleton_nonempty e,
        fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hxe, by rw [Finset.image_singleton]⟩
    refine (upperLink G {x}).convexHull_subset_space hu ?_
    rw [Finset.coe_singleton, convexHull_singleton]
    exact Set.mem_singleton _

open Classical in
theorem closedStar_barycentricSubdivision_eq_coneSet_of_card_le_two
    (G : Geometry.SimplicialComplex ℝ E) (hG : ∀ f ∈ G.faces, f.card ≤ 2) {x : E}
    (hx : {x} ∈ G.faces) :
    closedStar (barycentricSubdivision G) x =
      coneSet x {c | ∃ e ∈ G.faces, {x} ⊂ e ∧ c = e.centroid ℝ id} := by
  rw [closedStar_barycentricSubdivision_eq_dualCell G hx, dualCell, coneComplex_space_eq_coneSet,
    Finset.centroid_singleton, upperLink_singleton_space_of_card_le_two G hG x]
  rfl

open Classical in
theorem mem_barycentricSubdivision_ssubset_singleton_centroid_iff
    (G : Geometry.SimplicialComplex ℝ E) (hG : ∀ f ∈ G.faces, f.card ≤ 2) {s : Finset E}
    (hs : s ∈ G.faces) {e : Finset E} :
    (e ∈ (barycentricSubdivision G).faces ∧ {s.centroid ℝ id} ⊂ e) ↔
      ∃ t ∈ G.faces, t ≠ s ∧ (s ⊆ t ∨ t ⊆ s) ∧ e = {s.centroid ℝ id, t.centroid ℝ id} := by
  constructor
  · rintro ⟨⟨d, hd, -, rfl⟩, hlt⟩
    have hinj := injOn_faces_of_mem_openSimplex G (centroid_mem_openSimplex_of_mem_faces G)
    obtain ⟨s', hs'd, hs'⟩ := Finset.mem_image.mp (hlt.1 (Finset.mem_singleton_self _))
    have hs's : s' = s := hinj (hd.mem_faces hs'd) hs hs'
    subst hs's
    obtain ⟨c, hc, hcs⟩ := Finset.exists_of_ssubset hlt
    obtain ⟨t, htd, rfl⟩ := Finset.mem_image.mp hc
    have hts : t ≠ s' := fun h => hcs (by rw [h]; exact Finset.mem_singleton_self _)
    have hpair : ({s', t} : Finset (Finset E)) ⊆ d := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hs'd
      · rw [Finset.mem_singleton.mp hr]
        exact htd
    have hd_eq : ({s', t} : Finset (Finset E)) = d :=
      Finset.eq_of_subset_of_card_le hpair (by
        rw [Finset.card_pair hts.symm]
        exact hd.card_le_two hG)
    refine ⟨t, hd.mem_faces htd, hts, hd.subset_or_subset hs'd htd, ?_⟩
    rw [← hd_eq, Finset.image_insert, Finset.image_singleton]
  · rintro ⟨t, ht, hts, hcomp, rfl⟩
    refine ⟨pair_centroid_mem_barycentricSubdivision_of_subset_or_subset G hs ht hcomp, ?_⟩
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), fun h => ?_⟩
    have hmem : t.centroid ℝ id ∈ ({s.centroid ℝ id} : Finset E) := by
      rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact centroid_ne_centroid_of_ne G hs ht hts.symm (Finset.mem_singleton.mp hmem).symm

open Classical in
theorem derivedNeighborhoodCell_inter_space_eq_coneSet (K L : Geometry.SimplicialComplex ℝ E)
    (hL : L.faces ⊆ K.faces) (hG : ∀ f ∈ L.faces, f.card ≤ 2) {s : Finset E}
    (hs : s ∈ L.faces) :
    (derivedNeighborhoodCell K s).space ∩ L.space =
      coneSet (s.centroid ℝ id)
        {c | ∃ t ∈ L.faces, t ≠ s ∧ (s ⊆ t ∨ t ⊆ s) ∧
          c = ({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id} := by
  have hL' : (barycentricSubdivision L).faces ⊆ (barycentricSubdivision K).faces :=
    barycentricSubdivision_faces_subset hL
  have hcL : {s.centroid ℝ id} ∈ (barycentricSubdivision L).faces :=
    singleton_centroid_mem_barycentricSubdivision L hs
  rw [derivedNeighborhoodCell_space_eq_closedStar K (hL hs),
    ← (barycentricSubdivision_isSubdivision L).space_eq, secondDerived,
    closedStar_barycentricSubdivision_inter_space_eq hL' hcL,
    closedStar_barycentricSubdivision_eq_coneSet_of_card_le_two _
      (barycentricSubdivision_card_le_two L hG) hcL]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, hlt, rfl⟩
    obtain ⟨t, ht, hts, hcomp, rfl⟩ :=
      (mem_barycentricSubdivision_ssubset_singleton_centroid_iff L hG hs).mp ⟨he, hlt⟩
    exact ⟨t, ht, hts, hcomp, rfl⟩
  · rintro ⟨t, ht, hts, hcomp, rfl⟩
    have h := (mem_barycentricSubdivision_ssubset_singleton_centroid_iff L hG hs).mpr
      ⟨t, ht, hts, hcomp, rfl⟩
    exact ⟨_, h.1, h.2, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcCellTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcChainCells.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
open Classical in
theorem arcChainFace_card_le_two (v : ℕ → E) (j : ℕ) : (arcChainFace v j).card ≤ 2 := by
  unfold arcChainFace
  exact Finset.card_le_two

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
open Classical in
theorem arcChainFace_injective {n : ℕ} {v : ℕ → E}
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n)
    (h : arcChainFace v i = arcChainFace v j) : i = j := by
  have h₁ : arcChainFace v i ⊆ arcChainFace v j := h ▸ subset_rfl
  have h₂ : arcChainFace v j ⊆ arcChainFace v i := h ▸ subset_rfl
  rw [arcChainFace_subset_iff hinj hi hj] at h₁
  rw [arcChainFace_subset_iff hinj hj hi] at h₂
  omega

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
open Classical in
theorem arcChainFace_comparable_iff {n : ℕ} {v : ℕ → E}
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n) :
    (arcChainFace v i ⊆ arcChainFace v j ∨ arcChainFace v j ⊆ arcChainFace v i) ↔
      (i = j ∨ i + 1 = j ∨ j + 1 = i) := by
  rw [arcChainFace_subset_iff hinj hi hj, arcChainFace_subset_iff hinj hj hi]
  omega

open Classical in
theorem arcChainFace_mem_arcComplexIn_faces {K : Geometry.SimplicialComplex ℝ E} {n : ℕ}
    {v : ℕ → E} (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces) {j : ℕ} (hj : j ≤ 2 * n) :
    arcChainFace v j ∈ (arcComplexIn K v n).faces :=
  ⟨arcChainFace_mem_faces hvert hedge hj, j, hj, rfl⟩

open Classical in
theorem disjoint_derivedNeighborhoodCell_arcChainFace {K : Geometry.SimplicialComplex ℝ E}
    {n : ℕ} {v : ℕ → E} (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n)
    (hfar : i + 1 < j) :
    Disjoint (derivedNeighborhoodCell K (arcChainFace v i)).space
      (derivedNeighborhoodCell K (arcChainFace v j)).space :=
  disjoint_derivedNeighborhoodCell_space K (arcChainFace_mem_faces hvert hedge hi)
    (arcChainFace_mem_faces hvert hedge hj)
    (fun h => by rw [arcChainFace_subset_iff hinj hi hj] at h; omega)
    (fun h => by rw [arcChainFace_subset_iff hinj hj hi] at h; omega)

open Classical in
theorem derivedNeighborhoodCell_inter_arcComplexIn_space {K : Geometry.SimplicialComplex ℝ E}
    {n : ℕ} {v : ℕ → E} (hvert : ∀ i ≤ n, ({v i} : Finset E) ∈ K.faces)
    (hedge : ∀ i < n, ({v i, v (i + 1)} : Finset E) ∈ K.faces)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) {j : ℕ} (hj0 : 1 ≤ j) (hjn : j + 1 ≤ 2 * n) :
    (derivedNeighborhoodCell K (arcChainFace v j)).space ∩ (arcComplexIn K v n).space =
      coneSet ((arcChainFace v j).centroid ℝ id)
        {({(arcChainFace v j).centroid ℝ id, (arcChainFace v (j - 1)).centroid ℝ id} :
            Finset E).centroid ℝ id,
          ({(arcChainFace v j).centroid ℝ id, (arcChainFace v (j + 1)).centroid ℝ id} :
            Finset E).centroid ℝ id} := by
  have hG : ∀ f ∈ (arcComplexIn K v n).faces, f.card ≤ 2 := by
    rintro f ⟨-, i, -, rfl⟩
    exact arcChainFace_card_le_two v i
  rw [derivedNeighborhoodCell_inter_space_eq_coneSet K (arcComplexIn K v n)
    (arcComplexIn_faces_subset K v n) hG
    (arcChainFace_mem_arcComplexIn_faces hvert hedge (by omega))]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ⟨-, i, hi, rfl⟩, hne, hcomp, rfl⟩
    rcases (arcChainFace_comparable_iff hinj (by omega) hi).mp hcomp with hij | hij | hij
    · exact absurd (by rw [hij]) hne
    · right
      rw [hij]
    · left
      have hi' : j - 1 = i := by omega
      rw [hi']
  · rintro (rfl | rfl)
    · refine ⟨arcChainFace v (j - 1), arcChainFace_mem_arcComplexIn_faces hvert hedge (by omega),
        fun h => ?_, (arcChainFace_comparable_iff hinj (by omega) (by omega)).mpr (by omega), rfl⟩
      have := arcChainFace_injective hinj (by omega) (by omega) h
      omega
    · refine ⟨arcChainFace v (j + 1), arcChainFace_mem_arcComplexIn_faces hvert hedge (by omega),
        fun h => ?_, (arcChainFace_comparable_iff hinj (by omega) (by omega)).mpr (by omega), rfl⟩
      have := arcChainFace_injective hinj (by omega) (by omega) h
      omega

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcChainCells.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcCellBoundaryExample.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem exists_simplicialArc_one_with_interior_edge [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 3) :
    ∃ (K : Geometry.SimplicialComplex ℝ E) (v : ℕ → E), K.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 K ∧
      (∀ i ≤ 1, ({v i} : Finset E) ∈ K.faces) ∧
      (∀ i < 1, ({v i, v (i + 1)} : Finset E) ∈ K.faces) ∧
      (∀ i ≤ 1, ∀ j ≤ 1, v i = v j → i = j) ∧
      arcChainFace v 0 ∉ (boundaryComplex 3 K).faces ∧
      arcChainFace v 1 ∉ (boundaryComplex 3 K).faces := by
  obtain ⟨T, hT, hTcard, -, -, -⟩ :=
    exists_affineIndependent_openSimplex_subset (n := 2) hn (0 : E) Filter.univ_mem
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let K₀ := simplexComplex T hT
  let K := barycentricSubdivision K₀
  let c := T.centroid ℝ id
  let v : ℕ → E := fun i => if i = 0 then c else a
  have hv0 : v 0 = c := by simp only [v, ite_eq_left rfl]
  have hv1 : v 1 = a := by simp only [v, ite_eq_right one_ne_zero]
  have hTne : T.Nonempty := ⟨a, ha⟩
  have hTface : T ∈ K₀.faces := (mem_simplexComplex_faces_iff T hT).mpr ⟨hTne, subset_rfl⟩
  have haface : ({a} : Finset E) ∈ K₀.faces :=
    (mem_simplexComplex_faces_iff T hT).mpr
      ⟨Finset.singleton_nonempty a, Finset.singleton_subset_iff.mpr ha⟩
  let _ : Finite K₀.faces := (simplexComplex_faces_finite T hT).to_subtype
  let _ : Finite K.faces := inferInstance
  have hK₀space : K₀.space = convexHull ℝ (T : Set E) := simplexComplex_space T hT hTne
  have hK₀ball : IsPLBall 3 K₀.space := by
    rw [hK₀space]
    exact isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hK₀man : IsCombinatorialManifoldWithBoundary 3 K₀ :=
    hK₀ball.isCombinatorialManifoldWithBoundary
  have hsub : IsSubdivision K K₀ := barycentricSubdivision_isSubdivision K₀
  have hKman : IsCombinatorialManifoldWithBoundary 3 K := hK₀man.of_isSubdivision hsub
  have hcface : ({c} : Finset E) ∈ K.faces :=
    singleton_centroid_mem_barycentricSubdivision K₀ hTface
  have hafaceK : ({a} : Finset E) ∈ K.faces := hsub.singleton_mem haface
  have hTneha : T ≠ {a} := by
    intro h
    rw [h, Finset.card_singleton] at hTcard
    omega
  have hca : c ≠ a := by
    have h := centroid_ne_centroid_of_ne K₀ hTface haface hTneha
    simpa only [Finset.centroid_singleton, id_eq] using h
  have hcape : ({c, a} : Finset E) ∈ K.faces := by
    have h := pair_centroid_mem_barycentricSubdivision_of_subset_or_subset
      K₀ hTface haface (Or.inr (Finset.singleton_subset_iff.mpr ha))
    simpa only [Finset.centroid_singleton, id_eq] using h
  have hcnot : ({c} : Finset E) ∉ (boundaryComplex 3 K).faces := by
    intro hcB
    have hcspace : c ∈ (boundaryComplex 3 K).space :=
      (boundaryComplex 3 K).subset_space hcB (Finset.mem_singleton_self c)
    rw [boundaryComplex_space_of_isSubdivision K₀ K hK₀man hsub,
      boundaryComplex_simplexComplex hT hTcard] at hcspace
    rw [simplexBoundary_space T hT (by omega)] at hcspace
    exact notMem_boundary_of_mem_openSimplex hT (centroid_mem_openSimplex hTne) hcspace
  have hcapenot : ({c, a} : Finset E) ∉ (boundaryComplex 3 K).faces := by
    intro h
    exact hcnot ((boundaryComplex 3 K).down_closed h
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self c {a}))
      (Finset.singleton_nonempty c))
  refine ⟨K, v, Set.toFinite K.faces, hKman, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · simpa only [hv0] using hcface
    · simpa only [hv1] using hafaceK
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa only [hv0, zero_add, hv1] using hcape
  · intro i hi j hj hij
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rfl
    · exact (hca (by simpa only [hv0, hv1] using hij)).elim
    · exact (hca (by simpa only [hv0, hv1] using hij.symm)).elim
    · rfl
  · rw [show arcChainFace v 0 = {v 0} by simpa using arcChainFace_two_mul v 0]
    simpa only [hv0] using hcnot
  · rw [show 1 = 2 * 0 + 1 by omega, arcChainFace_two_mul_add_one]
    simpa only [hv0, zero_add, hv1] using hcapenot

open Classical in
theorem exists_simplicialArc_one_with_all_faces_interior [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 3) :
    ∃ (K : Geometry.SimplicialComplex ℝ E) (v : ℕ → E), K.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 K ∧
      (∀ i ≤ 1, ({v i} : Finset E) ∈ K.faces) ∧
      (∀ i < 1, ({v i, v (i + 1)} : Finset E) ∈ K.faces) ∧
      (∀ i ≤ 1, ∀ j ≤ 1, v i = v j → i = j) ∧
      ∀ j ≤ 2, arcChainFace v j ∉ (boundaryComplex 3 K).faces := by
  obtain ⟨K₁, u, hfin₁, hK₁, hvert₁, hedge₁, hinj₁, hzeroB, honeB⟩ :=
    exists_simplicialArc_one_with_interior_edge hn
  let _ : Finite K₁.faces := hfin₁.to_subtype
  let s := arcChainFace u 0
  let t := arcChainFace u 1
  have hs : s ∈ K₁.faces := arcChainFace_mem_faces hvert₁ hedge₁ (j := 0) (by omega)
  have ht : t ∈ K₁.faces := arcChainFace_mem_faces hvert₁ hedge₁ (j := 1) (by omega)
  have hst : s ⊆ t ∨ t ⊆ s :=
    (arcChainFace_comparable_iff hinj₁ (i := 0) (j := 1) (by omega) (by omega)).mpr
      (by omega)
  have hstne : s ≠ t := by
    intro h
    have := arcChainFace_injective hinj₁ (i := 0) (j := 1) (by omega) (by omega) h
    omega
  let K := barycentricSubdivision K₁
  let p := s.centroid ℝ id
  let q := t.centroid ℝ id
  let v : ℕ → E := fun i => if i = 0 then p else q
  let _ : Finite K.faces := inferInstance
  have hsub : IsSubdivision K K₁ := barycentricSubdivision_isSubdivision K₁
  have hK : IsCombinatorialManifoldWithBoundary 3 K := hK₁.of_isSubdivision hsub
  have hp : ({p} : Finset E) ∈ K.faces :=
    singleton_centroid_mem_barycentricSubdivision K₁ hs
  have hq : ({q} : Finset E) ∈ K.faces :=
    singleton_centroid_mem_barycentricSubdivision K₁ ht
  have hpq : ({p, q} : Finset E) ∈ K.faces :=
    pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K₁ hs ht hst
  have hpqne : p ≠ q := centroid_ne_centroid_of_ne K₁ hs ht hstne
  have hcentroidInterior : ∀ {r : Finset E}, r ∈ K₁.faces →
      r ∉ (boundaryComplex 3 K₁).faces →
      ({r.centroid ℝ id} : Finset E) ∉ (boundaryComplex 3 K).faces := by
    intro r hr hrB hcentroidB
    have hspace : r.centroid ℝ id ∈ (boundaryComplex 3 K).space :=
      (boundaryComplex 3 K).subset_space hcentroidB (Finset.mem_singleton_self _)
    rw [boundaryComplex_space_of_isSubdivision K₁ K hK₁ hsub] at hspace
    exact notMem_space_of_notMem_faces (boundaryComplex_faces_subset 3 K₁) hr hrB
      (centroid_mem_openSimplex_of_mem_faces K₁ r hr) hspace
  have hpB : ({p} : Finset E) ∉ (boundaryComplex 3 K).faces :=
    hcentroidInterior hs hzeroB
  have hqB : ({q} : Finset E) ∉ (boundaryComplex 3 K).faces :=
    hcentroidInterior ht honeB
  have hpqB : ({p, q} : Finset E) ∉ (boundaryComplex 3 K).faces := by
    intro h
    exact hpB ((boundaryComplex 3 K).down_closed h
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self p {q}))
      (Finset.singleton_nonempty p))
  have hv0 : v 0 = p := by simp only [v, ite_eq_left rfl]
  have hv1 : v 1 = q := by simp only [v, ite_eq_right one_ne_zero]
  refine ⟨K, v, Set.toFinite K.faces, hK, ?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · simpa only [hv0] using hp
    · simpa only [hv1] using hq
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa only [hv0, zero_add, hv1] using hpq
  · intro i hi j hj hij
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rfl
    · exact (hpqne (by simpa only [hv0, hv1] using hij)).elim
    · exact (hpqne (by simpa only [hv0, hv1] using hij.symm)).elim
    · rfl
  · intro j hj
    interval_cases j
    · rw [show arcChainFace v 0 = {v 0} by simpa using arcChainFace_two_mul v 0]
      simpa only [hv0] using hpB
    · rw [show 1 = 2 * 0 + 1 by omega, arcChainFace_two_mul_add_one]
      simpa only [hv0, zero_add, hv1] using hpqB
    · rw [show arcChainFace v 2 = {v 1} by simpa using arcChainFace_two_mul v 1]
      simpa only [hv1] using hqB

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcCellBoundaryExample.lean ======
