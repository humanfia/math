-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SphericalTriangleDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/TetrahedronDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/ConeFreeFace.lean, DifferentialGeometry/Topology/PiecewiseLinear/ConeDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/ConeStraightening.lean, DifferentialGeometry/Topology/PiecewiseLinear/ConvexStraightening.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.TriangleDeletion
import Submission.DG.Topology.PiecewiseLinear.SubcomplexComplement
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskComplement
import Submission.DG.Topology.PiecewiseLinear.BoundaryFacets
import Submission.DG.Topology.PiecewiseLinear.RelativePush
import Submission.DG.Topology.PiecewiseLinear.ConeBoundary
import Submission.DG.Topology.PiecewiseLinear.SimplexDiskStraightening
import Submission.DG.Topology.PiecewiseLinear.SimplyEmbedded
import Submission.DG.Analysis.Convex.CompactFrontier
import Submission.DG.Topology.PiecewiseLinear.ConvexCone

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphericalTriangleDeletion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem eraseTriangleComplex_space_eq_closure_sdiff_convexHull
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hpure : ∀ s ∈ K.faces, ∃ u ∈ K.faces, s ⊆ u ∧ u.card = 3)
    {t : Finset E} (ht : t ∈ K.faces) (htcard : t.card = 3) :
    (eraseTriangleComplex K t).space = closure (K.space \ convexHull ℝ (t : Set E)) := by
  classical
  rw [closure_space_sdiff_convexHull_eq_subcomplexGeneratedBy K K (Subset.refl _) ht]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, ⟨u, hu, hucard, hut, hsu, hs⟩, hxs⟩ :=
      (eraseTriangleComplex K t).mem_space_iff.mp hx
    have hut' : ¬u ⊆ t := fun h => hut (Finset.eq_of_subset_of_card_le h (by omega))
    exact (subcomplexGeneratedBy K {r | ¬r ⊆ t}).convexHull_subset_space
      ⟨u, ⟨hu, hut'⟩, hsu, hs⟩ hxs
  · intro x hx
    obtain ⟨s, ⟨r, hr, hsr, hs⟩, hxs⟩ :=
      (subcomplexGeneratedBy K {r | ¬r ⊆ t}).mem_space_iff.mp hx
    obtain ⟨u, hu, hru, hucard⟩ := hpure r hr.1
    have hut : u ≠ t := fun h => hr.2 (h ▸ hru)
    exact (eraseTriangleComplex K t).convexHull_subset_space
      ⟨u, hu, hucard, hut, hsr.trans hru, hs⟩ hxs

theorem isPLBall_eraseTriangleComplex_of_isPLSphere_two
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    {t : Finset E} (ht : t ∈ K.faces) (htcard : t.card = 3) :
    IsPLBall 2 (eraseTriangleComplex K t).space := by
  rw [eraseTriangleComplex_space_eq_closure_sdiff_convexHull K
    (fun s hs => exists_face_superset_card_eq_of_isPLSphere K hK hs) ht htcard]
  exact hK.isPLBall_closure_sdiff (isPLBall_convexHull_of_affineIndependent t (K.indep ht) htcard)
    (K.convexHull_subset_space ht)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphericalTriangleDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDeletion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem mem_boundaryComplex_iff_of_delete_facet [dE : DecidableEq E] {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L) (hLK : L.faces ⊆ K.faces)
    {t : Finset E} (ht : t ∈ K.faces) (htcard : t.card = n + 2)
    (hdelete : ∀ u ∈ K.faces, u.card = n + 2 → (u ∈ L.faces ↔ u ≠ t))
    {s : Finset E} (hscard : s.card = n + 1) :
    s ∈ (boundaryComplex (n + 1) L).faces ↔ s ∈ K.faces ∧
      if s ⊆ t then s ∉ (boundaryComplex (n + 1) K).faces
      else s ∈ (boundaryComplex (n + 1) K).faces := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  by_cases hs : s ∈ K.faces
  · simp only [hs, true_and]
    rw [hL.mem_boundaryComplex_iff_unique_coface L hscard,
      hK.mem_boundaryComplex_iff_unique_coface K hscard]
    have hcoface (w : E) :
        (w ∉ s ∧ insert w s ∈ L.faces) ↔
          w ∉ s ∧ insert w s ∈ K.faces ∧ insert w s ≠ t := by
      constructor
      · rintro ⟨hws, hw⟩
        exact ⟨hws, hLK hw, (hdelete _ (hLK hw) (by
          rw [Finset.card_insert_of_notMem hws, hscard])).mp hw⟩
      · rintro ⟨hws, hw, hwt⟩
        exact ⟨hws, (hdelete _ hw (by rw [Finset.card_insert_of_notMem hws, hscard])).mpr hwt⟩
    by_cases hst : s ⊆ t
    · rw [ite_eq_left hst]
      obtain ⟨a, has, hat⟩ := Finset.exists_eq_insert_iff.mpr ⟨hst, by omega⟩
      have haV : a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces} := ⟨has, hat.symm ▸ ht⟩
      have heq : {w | w ∉ s ∧ insert w s ∈ L.faces} =
          {w | w ∉ s ∧ insert w s ∈ K.faces} \ {a} := by
        ext w
        simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff, hcoface]
        by_cases hws : w ∈ s
        · simp only [hws, not_true_eq_false, false_and]
        · constructor
          · rintro ⟨hw, hwK, hwt⟩
            exact ⟨⟨hw, hwK⟩, fun hwa => hwt (hwa.symm ▸ hat)⟩
          · rintro ⟨⟨hw, hwK⟩, hwa⟩
            exact ⟨hw, hwK, fun hwt => hwa ((Finset.insert_inj hws).mp (hwt.trans hat.symm))⟩
      rw [heq]
      rcases hK.codimension_one_cofaces K hs hscard with ⟨b, hb⟩ | ⟨b, c, hbc, hV⟩
      · have hab : a = b := by simpa only [hb, mem_singleton_iff] using haV
        subst b
        rw [hb]
        simp
      · have ha : a = b ∨ a = c := by simpa only [hV, mem_insert_iff, mem_singleton_iff] using haV
        have hnot : ¬∃ z, ({b, c} : Set E) = {z} := by
          rintro ⟨z, hz⟩
          have hbz : b = z := by
            have hmem : b ∈ ({b, c} : Set E) := mem_insert b {c}
            simpa only [hz, mem_singleton_iff] using hmem
          have hcz : c = z := by
            have hmem : c ∈ ({b, c} : Set E) := mem_insert_of_mem b (mem_singleton c)
            simpa only [hz, mem_singleton_iff] using hmem
          exact hbc (hbz.trans hcz.symm)
        rw [hV]
        refine ⟨fun _ => hnot, fun _ => ?_⟩
        rcases ha with rfl | rfl
        · refine ⟨c, ?_⟩
          ext x
          simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          aesop
        · refine ⟨b, ?_⟩
          ext x
          simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          aesop
    · rw [ite_eq_right hst]
      have heq : {w | w ∉ s ∧ insert w s ∈ L.faces} =
          {w | w ∉ s ∧ insert w s ∈ K.faces} := by
        ext w
        simp only [mem_ofPred_eq, hcoface]
        have hwt : insert w s ≠ t := fun h => hst (h ▸ Finset.subset_insert w s)
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hwt⟩⟩
      rw [heq]
  · simp only [hs, false_and, iff_false]
    exact fun h => hs (hLK (boundaryComplex_faces_subset (n + 1) L h))

theorem boundaryComplex_space_of_delete_facet [dE : DecidableEq E] {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsPLBall (n + 1) K.space) (hL : IsPLBall (n + 1) L.space)
    (hLK : L.faces ⊆ K.faces) {t : Finset E} (ht : t ∈ K.faces) (htcard : t.card = n + 2)
    (hdelete : ∀ u ∈ K.faces, u.card = n + 2 → (u ∈ L.faces ↔ u ≠ t)) :
    (boundaryComplex (n + 1) L).space =
      closure ((boundaryComplex (n + 1) K).space \ convexHull ℝ (t : Set E)) ∪
        closure ((simplexBoundary t (K.indep ht)).space \ (boundaryComplex (n + 1) K).space) := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let B := boundaryComplex (n + 1) K
  let B' := boundaryComplex (n + 1) L
  let T := simplexBoundary t (K.indep ht)
  have hBfin : Finite B.faces := (boundaryComplex_faces_finite (n + 1) K).to_subtype
  have hB'fin : Finite B'.faces := (boundaryComplex_faces_finite (n + 1) L).to_subtype
  have hTfin : Finite T.faces := (simplexBoundary_faces_finite t (K.indep ht)).to_subtype
  have hB := isPLSphere_boundaryComplex_space_of_isPLBall (n := n) K hK
  have hB' := isPLSphere_boundaryComplex_space_of_isPLBall (n := n) L hL
  have hT : IsPLSphere n T.space := by
    let M := simplexComplex t (K.indep ht)
    have hMfin : Finite M.faces := (simplexComplex_faces_finite t (K.indep ht)).to_subtype
    have hM : IsPLBall (n + 1) M.space := by
      rw [show M.space = convexHull ℝ (t : Set E) from
        simplexComplex_space t (K.indep ht) (K.nonempty_of_mem_faces ht)]
      exact isPLBall_convexHull_of_affineIndependent t (K.indep ht) htcard
    have h := isPLSphere_boundaryComplex_space_of_isPLBall (n := n) M hM
    rwa [show M = simplexComplex t (K.indep ht) from rfl,
      boundaryComplex_simplexComplex (K.indep ht) htcard] at h
  have hTK : T.faces ⊆ K.faces := fun s hs => K.down_closed ht hs.1 hs.2.1
  have hmem {s : Finset E} (hscard : s.card = n + 1) :
      s ∈ B'.faces ↔ s ∈ K.faces ∧ if s ⊆ t then s ∉ B.faces else s ∈ B.faces :=
    mem_boundaryComplex_iff_of_delete_facet K L hK.isCombinatorialManifoldWithBoundary
      hL.isCombinatorialManifoldWithBoundary hLK ht htcard hdelete hscard
  change B'.space = closure (B.space \ convexHull ℝ (t : Set E)) ∪ closure (T.space \ B.space)
  rw [closure_space_sdiff_convexHull_eq_subcomplexGeneratedBy K B
      (boundaryComplex_faces_subset (n + 1) K) ht,
    closure_space_sdiff_space_eq_subcomplexGeneratedBy K T B hTK
      (boundaryComplex_faces_subset (n + 1) K), subcomplexGeneratedBy_space,
    subcomplexGeneratedBy_space]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := B'.mem_space_iff.mp hx
    obtain ⟨u, hu, hsu, hucard⟩ := exists_face_superset_card_eq_of_isPLSphere B' hB' hs
    have hxu := convexHull_mono (Finset.coe_subset.mpr hsu) hxs
    obtain ⟨huK, huB⟩ := (hmem hucard).mp hu
    by_cases hut : u ⊆ t
    · have huT : u ∈ T.faces := ⟨hut, K.nonempty_of_mem_faces huK, fun heq => by
        have hc := congrArg Finset.card heq
        omega⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨u, ⟨huT, by
        change u ∉ B.faces
        simpa only [ite_eq_left hut] using huB⟩, hxu⟩)
    · exact Or.inl (mem_iUnion₂.mpr ⟨u, ⟨by simpa only [ite_eq_right hut] using huB, hut⟩, hxu⟩)
  · rintro x (hx | hx)
    · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      obtain ⟨u, hu, hsu, hucard⟩ := exists_face_superset_card_eq_of_isPLSphere B hB hs.1
      have hut : ¬u ⊆ t := fun h => hs.2 (hsu.trans h)
      have huL : u ∈ B'.faces := (hmem hucard).mpr
        ⟨boundaryComplex_faces_subset (n + 1) K hu, by simpa only [ite_eq_right hut] using hu⟩
      exact B'.convexHull_subset_space huL (convexHull_mono (Finset.coe_subset.mpr hsu) hxs)
    · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      obtain ⟨u, hu, hsu, hucard⟩ := exists_face_superset_card_eq_of_isPLSphere T hT hs.1
      have huB : u ∉ B.faces := fun h => hs.2 (B.down_closed h hsu (T.nonempty_of_mem_faces hs.1))
      have huL : u ∈ B'.faces := (hmem hucard).mpr
        ⟨hTK hu, by simpa only [ite_eq_left hu.1] using huB⟩
      exact B'.convexHull_subset_space huL (convexHull_mono (Finset.coe_subset.mpr hsu) hxs)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TetrahedronDeletion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_frontier_of_delete_free_tetrahedron
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces] (hK : IsPLBall 3 K.space) (hL : IsPLBall 3 L.space)
    (hLK : L.faces ⊆ K.faces) {t : Finset (EuclideanSpace ℝ (Fin 3))}
    (ht : t ∈ K.faces) (htcard : t.card = 4)
    (hdelete : ∀ u ∈ K.faces, u.card = 4 → (u ∈ L.faces ↔ u ≠ t))
    (hD : IsPLBall 2 (frontier K.space ∩ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))))
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (htU : convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) ⊆ U) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn h univ univ ∧ h '' frontier K.space = frontier L.space ∧ EqOn h id Uᶜ := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let S := frontier K.space
  let Q := convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))
  let D := S ∩ Q
  let A := closure (S \ D)
  have hQclosed : IsClosed Q := (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hQK : Q ⊆ K.space := K.convexHull_subset_space ht
  have hSQ : D ⊆ frontier Q := by
    rintro x ⟨hxS, hxQ⟩
    exact ⟨subset_closure hxQ, fun hxint => hxS.2 (interior_mono hQK hxint)⟩
  have hS : IsPLSphere 2 S := hK.isPLSphere_frontier
  have hDS : D ⊆ S := inter_subset_left
  have hA : IsPLBall 2 A := hS.isPLBall_closure_sdiff hD hDS
  obtain ⟨f, hf⟩ := hD
  have hJ : D ∩ A = f '' stdSimplexBoundary 2 :=
    hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hf hDS
  have hAS : A ⊆ S := closure_minimal sdiff_subset isClosed_frontier
  have hQA : Q ∩ A ⊆ f '' stdSimplexBoundary 2 := by
    rintro x ⟨hxQ, hxA⟩
    rw [← hJ]
    exact ⟨⟨hAS hxA, hxQ⟩, hxA⟩
  have hdense : A ⊆ closure (A \ Q) := by
    apply closure_mono
    rintro x ⟨hxS, hxD⟩
    exact ⟨subset_closure ⟨hxS, hxD⟩, fun hxQ => hxD ⟨hxS, hxQ⟩⟩
  have hpush : HasPushPropertyAt Q D :=
    (hasPushProperty_convexHull_simplex t (K.indep ht) htcard).2 D ⟨f, hf⟩ hSQ
  obtain ⟨h, hh, -, -, hfix, himage⟩ :=
    hpush.exists_homeomorph_fixed_on_of_inter_subset hf hA.isPolyhedron hQA hdense hU htU
  have hSA : D ∪ A = S := by
    apply Subset.antisymm (union_subset hDS hAS)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr (subset_closure ⟨hx, hxD⟩)
  rw [hSA] at himage
  have hAeq : A = closure (S \ Q) := by
    apply congrArg closure
    ext x
    simp only [mem_sdiff, mem_inter_iff, D]
    tauto
  have hside : closure (frontier Q \ D) = closure (frontier Q \ S) := by
    apply congrArg closure
    ext x
    constructor
    · rintro ⟨hxQ, hxD⟩
      exact ⟨hxQ, fun hxS => hxD ⟨hxS, hQclosed.frontier_subset hxQ⟩⟩
    · rintro ⟨hxQ, hxS⟩
      exact ⟨hxQ, fun hxD => hxS hxD.1⟩
  have htarget : frontier L.space = A ∪ closure (frontier Q \ D) := by
    have hbd := boundaryComplex_space_of_delete_facet (n := 2) K L hK hL hLK ht htcard hdelete
    rw [← frontier_space_eq_boundaryComplex_space hK.isCombinatorialManifoldWithBoundary,
      ← frontier_space_eq_boundaryComplex_space hL.isCombinatorialManifoldWithBoundary,
      ← frontier_convexHull_eq_simplexBoundary (K.indep ht) (by
        simpa only [finrank_euclideanSpace, Fintype.card_fin] using htcard)] at hbd
    rw [hAeq, hside]
    exact hbd
  refine ⟨h, hh, ?_, hfix⟩
  exact (himage.trans (union_comm _ _)).trans htarget.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TetrahedronDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConeFreeFace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem frontier_coneComplex_inter_convexHull_insert [dE : DecidableEq E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 2) (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    {p : E} (hp : IsConeBase p L) (hL : IsPLBall (n + 1) L.space)
    {t s : Finset E} (ht : t ∈ L.faces) (hs : s.Nonempty)
    (htrace : (boundaryComplex (n + 1) L).space ∩ convexHull ℝ (t : Set E) =
      ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset E) : Set E)) :
    frontier (coneComplex hp).space ∩ convexHull ℝ ((insert p t : Finset E) : Set E) =
      convexHull ℝ (t : Set E) ∪
        ⋃ v ∈ s, convexHull ℝ ((insert p (t.erase v) : Finset E) : Set E) := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let hpB := hp.of_faces_subset (boundaryComplex_faces_subset (n + 1) L)
  have hpt : p ∉ t := hp.notMem_face ht
  have hapex : p ∈ ⋃ v ∈ s, convexHull ℝ ((insert p (t.erase v) : Finset E) : Set E) := by
    obtain ⟨v, hv⟩ := hs
    exact mem_iUnion₂.mpr ⟨v, hv, subset_convexHull ℝ _ (Finset.mem_insert_self _ _)⟩
  rw [frontier_coneComplex hn hp hL]
  apply Subset.antisymm
  · rintro x ⟨hxL | hxB, hxT⟩
    · rcases exists_combo_of_mem_convexHull_insert hpt hxT with rfl | ⟨z, hz, r, hr, -, hxr⟩
      · exact (hp.notMem_space hxL).elim
      · have hxz := hp.radial z (L.convexHull_subset_space ht hz) x hxL r hr hxr
        exact Or.inl (hxz.symm ▸ hz)
    · rcases (mem_coneComplex_space_iff hpB).mp hxB with rfl | ⟨z, hz, r, hr, hr1, rfl⟩
      · exact Or.inr hapex
      · rcases exists_combo_of_mem_convexHull_insert hpt hxT with hxp | ⟨w, hw, q, hq, -, hxq⟩
        · rw [hxp]
          exact Or.inr hapex
        · have hzw := hp.radial.eq_of_add_smul_eq (boundaryComplex_space_subset (n + 1) L hz)
            (L.convexHull_subset_space ht hw) hr hq hxq
          have hzT : z ∈ convexHull ℝ (t : Set E) := hzw.symm ▸ hw
          obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp (htrace ▸ (show z ∈
            (boundaryComplex (n + 1) L).space ∩ convexHull ℝ (t : Set E) from ⟨hz, hzT⟩))
          exact Or.inr (mem_iUnion₂.mpr ⟨v, hv, mem_convexHull_insert_of_combo hzv hr.le hr1⟩)
  · rintro x (hxT | hxR)
    · exact ⟨Or.inl (L.convexHull_subset_space ht hxT),
        convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p t)) hxT⟩
    · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxR
      have hxT := convexHull_mono (Finset.coe_subset.mpr
        (Finset.insert_subset_insert p (Finset.erase_subset v t))) hxv
      refine ⟨Or.inr ?_, hxT⟩
      rcases exists_combo_of_mem_convexHull_insert (show p ∉ t.erase v from
        fun h => hpt (Finset.mem_of_mem_erase h)) hxv with rfl | ⟨z, hz, r, hr, hr1, rfl⟩
      · exact apex_mem_coneComplex_space hpB
      · have hzB : z ∈ (boundaryComplex (n + 1) L).space :=
          (htrace.symm ▸ (show z ∈ ⋃ w ∈ s, convexHull ℝ ((t.erase w : Finset E) : Set E) from
            mem_iUnion₂.mpr ⟨v, hv, hz⟩)).1
        exact (mem_coneComplex_space_iff hpB).mpr (Or.inr ⟨z, hzB, r, hr, hr1, rfl⟩)

theorem isPLBall_frontier_coneComplex_inter_convexHull_insert [dE : DecidableEq E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 2) (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    {p : E} (hp : IsConeBase p L) (hL : IsPLBall (n + 1) L.space)
    {t s : Finset E} (ht : t ∈ L.faces) (htcard : t.card = n + 2)
    (hs : s.Nonempty) (hst : s ⊆ t) (hsne : s ≠ t)
    (htrace : (boundaryComplex (n + 1) L).space ∩ convexHull ℝ (t : Set E) =
      ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset E) : Set E)) :
    IsPLBall (n + 1) (frontier (coneComplex hp).space ∩
      convexHull ℝ ((insert p t : Finset E) : Set E)) := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hpt : p ∉ t := hp.notMem_face ht
  have hps : p ∉ s := fun h => hpt (hst h)
  have hT : AffineIndependent ℝ ((↑) : ↥(insert p t : Finset E) → E) := by
    have h := hp.indep t ht
    rwa [← Finset.coe_insert] at h
  have hTcard : (insert p t).card = (n + 1) + 2 := by
    rw [Finset.card_insert_of_notMem hpt, htcard]
  have hsT : insert p s ⊆ insert p t := Finset.insert_subset_insert p hst
  have hne : insert p s ≠ insert p t := by
    intro heq
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hst, hsne⟩)
    have hc := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hps, Finset.card_insert_of_notMem hpt] at hc
    omega
  have hball := isPLBall_simplexAvoiding_singleton hT hTcard hsT (Finset.insert_nonempty p s) hne
  rw [simplexAvoiding_singleton_space] at hball
  rw [frontier_coneComplex_inter_convexHull_insert hn L hp hL ht hs htrace]
  have heq : (⋃ v ∈ insert p s, convexHull ℝ (((insert p t).erase v : Finset E) : Set E)) =
      convexHull ℝ (t : Set E) ∪
        ⋃ v ∈ s, convexHull ℝ ((insert p (t.erase v) : Finset E) : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Or.inl (by simpa only [Finset.erase_insert hpt] using hxv)
      · exact Or.inr (mem_iUnion₂.mpr ⟨v, hv, by
          simpa only [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hv hps).symm] using hxv⟩)
    · rintro (hx | hx)
      · exact mem_iUnion₂.mpr ⟨p, Finset.mem_insert_self p s, by
          simpa only [Finset.erase_insert hpt] using hx⟩
      · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨v, Finset.mem_insert_of_mem hv, by
          simpa only [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hv hps).symm] using hxv⟩
  exact heq ▸ hball

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConeFreeFace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConeDeletion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_coneComplex_eraseTriangleComplex_tetrahedron_iff [dE : DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {p : E} (hp : IsConeBase p K)
    (hcard : ∀ s ∈ K.faces, s.card ≤ 3) {t : Finset E} (ht : t ∈ K.faces)
    {u : Finset E} (hucard : u.card = 4) :
    u ∈ (coneComplex (hp.of_faces_subset (eraseTriangleComplex_faces_subset K t))).faces ↔
      u ∈ (coneComplex hp).faces ∧ u ≠ insert p t := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hpt : p ∉ t := hp.notMem_face ht
  constructor
  · rintro (hu | rfl | ⟨s, hs, rfl⟩)
    · have hle := hcard u (eraseTriangleComplex_faces_subset K t hu)
      omega
    · simp only [Finset.card_singleton] at hucard
      omega
    · have hsK := eraseTriangleComplex_faces_subset K t hs
      have hps : p ∉ s := hp.notMem_face hsK
      have hscard : s.card = 3 := by
        rw [Finset.card_insert_of_notMem hps] at hucard
        omega
      have hst := ((mem_eraseTriangleComplex_triangle_iff K t hcard hscard).mp hs).2
      refine ⟨Or.inr (Or.inr ⟨s, hsK, rfl⟩), ?_⟩
      intro heq
      have h := congrArg (fun r : Finset E => r.erase p) heq
      rw [Finset.erase_insert hps, Finset.erase_insert hpt] at h
      exact hst h
  · rintro ⟨hu | rfl | ⟨s, hs, rfl⟩, hut⟩
    · have hle := hcard u hu
      omega
    · simp only [Finset.card_singleton] at hucard
      omega
    · have hps : p ∉ s := hp.notMem_face hs
      have hscard : s.card = 3 := by
        rw [Finset.card_insert_of_notMem hps] at hucard
        omega
      refine Or.inr (Or.inr ⟨s, ?_, rfl⟩)
      apply (mem_eraseTriangleComplex_triangle_iff K t hcard hscard).mpr
      exact ⟨hs, fun hst => hut (congrArg (fun r : Finset E => insert p r) hst)⟩

theorem exists_isPLHomeomorphOn_frontier_coneComplex_eraseTriangleComplex
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    {p : EuclideanSpace ℝ (Fin 3)} (hp : IsConeBase p K) (hK : IsPLBall 2 K.space)
    {t s : Finset (EuclideanSpace ℝ (Fin 3))} (ht : t ∈ K.faces) (htcard : t.card = 3)
    (hs : s.Nonempty) (hst : s ⊆ t) (hsne : s ≠ t)
    (htrace : (@boundaryComplex _ _ _ (Classical.decEq _) 2 K).space ∩
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) =
        ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset _) : Set (EuclideanSpace ℝ (Fin 3))))
    (hR : IsPLBall 2 (eraseTriangleComplex K t).space)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (htU : convexHull ℝ ((insert p t : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) ⊆ U) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn h univ univ ∧
      h '' frontier (@coneComplex _ _ _ (Classical.decEq _) p K hp).space =
        frontier (@coneComplex _ _ _ (Classical.decEq _) p (eraseTriangleComplex K t)
          (hp.of_faces_subset (eraseTriangleComplex_faces_subset K t))).space ∧ EqOn h id Uᶜ := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let R := eraseTriangleComplex K t
  let hpR := hp.of_faces_subset (eraseTriangleComplex_faces_subset K t)
  have hRfin : Finite R.faces := (eraseTriangleComplex_faces_finite K t).to_subtype
  have hCfin : Finite (coneComplex hp).faces := (coneComplex_faces_finite hp (Set.toFinite
      K.faces)).to_subtype
  have hC'fin : Finite (coneComplex hpR).faces :=
    (coneComplex_faces_finite hpR (eraseTriangleComplex_faces_finite K t)).to_subtype
  have hsub : (coneComplex hpR).faces ⊆ (coneComplex hp).faces := by
    rintro u (hu | rfl | ⟨s, hs, rfl⟩)
    · exact Or.inl (eraseTriangleComplex_faces_subset K t hu)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨s, eraseTriangleComplex_faces_subset K t hs, rfl⟩)
  have htop : insert p t ∈ (coneComplex hp).faces := Or.inr (Or.inr ⟨t, ht, rfl⟩)
  have htopcard : (insert p t).card = 4 := by rw [Finset.card_insert_of_notMem (hp.notMem_face ht),
      htcard]
  have hcard : ∀ s ∈ K.faces, s.card ≤ 3 := fun s hs => card_le_of_isPLBall K hK hs
  have hdelete : ∀ u ∈ (coneComplex hp).faces, u.card = 4 →
      (u ∈ (coneComplex hpR).faces ↔ u ≠ insert p t) := by
    intro u hu hucard
    simpa only [hu, true_and] using mem_coneComplex_eraseTriangleComplex_tetrahedron_iff K hp hcard
        ht hucard
  exact exists_isPLHomeomorphOn_frontier_of_delete_free_tetrahedron (coneComplex hp) (coneComplex
      hpR)
    (hp.isPLBall_of_isPLBall hK) (hpR.isPLBall_of_isPLBall hR) hsub htop htopcard hdelete
    (isPLBall_frontier_coneComplex_inter_convexHull_insert (n := 1) (by simp) K hp hK ht htcard
      hs hst hsne (by simpa only [Finset.coe_erase] using htrace)) hU (by simpa only
          [Finset.coe_insert] using htU)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConeDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConeStraightening.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_isPLHomeomorphOn_straighten_cone_of_isGlueIso_planar
    [dE : DecidableEq (EuclideanSpace ℝ (Fin 3))] [dP : DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) [Finite K.faces] [Finite L.faces]
    {p : EuclideanSpace ℝ (Fin 3)} (hp : IsConeBase p K) (hL : IsPLBall 2 L.space)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hIso : IsGlueIso K L φ ψ)
    {t₀ : Finset (EuclideanSpace ℝ (Fin 3))} (ht₀ : t₀ ∈ K.faces) (ht₀card : t₀.card = 3)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hKU : (coneComplex hp).space ⊆ U) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn h univ univ ∧ h '' frontier (coneComplex hp).space =
        frontier (convexHull ℝ ((insert p t₀ : Finset _) : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      EqOn h id Uᶜ := by
  cases Subsingleton.elim dE (Classical.decEq _)
  cases Subsingleton.elim dP (Classical.decEq _)
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  have hK : IsPLBall 2 K.space := hL.of_isPLHomeomorphOn hIso.symm.isPLHomeomorphOn
  by_cases heq : K.space = convexHull ℝ (t₀ : Set (EuclideanSpace ℝ (Fin 3)))
  · have hspace : (coneComplex hp).space =
        convexHull ℝ ((insert p t₀ : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext x
      rw [mem_coneComplex_space_iff, heq]
      constructor
      · rintro (rfl | ⟨z, hz, r, hr, hr1, rfl⟩)
        · exact subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
        · exact mem_convexHull_insert_of_combo hz hr.le hr1
      · exact exists_combo_of_mem_convexHull_insert (hp.notMem_face ht₀)
    refine ⟨Homeomorph.refl _, ?_, ?_, fun _ _ => rfl⟩
    · exact ⟨bijOn_id univ, isPiecewiseAffineOn_id isOpen_univ,
        (isPiecewiseAffineOn_id isOpen_univ).congr fun _ hx => (bijOn_id univ).invOn_invFunOn.1 hx⟩
    · change id '' frontier (coneComplex hp).space = _
      rw [image_id, hspace]
  · obtain ⟨t, s, ht, htcard, htt₀, hs, hst, hscard, htrace, -, hball⟩ :=
      exists_isPLBall_eraseTriangleComplex_of_isGlueIso_planar K L hIso hL ht₀ ht₀card heq
    have hsne : s ≠ t := by
      intro h
      have hc := congrArg Finset.card h
      omega
    have htU : convexHull ℝ ((insert p t : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) ⊆ U :=
      ((coneComplex hp).convexHull_subset_space (Or.inr (Or.inr ⟨t, ht, rfl⟩))).trans hKU
    obtain ⟨g, hg, hgK, hgfix⟩ := exists_isPLHomeomorphOn_frontier_coneComplex_eraseTriangleComplex
      K hp hK ht htcard (K.nonempty_of_mem_faces hs) hst hsne
      (by simpa only [Finset.coe_erase] using htrace) hball hU (by simpa only [Finset.coe_insert]
          using htU)
    let K' := eraseTriangleComplex K t
    let L' := eraseTriangleComplex L (t.image φ)
    let _ : Finite K'.faces := (eraseTriangleComplex_faces_finite K t).to_subtype
    let _ : Finite L'.faces := (eraseTriangleComplex_faces_finite L (t.image φ)).to_subtype
    let hp' := hp.of_faces_subset (eraseTriangleComplex_faces_subset K t)
    have hIso' : IsGlueIso K' L' φ ψ := hIso.eraseTriangleComplex ht
    have hL' : IsPLBall 2 L'.space := hball.of_isPLHomeomorphOn hIso'.isPLHomeomorphOn
    have ht₀' : t₀ ∈ K'.faces :=
      (mem_eraseTriangleComplex_triangle_iff K t
        (fun u hu => card_le_of_isPLBall K hK hu) ht₀card).mpr ⟨ht₀, htt₀.symm⟩
    have hK'U : (coneComplex hp').space ⊆ U := by
      intro x hx
      apply hKU
      rcases (mem_coneComplex_space_iff hp').mp hx with rfl | ⟨z, hz, r, hr, hr1, rfl⟩
      · exact apex_mem_coneComplex_space hp
      · exact (mem_coneComplex_space_iff hp).mpr (Or.inr ⟨z,
          space_mono_of_faces_subset (eraseTriangleComplex_faces_subset K t) hz, r, hr, hr1, rfl⟩)
    obtain ⟨H, hH, hHK, hHfix⟩ := exists_isPLHomeomorphOn_straighten_cone_of_isGlueIso_planar
      K' L' hp' hL' hIso' ht₀' ht₀card hU hK'U
    refine ⟨g.trans H, hg.trans hH, ?_, ?_⟩
    · change (fun x => H (g x)) '' frontier (coneComplex hp).space = _
      rw [← image_image H g, hgK]
      exact hHK
    · intro x hx
      change H (g x) = x
      rw [hgfix hx, id_eq]
      exact hHfix hx
termination_by {u ∈ K.faces | u.card = 3}.ncard
decreasing_by
  exact ncard_triangles_eraseTriangleComplex_lt K t ht htcard (fun u hu => card_le_of_isPLBall K hK
      hu)

theorem isSimplyEmbedded_frontier_coneComplex [dE : DecidableEq (EuclideanSpace ℝ (Fin 3))]
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    {p : EuclideanSpace ℝ (Fin 3)} (hp : IsConeBase p K) (hK : IsPLBall 2 K.space) :
    IsSimplyEmbedded (frontier (coneComplex hp).space) := by
  classical
  cases Subsingleton.elim dE (Classical.decEq _)
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  have hC : IsPLBall 3 (coneComplex hp).space := hp.isPLBall_of_isPLBall hK
  refine ⟨hC.isPLSphere_frontier, fun W hW hWo hCW => ?_⟩
  have hCU : (coneComplex hp).space ⊆ W :=
    DifferentialGeometry.Analysis.IsCompact.subset_of_frontier_subset_convex_open
      hC.isPolyhedron.isCompact hW hWo hCW
  obtain ⟨A, L, φ, ψ, hA, hAfin, hLfin, hL, hIso⟩ := exists_isSubdivision_isGlueIso_planar K hK
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  let hpA := hp.of_isSubdivision hA
  have hAC : (coneComplex hpA).space = (coneComplex hp).space := (coneComplex_isSubdivision hp
      hA).space_eq
  have hAball : IsPLBall 2 A.space := hL.of_isPLHomeomorphOn hIso.symm.isPLHomeomorphOn
  obtain ⟨x, hx⟩ := hAball.nonempty
  obtain ⟨s, hs, -⟩ := A.mem_space_iff.mp hx
  obtain ⟨t, ht, -, htcard⟩ := exists_face_superset_card_eq_of_isPLBall A hAball hs
  obtain ⟨h, hh, himage, hfix⟩ := exists_isPLHomeomorphOn_straighten_cone_of_isGlueIso_planar
    A L hpA hL hIso ht htcard hWo (fun x hx => hCU (hAC ▸ hx))
  refine ⟨insert p t, h, ?_, ?_, hh, ?_, hfix⟩
  · have h := hpA.indep t ht
    rwa [← Finset.coe_insert] at h
  · rw [Finset.card_insert_of_notMem (hpA.notMem_face ht), htcard]
  · rwa [hAC] at himage

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConeStraightening.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConvexStraightening.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_frontier_of_convex
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : Convex ℝ C) (hball : IsPLBall 3 C) :
    IsSimplyEmbedded (frontier C) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  have hS : IsPLSphere 2 (frontier C) := hball.isPLSphere_frontier
  obtain ⟨K, hKfin, hKspace⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLSphere 2 K.space := hKspace.symm ▸ hS
  obtain ⟨p, hp⟩ := hball.interior_nonempty
  let hpK := isConeBase_of_space_subset_frontier_convex hC hball.isPolyhedron.isClosed hp K
      hKspace.le
  have hcone : (coneComplex hpK).space = C :=
    coneComplex_space_eq_of_convex hC hball.isPolyhedron.isCompact (interior_subset hp) hpK hKspace
  obtain ⟨x, hx⟩ := hK.nonempty
  obtain ⟨s, hs, -⟩ := K.mem_space_iff.mp hx
  obtain ⟨t, ht, -, htcard⟩ := exists_face_superset_card_eq_of_isPLSphere K hK hs
  let R := eraseTriangleComplex K t
  let _ : Finite R.faces := (eraseTriangleComplex_faces_finite K t).to_subtype
  have hR : IsPLBall 2 R.space := isPLBall_eraseTriangleComplex_of_isPLSphere_two K hK ht htcard
  let hpR := hpK.of_faces_subset (eraseTriangleComplex_faces_subset K t)
  have hRcone : IsPLBall 3 (coneComplex hpR).space := hpR.isPLBall_of_isPLBall hR
  let _ : Finite (coneComplex hpK).faces := (coneComplex_faces_finite hpK hKfin).to_subtype
  let _ : Finite (coneComplex hpR).faces :=
    (coneComplex_faces_finite hpR (eraseTriangleComplex_faces_finite K t)).to_subtype
  have hsub : (coneComplex hpR).faces ⊆ (coneComplex hpK).faces := by
    rintro u (hu | rfl | ⟨v, hv, rfl⟩)
    · exact Or.inl (eraseTriangleComplex_faces_subset K t hu)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨v, eraseTriangleComplex_faces_subset K t hv, rfl⟩)
  have htop : insert p t ∈ (coneComplex hpK).faces := Or.inr (Or.inr ⟨t, ht, rfl⟩)
  have htopcard : (insert p t).card = 4 := by
    rw [Finset.card_insert_of_notMem (hpK.notMem_face ht), htcard]
  have hdelete : ∀ u ∈ (coneComplex hpK).faces, u.card = 4 →
      (u ∈ (coneComplex hpR).faces ↔ u ≠ insert p t) := by
    intro u hu hucard
    simpa only [hu, true_and] using mem_coneComplex_eraseTriangleComplex_tetrahedron_iff K hpK
      (fun v hv => card_le_of_isPLSphere K hK hv) ht hucard
  have hpatch : frontier (coneComplex hpK).space ∩
      convexHull ℝ ((insert p t : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) =
        convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hcone, ← hKspace]
    exact hpK.space_inter_convexHull_insert ht
  have hD : IsPLBall 2 (frontier (coneComplex hpK).space ∩
      convexHull ℝ ((insert p t : Finset _) : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rw [hpatch]
    exact isPLBall_convexHull_of_affineIndependent t (K.indep ht) htcard
  have hsimple := isSimplyEmbedded_frontier_coneComplex R hpR hR
  refine ⟨hS, fun W hW hWo hSW => ?_⟩
  have hCW : C ⊆ W := DifferentialGeometry.Analysis.IsCompact.subset_of_frontier_subset_convex_open
    hball.isPolyhedron.isCompact hW hWo hSW
  have hconeW : (coneComplex hpK).space ⊆ W := hcone ▸ hCW
  have hRsub : (coneComplex hpR).space ⊆ (coneComplex hpK).space := space_mono_of_faces_subset hsub
  have hRfrontW : frontier (coneComplex hpR).space ⊆ W :=
    hRcone.isPolyhedron.isClosed.frontier_subset.trans (hRsub.trans hconeW)
  obtain ⟨g, hg, hgC, hgfix⟩ := exists_isPLHomeomorphOn_frontier_of_delete_free_tetrahedron
    (coneComplex hpK) (coneComplex hpR) (hcone.symm ▸ hball) hRcone hsub htop htopcard hdelete
    hD hWo (((coneComplex hpK).convexHull_subset_space htop).trans hconeW)
  obtain ⟨T, H, hT, hTcard, hH, hHC, hHfix⟩ := hsimple.2 W hW hWo hRfrontW
  refine ⟨T, g.trans H, hT, hTcard, hg.trans hH, ?_, ?_⟩
  · change (fun x => H (g x)) '' frontier C = _
    rw [← image_image H g, ← hcone, hgC]
    exact hHC
  · intro x hx
    change H (g x) = x
    rw [hgfix hx, id_eq]
    exact hHfix hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConvexStraightening.lean ======
