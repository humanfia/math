-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SurfaceTreeNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSphereRecognition.lean, DifferentialGeometry/Topology/SimplicialComplex/GeometricHomology.lean, DifferentialGeometry/Topology/PiecewiseLinear/BettiPolyhedra.lean, DifferentialGeometry/Topology/PiecewiseLinear/OrderedChainCoordinates.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryHomology.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BallGluingTwo
import Submission.DG.Topology.PiecewiseLinear.BoundaryDerivedNeighborhood
import Submission.DG.Topology.PiecewiseLinear.SurfaceSpanningTrees
import Submission.DG.Topology.PiecewiseLinear.DualCellDecomposition
import Submission.DG.Topology.PiecewiseLinear.EulerPolyhedra
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Submission.DG.Topology.SimplicialComplex.GeometricRealizationHomeomorphism
import Submission.DG.Topology.SimplicialSet.RealizationEulerCharacteristic
import Submission.DG.Topology.Homology.BettiNumber
import Submission.DG.Topology.PiecewiseLinear.ManifoldInvariance
import Submission.DG.Topology.SimplicialComplex.GeometricConnectivity
import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import Submission.DG.Topology.PiecewiseLinear.Orientation
import Submission.DG.Topology.PiecewiseLinear.ComponentComplex
import Submission.DG.Topology.PiecewiseLinear.ManifoldConnectivity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceTreeNeighborhood.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
noncomputable def embeddedVertexFace {K : Geometry.SimplicialComplex ℝ E}
    {V : Type*} (f : V → K.vertices) (v : V) : Finset E :=
  {(f v : E)}

open Classical in
noncomputable def embeddedEdgeFace {K : Geometry.SimplicialComplex ℝ E}
    {V : Type*} (f : V → K.vertices) (u v : V) : Finset E :=
  {(f u : E), (f v : E)}

open Classical in
noncomputable def embeddedGraphDerivedNeighborhood
    (K : Geometry.SimplicialComplex ℝ E) {V : Type*}
    (G : SimpleGraph V) (f : V → K.vertices) : Set E :=
  (⋃ v, (derivedNeighborhoodCell K (embeddedVertexFace f v)).space) ∪
    ⋃ p : {p : V × V // G.Adj p.1 p.2},
      (derivedNeighborhoodCell K (embeddedEdgeFace f p.1.1 p.1.2)).space

open Classical in
theorem mem_embeddedGraphDerivedNeighborhood_iff
    {K : Geometry.SimplicialComplex ℝ E} {V : Type*}
    {G : SimpleGraph V} {f : V → K.vertices} {x : E} :
    x ∈ embeddedGraphDerivedNeighborhood K G f ↔
      (∃ v, x ∈ (derivedNeighborhoodCell K (embeddedVertexFace f v)).space) ∨
      ∃ u v, G.Adj u v ∧
        x ∈ (derivedNeighborhoodCell K (embeddedEdgeFace f u v)).space := by
  constructor
  · rintro (hx | hx)
    · obtain ⟨v, hxv⟩ := mem_iUnion.mp hx
      exact Or.inl ⟨v, hxv⟩
    · obtain ⟨p, hxp⟩ := mem_iUnion.mp hx
      exact Or.inr ⟨p.1.1, p.1.2, p.2, hxp⟩
  · rintro (⟨v, hxv⟩ | ⟨u, v, huv, hx⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨v, hxv⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨(u, v), huv⟩, hx⟩)

open Classical in
theorem embeddedGraphDerivedNeighborhood_subset
    (K : Geometry.SimplicialComplex ℝ E) {V : Type*}
    (G : SimpleGraph V) (f : V → K.vertices) :
    embeddedGraphDerivedNeighborhood K G f ⊆ K.space := by
  intro x hx
  rcases mem_embeddedGraphDerivedNeighborhood_iff.mp hx with ⟨v, hxv⟩ | ⟨u, v, -, huv⟩
  · exact derivedNeighborhoodCell_space_subset K (embeddedVertexFace f v) hxv
  · exact derivedNeighborhoodCell_space_subset K (embeddedEdgeFace f u v) huv

open Classical in
theorem embeddedVertexFace_mem
    {K : Geometry.SimplicialComplex ℝ E} {V : Type*}
    (f : V → K.vertices) (v : V) : embeddedVertexFace f v ∈ K.faces :=
  (f v).2

open Classical in
theorem embeddedEdgeFace_mem
    {K : Geometry.SimplicialComplex ℝ E} {V : Type*}
    {G : SimpleGraph V} {f : V → K.vertices}
    (hmap : ∀ ⦃u v⦄, G.Adj u v → (SimplicialComplex.edgeGraph K).Adj (f u) (f v))
    {u v : V} (huv : G.Adj u v) : embeddedEdgeFace f u v ∈ K.faces :=
  (hmap huv).2

open Classical in
theorem embeddedEdgeFace_card
    {K : Geometry.SimplicialComplex ℝ E} {V : Type*}
    {G : SimpleGraph V} {f : V → K.vertices}
    (hmap : ∀ ⦃u v⦄, G.Adj u v → (SimplicialComplex.edgeGraph K).Adj (f u) (f v))
    {u v : V} (huv : G.Adj u v) : (embeddedEdgeFace f u v).card = 2 :=
  Finset.card_pair (fun h => (hmap huv).1 (Subtype.ext h))

open Classical in
theorem isPLBall_embeddedGraphDerivedNeighborhood_of_isTree
    [FiniteDimensional ℝ E] {V : Type*} [Finite V]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (G : SimpleGraph V) (f : V → K.vertices)
    (hf : Function.Injective f)
    (hmap : ∀ ⦃u v⦄, G.Adj u v → (SimplicialComplex.edgeGraph K).Adj (f u) (f v))
    (hTree : G.IsTree) : IsPLBall 2 (embeddedGraphDerivedNeighborhood K G f) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel _
  let _ : Nonempty V := hTree.connected.nonempty
  let hKB := hK.isCombinatorialManifoldWithBoundary
  by_cases hV : Nontrivial V
  · let _ : Nontrivial V := hV
    obtain ⟨v, hvdeg⟩ := hTree.exists_vert_degree_one_of_nontrivial
    have hvcard : (G.neighborSet v).ncard = 1 := by
      rw [← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree]
      exact hvdeg
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hvcard
    have hvw : G.Adj v w := by
      apply (G.mem_neighborSet v w).mp
      rw [hw]
      exact Set.mem_singleton w
    have hwv : w ≠ v := hvw.symm.ne
    have hadj_eq {u : V} (hu : G.Adj v u) : u = w := by
      have hu' : u ∈ G.neighborSet v := (G.mem_neighborSet v u).mpr hu
      rw [hw] at hu'
      exact Set.mem_singleton_iff.mp hu'
    let W : Set V := {v}ᶜ
    let G' := G.induce W
    let f' : W → K.vertices := fun u => f u.1
    have hf' : Function.Injective f' := fun u z huz => Subtype.ext (hf huz)
    have hmap' : ∀ ⦃u z⦄, G'.Adj u z →
        (SimplicialComplex.edgeGraph K).Adj (f' u) (f' z) := by
      intro u z huz
      exact hmap ((SimpleGraph.induce_adj).mp huz)
    have hTree' : G'.IsTree := by
      exact ⟨hTree.connected.induce_compl_singleton_of_degree_eq_one hvdeg,
        hTree.isAcyclic.induce W⟩
    have hcardlt : Nat.card W < Nat.card V := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
      have htwo : 2 ≤ Fintype.card V := (Nat.succ_le_iff).mpr Fintype.one_lt_card
      have hone : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
      rw [hone]
      omega
    have hprev : IsPLBall 2 (embeddedGraphDerivedNeighborhood K G' f') :=
      isPLBall_embeddedGraphDerivedNeighborhood_of_isTree K hK G' f' hf' hmap' hTree'
    let q := embeddedEdgeFace f v w
    let cv := embeddedVertexFace f v
    let cw := embeddedVertexFace f w
    let A := (derivedNeighborhoodCell K q).space ∪
      (derivedNeighborhoodCell K cv).space
    have hqK : q ∈ K.faces := embeddedEdgeFace_mem hmap hvw
    have hqcard : q.card = 2 := embeddedEdgeFace_card hmap hvw
    have hcvK : cv ∈ K.faces := embeddedVertexFace_mem f v
    have hcwK : cw ∈ K.faces := embeddedVertexFace_mem f w
    have hqcv : q ≠ cv := by
      intro h
      have hc := congrArg Finset.card h
      rw [hqcard] at hc
      simp only [cv, embeddedVertexFace, Finset.card_singleton] at hc
      omega
    have hcvq : cv ⊆ q := by
      simp only [cv, q, embeddedVertexFace, embeddedEdgeFace, Finset.singleton_subset_iff,
        Finset.mem_insert, Finset.mem_singleton, true_or]
    have hqball : IsPLBall 2 (derivedNeighborhoodCell K q).space :=
      hKB.isPLBall_derivedNeighborhoodCell hqK
    have hcvball : IsPLBall 2 (derivedNeighborhoodCell K cv).space :=
      hKB.isPLBall_derivedNeighborhoodCell hcvK
    have hqcvball : IsPLBall 1 ((derivedNeighborhoodCell K q).space ∩
        (derivedNeighborhoodCell K cv).space) :=
      hKB.isPLBall_derivedNeighborhoodCell_inter hqK hcvK hqcv (Or.inr hcvq)
    have hA : IsPLBall 2 A :=
      hKB.isPLBall_union_of_inter_isPLBall_one hqball hcvball
        (derivedNeighborhoodCell_space_subset K q)
        (derivedNeighborhoodCell_space_subset K cv) hqcvball
    have hf_eq {a b : V} (hab : (f a : E) = (f b : E)) : a = b :=
      hf (Subtype.ext hab)
    have hinter : embeddedGraphDerivedNeighborhood K G' f' ∩ A =
        (derivedNeighborhoodCell K cw).space ∩ (derivedNeighborhoodCell K q).space := by
      apply Subset.antisymm
      · rintro x ⟨hxold, hxq | hxcv⟩
        · rcases mem_embeddedGraphDerivedNeighborhood_iff.mp hxold with
            ⟨u, hxu⟩ | ⟨a, b, hab, hxab⟩
          · have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
              (embeddedVertexFace_mem f' u) hqK ⟨x, hxu, hxq⟩
            have hmem : (f' u : E) ∈ q := by
              rcases hcomp with h | h
              · exact Finset.singleton_subset_iff.mp h
              · have hc := Finset.card_le_card h
                rw [hqcard] at hc
                simp only [embeddedVertexFace, Finset.card_singleton] at hc
                omega
            have huvw : u.1 = v ∨ u.1 = w := by
              have h' : (f' u : E) = (f v : E) ∨ (f' u : E) = (f w : E) := by
                simpa only [q, embeddedEdgeFace, Finset.mem_insert, Finset.mem_singleton] using hmem
              exact h'.imp hf_eq hf_eq
            have huv : u.1 ≠ v := by simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using
                u.2
            have huw : u.1 = w := huvw.resolve_left huv
            exact ⟨by simpa only [cw, embeddedVertexFace, f', huw] using hxu, hxq⟩
          · have hrK : embeddedEdgeFace f' a b ∈ K.faces := embeddedEdgeFace_mem hmap' hab
            have hrcard : (embeddedEdgeFace f' a b).card = 2 := embeddedEdgeFace_card hmap' hab
            have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
              hrK hqK ⟨x, hxab, hxq⟩
            have heq : embeddedEdgeFace f' a b = q := by
              rcases hcomp with h | h
              · exact Finset.eq_of_subset_of_card_le h (by rw [hrcard, hqcard])
              · exact (Finset.eq_of_subset_of_card_le h (by rw [hqcard, hrcard])).symm
            have hvab : (f v : E) ∈ embeddedEdgeFace f' a b := by
              rw [heq]
              simp only [q, embeddedEdgeFace, Finset.mem_insert, Finset.mem_singleton, true_or]
            have hva : v = a.1 ∨ v = b.1 := by
              have h' : (f v : E) = (f' a : E) ∨ (f v : E) = (f' b : E) := by
                simpa only [embeddedEdgeFace, Finset.mem_insert, Finset.mem_singleton] using hvab
              exact h'.imp hf_eq hf_eq
            have hav : a.1 ≠ v := by simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using
                a.2
            have hbv : b.1 ≠ v := by simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using
                b.2
            exact (hva.elim (fun h => hav h.symm) (fun h => hbv h.symm)).elim
        · rcases mem_embeddedGraphDerivedNeighborhood_iff.mp hxold with
            ⟨u, hxu⟩ | ⟨a, b, hab, hxab⟩
          · have huK := embeddedVertexFace_mem f' u
            have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
              huK hcvK ⟨x, hxu, hxcv⟩
            have heq : (f' u : E) = (f v : E) := by
              rcases hcomp with h | h
              · simpa only [cv, embeddedVertexFace, Finset.singleton_subset_iff,
                  Finset.mem_singleton] using h
              · symm
                simpa only [cv, embeddedVertexFace, Finset.singleton_subset_iff,
                  Finset.mem_singleton] using h
            have huv : u.1 = v := hf_eq heq
            have huv' : u.1 ≠ v := by simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using
                u.2
            exact (huv' huv).elim
          · have hrK : embeddedEdgeFace f' a b ∈ K.faces := embeddedEdgeFace_mem hmap' hab
            have hrcard : (embeddedEdgeFace f' a b).card = 2 := embeddedEdgeFace_card hmap' hab
            have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
              hrK hcvK ⟨x, hxab, hxcv⟩
            have hvab : (f v : E) ∈ embeddedEdgeFace f' a b := by
              rcases hcomp with h | h
              · have hc := Finset.card_le_card h
                simp only [cv, embeddedVertexFace, Finset.card_singleton] at hc
                rw [hrcard] at hc
                omega
              · exact Finset.singleton_subset_iff.mp h
            have hva : v = a.1 ∨ v = b.1 := by
              have h' : (f v : E) = (f' a : E) ∨ (f v : E) = (f' b : E) := by
                simpa only [embeddedEdgeFace, Finset.mem_insert, Finset.mem_singleton] using hvab
              exact h'.imp hf_eq hf_eq
            have hav : a.1 ≠ v := by simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using
                a.2
            have hbv : b.1 ≠ v := by simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using
                b.2
            exact (hva.elim (fun h => hav h.symm) (fun h => hbv h.symm)).elim
      · rintro x ⟨hxcw, hxq⟩
        have hwW : w ∈ W := by simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using hwv
        refine ⟨mem_embeddedGraphDerivedNeighborhood_iff.mpr (Or.inl ⟨⟨w, hwW⟩, ?_⟩), Or.inl hxq⟩
        simpa only [cw, embeddedVertexFace, f'] using hxcw
    have hcwq : cw ⊆ q := by
      simp only [cw, q, embeddedVertexFace, embeddedEdgeFace, Finset.singleton_subset_iff,
        Finset.mem_insert, Finset.mem_singleton, or_true]
    have hcwqne : cw ≠ q := by
      intro h
      have hc := congrArg Finset.card h
      simp only [cw, embeddedVertexFace, Finset.card_singleton] at hc
      rw [hqcard] at hc
      omega
    have hattach : IsPLBall 1 (embeddedGraphDerivedNeighborhood K G' f' ∩ A) := by
      rw [hinter]
      exact hKB.isPLBall_derivedNeighborhoodCell_inter hcwK hqK hcwqne (Or.inl hcwq)
    have hunion : embeddedGraphDerivedNeighborhood K G' f' ∪ A =
        embeddedGraphDerivedNeighborhood K G f := by
      ext x
      constructor
      · rintro (hxold | hxq | hxcv)
        · rcases mem_embeddedGraphDerivedNeighborhood_iff.mp hxold with
            ⟨u, hxu⟩ | ⟨a, b, hab, hxab⟩
          · exact mem_embeddedGraphDerivedNeighborhood_iff.mpr
              (Or.inl ⟨u.1, by simpa only [f', embeddedVertexFace] using hxu⟩)
          · exact mem_embeddedGraphDerivedNeighborhood_iff.mpr
              (Or.inr ⟨a.1, b.1, (SimpleGraph.induce_adj).mp hab,
                by simpa only [f', embeddedEdgeFace] using hxab⟩)
        · exact mem_embeddedGraphDerivedNeighborhood_iff.mpr (Or.inr ⟨v, w, hvw, hxq⟩)
        · exact mem_embeddedGraphDerivedNeighborhood_iff.mpr (Or.inl ⟨v, hxcv⟩)
      · intro hx
        rcases mem_embeddedGraphDerivedNeighborhood_iff.mp hx with
            ⟨u, hxu⟩ | ⟨a, b, hab, hxab⟩
        · by_cases huv : u = v
          · subst u
            exact Or.inr (Or.inr hxu)
          · have huW : u ∈ W := by simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff]
            exact Or.inl (mem_embeddedGraphDerivedNeighborhood_iff.mpr
              (Or.inl ⟨⟨u, huW⟩, by simpa only [f', embeddedVertexFace] using hxu⟩))
        · by_cases hav : a = v
          · subst a
            have hbw : b = w := hadj_eq hab
            subst b
            exact Or.inr (Or.inl hxab)
          · by_cases hbv : b = v
            · subst b
              have haw : a = w := hadj_eq hab.symm
              subst a
              have hxq' : x ∈ (derivedNeighborhoodCell K q).space := by
                simpa only [q, embeddedEdgeFace, Finset.pair_comm] using hxab
              exact Or.inr (Or.inl hxq')
            · have haW : a ∈ W := by simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff]
              have hbW : b ∈ W := by simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff]
              have hab' : G'.Adj ⟨a, haW⟩ ⟨b, hbW⟩ := (SimpleGraph.induce_adj).mpr hab
              exact Or.inl (mem_embeddedGraphDerivedNeighborhood_iff.mpr
                (Or.inr ⟨⟨a, haW⟩, ⟨b, hbW⟩, hab',
                  by simpa only [f', embeddedEdgeFace] using hxab⟩))
    have hU := hKB.isPLBall_union_of_inter_isPLBall_one hprev hA
      (embeddedGraphDerivedNeighborhood_subset K G' f')
      (union_subset (derivedNeighborhoodCell_space_subset K q)
        (derivedNeighborhoodCell_space_subset K cv)) hattach
    rwa [hunion] at hU
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
    let _ : Subsingleton V := hsub
    let v : V := Classical.choice (inferInstance : Nonempty V)
    have heq : embeddedGraphDerivedNeighborhood K G f =
        (derivedNeighborhoodCell K (embeddedVertexFace f v)).space := by
      ext x
      constructor
      · intro hx
        rcases mem_embeddedGraphDerivedNeighborhood_iff.mp hx with
            ⟨u, hxu⟩ | ⟨u, w, huw, -⟩
        · simpa only [Subsingleton.elim u v] using hxu
        · have huv : u = v := Subsingleton.elim _ _
          have hwv' : w = v := Subsingleton.elim _ _
          have hvv : G.Adj v v := by simpa only [huv, hwv'] using huw
          exact (G.loopless.irrefl v hvv).elim
      · intro hx
        exact mem_embeddedGraphDerivedNeighborhood_iff.mpr (Or.inl ⟨v, hx⟩)
    rw [heq]
    exact hKB.isPLBall_derivedNeighborhoodCell (embeddedVertexFace_mem f v)
termination_by Nat.card V
decreasing_by exact hcardlt

open Classical in
noncomputable def embeddedDualTreeDerivedNeighborhood
    (K : Geometry.SimplicialComplex ℝ E) {V : Type*}
    (G : SimpleGraph V) (f : V → {s : Finset E // s ∈ K.faces ∧ s.card = 3}) : Set E :=
  (⋃ u, (derivedNeighborhoodCell K (f u).1).space) ∪
    ⋃ u, ⋃ v, ⋃ (_ : G.Adj u v),
      (derivedNeighborhoodCell K ((f u).1 ∩ (f v).1)).space

open Classical in
theorem mem_embeddedDualTreeDerivedNeighborhood_iff
    (K : Geometry.SimplicialComplex ℝ E) {V : Type*}
    (G : SimpleGraph V) (f : V → {s : Finset E // s ∈ K.faces ∧ s.card = 3}) {x : E} :
    x ∈ embeddedDualTreeDerivedNeighborhood K G f ↔
      (∃ u, x ∈ (derivedNeighborhoodCell K (f u).1).space) ∨
      ∃ u v, G.Adj u v ∧
        x ∈ (derivedNeighborhoodCell K ((f u).1 ∩ (f v).1)).space := by
  simp only [embeddedDualTreeDerivedNeighborhood, mem_union, mem_iUnion, exists_prop]

theorem embeddedDualTreeDerivedNeighborhood_subset
    (K : Geometry.SimplicialComplex ℝ E) {V : Type*}
    (G : SimpleGraph V) (f : V → {s : Finset E // s ∈ K.faces ∧ s.card = 3}) :
    embeddedDualTreeDerivedNeighborhood K G f ⊆ K.space := by
  classical
  intro x hx
  rcases (mem_embeddedDualTreeDerivedNeighborhood_iff K G f).mp hx with
      ⟨u, hxu⟩ | ⟨u, v, -, hxuv⟩
  · exact derivedNeighborhoodCell_space_subset K (f u).1 hxu
  · exact derivedNeighborhoodCell_space_subset K ((f u).1 ∩ (f v).1) hxuv

open Classical in
theorem embeddedDualEdgeFace_mem
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {V : Type*} {G : SimpleGraph V}
    {f : V → {s : Finset E // s ∈ K.faces ∧ s.card = 3}}
    (hmap : ∀ ⦃u v⦄, G.Adj u v → (dualGraph 2 K).Adj (f u) (f v))
    {u v : V} (huv : G.Adj u v) : (f u).1 ∩ (f v).1 ∈ K.faces :=
  (SimplicialComplex.mem_facesOfCard K.toPreAbstractSimplicialComplex).mp
    (dualGraph_sharedFace_mem_facesOfCard_two K (hmap huv)) |>.1

open Classical in
theorem embeddedDualEdgeFace_card
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {V : Type*} {G : SimpleGraph V}
    {f : V → {s : Finset E // s ∈ K.faces ∧ s.card = 3}}
    (hmap : ∀ ⦃u v⦄, G.Adj u v → (dualGraph 2 K).Adj (f u) (f v))
    {u v : V} (huv : G.Adj u v) : ((f u).1 ∩ (f v).1).card = 2 :=
  (SimplicialComplex.mem_facesOfCard K.toPreAbstractSimplicialComplex).mp
    (dualGraph_sharedFace_mem_facesOfCard_two K (hmap huv)) |>.2

open Classical in
theorem isPLBall_embeddedDualTreeDerivedNeighborhood_of_isTree
    [FiniteDimensional ℝ E] {V : Type*} [Finite V]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (G : SimpleGraph V)
    (f : V → {s : Finset E // s ∈ K.faces ∧ s.card = 3})
    (hf : Function.Injective f)
    (hmap : ∀ ⦃u v⦄, G.Adj u v → (dualGraph 2 K).Adj (f u) (f v))
    (hTree : G.IsTree) : IsPLBall 2 (embeddedDualTreeDerivedNeighborhood K G f) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel _
  let _ : Nonempty V := hTree.connected.nonempty
  let hKB := hK.isCombinatorialManifoldWithBoundary
  by_cases hV : Nontrivial V
  · let _ : Nontrivial V := hV
    obtain ⟨v, hvdeg⟩ := hTree.exists_vert_degree_one_of_nontrivial
    have hvcard : (G.neighborSet v).ncard = 1 := by
      rw [← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree]
      exact hvdeg
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hvcard
    have hvw : G.Adj v w := by
      apply (G.mem_neighborSet v w).mp
      rw [hw]
      exact Set.mem_singleton w
    have hwv : w ≠ v := hvw.symm.ne
    have hadj_eq {u : V} (hu : G.Adj v u) : u = w := by
      have hu' : u ∈ G.neighborSet v := (G.mem_neighborSet v u).mpr hu
      rw [hw] at hu'
      exact Set.mem_singleton_iff.mp hu'
    let W : Set V := {v}ᶜ
    let G' := G.induce W
    let f' : W → {s : Finset E // s ∈ K.faces ∧ s.card = 3} := fun u => f u.1
    have hf' : Function.Injective f' := fun u z huz => Subtype.ext (hf huz)
    have hmap' : ∀ ⦃u z⦄, G'.Adj u z → (dualGraph 2 K).Adj (f' u) (f' z) := by
      intro u z huz
      exact hmap ((SimpleGraph.induce_adj).mp huz)
    have hTree' : G'.IsTree := by
      exact ⟨hTree.connected.induce_compl_singleton_of_degree_eq_one hvdeg,
        hTree.isAcyclic.induce W⟩
    have hcardlt : Nat.card W < Nat.card V := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
      have htwo : 2 ≤ Fintype.card V := (Nat.succ_le_iff).mpr Fintype.one_lt_card
      have hone : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
      rw [hone]
      omega
    have hprev : IsPLBall 2 (embeddedDualTreeDerivedNeighborhood K G' f') :=
      isPLBall_embeddedDualTreeDerivedNeighborhood_of_isTree K hK G' f' hf' hmap' hTree'
    let q := (f v).1 ∩ (f w).1
    let cv := (f v).1
    let cw := (f w).1
    let A := (derivedNeighborhoodCell K q).space ∪
      (derivedNeighborhoodCell K cv).space
    have hqK : q ∈ K.faces := embeddedDualEdgeFace_mem K hmap hvw
    have hqcard : q.card = 2 := embeddedDualEdgeFace_card K hmap hvw
    have hcvK : cv ∈ K.faces := (f v).2.1
    have hcvcard : cv.card = 3 := (f v).2.2
    have hcwK : cw ∈ K.faces := (f w).2.1
    have hcwcard : cw.card = 3 := (f w).2.2
    have hqcv : q ≠ cv := by
      intro h
      have hc := congrArg Finset.card h
      rw [hqcard, hcvcard] at hc
      omega
    have hqcvsub : q ⊆ cv := Finset.inter_subset_left
    have hqball : IsPLBall 2 (derivedNeighborhoodCell K q).space :=
      hKB.isPLBall_derivedNeighborhoodCell hqK
    have hcvball : IsPLBall 2 (derivedNeighborhoodCell K cv).space :=
      hKB.isPLBall_derivedNeighborhoodCell hcvK
    have hqcvball : IsPLBall 1 ((derivedNeighborhoodCell K q).space ∩
        (derivedNeighborhoodCell K cv).space) :=
      hKB.isPLBall_derivedNeighborhoodCell_inter hqK hcvK hqcv (Or.inl hqcvsub)
    have hA : IsPLBall 2 A :=
      hKB.isPLBall_union_of_inter_isPLBall_one hqball hcvball
        (derivedNeighborhoodCell_space_subset K q)
        (derivedNeighborhoodCell_space_subset K cv) hqcvball
    have hf_eq {a b : V} (hab : (f a).1 = (f b).1) : a = b :=
      hf (Subtype.ext hab)
    have hcofacesq : faceCofaces K q 3 = {(f v).1, (f w).1} := by
      simpa only [q] using faceCofaces_sharedFace_eq_pair K hK (hmap hvw)
    have hnodeq {u : V} (hqu : q ⊆ (f u).1) : u = v ∨ u = w := by
      have huco : (f u).1 ∈ faceCofaces K q 3 :=
        (mem_faceCofaces K).mpr ⟨(f u).2.1, (f u).2.2, hqu⟩
      rw [hcofacesq] at huco
      simp only [Finset.mem_insert, Finset.mem_singleton] at huco
      exact huco.imp hf_eq hf_eq
    have hinter : embeddedDualTreeDerivedNeighborhood K G' f' ∩ A =
        (derivedNeighborhoodCell K cw).space ∩ (derivedNeighborhoodCell K q).space := by
      apply Subset.antisymm
      · rintro x ⟨hxold, hxq | hxcv⟩
        · rcases mem_embeddedDualTreeDerivedNeighborhood_iff K G' f' |>.mp hxold with
              ⟨u, hxu⟩ | ⟨a, b, hab, hxab⟩
          · have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
                (f' u).2.1 hqK ⟨x, hxu, hxq⟩
            have hqu : q ⊆ (f' u).1 := by
              rcases hcomp with h | h
              · have hc := Finset.card_le_card h
                rw [(f' u).2.2, hqcard] at hc
                omega
              · exact h
            have huvw : u.1 = v ∨ u.1 = w := hnodeq hqu
            have huv : u.1 ≠ v := by
              simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using u.2
            have huw : u.1 = w := huvw.resolve_left huv
            exact ⟨by simpa only [cw, f', huw] using hxu, hxq⟩
          · let r := (f' a).1 ∩ (f' b).1
            have hrK : r ∈ K.faces := embeddedDualEdgeFace_mem K hmap' hab
            have hrcard : r.card = 2 := embeddedDualEdgeFace_card K hmap' hab
            have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
              hrK hqK ⟨x, hxab, hxq⟩
            have heq : r = q := by
              rcases hcomp with h | h
              · exact Finset.eq_of_subset_of_card_le h (by rw [hrcard, hqcard])
              · exact (Finset.eq_of_subset_of_card_le h (by rw [hqcard, hrcard])).symm
            have haq : a.1 = v ∨ a.1 = w := hnodeq (by
              rw [← heq]
              exact Finset.inter_subset_left)
            have hbq : b.1 = v ∨ b.1 = w := hnodeq (by
              rw [← heq]
              exact Finset.inter_subset_right)
            have hav : a.1 ≠ v := by
              simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using a.2
            have hbv : b.1 ≠ v := by
              simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using b.2
            have haw : a.1 = w := haq.resolve_left hav
            have hbw : b.1 = w := hbq.resolve_left hbv
            exact (hab.ne (Subtype.ext (haw.trans hbw.symm))).elim
        · rcases mem_embeddedDualTreeDerivedNeighborhood_iff K G' f' |>.mp hxold with
              ⟨u, hxu⟩ | ⟨a, b, hab, hxab⟩
          · have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
                (f' u).2.1 hcvK ⟨x, hxu, hxcv⟩
            have heq : (f' u).1 = cv := by
              rcases hcomp with h | h
              · exact Finset.eq_of_subset_of_card_le h (by rw [(f' u).2.2, hcvcard])
              · exact (Finset.eq_of_subset_of_card_le h (by rw [hcvcard, (f' u).2.2])).symm
            have huv : u.1 = v := hf_eq heq
            have huv' : u.1 ≠ v := by
              simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using u.2
            exact (huv' huv).elim
          · let r := (f' a).1 ∩ (f' b).1
            have hrK : r ∈ K.faces := embeddedDualEdgeFace_mem K hmap' hab
            have hrcard : r.card = 2 := embeddedDualEdgeFace_card K hmap' hab
            have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
              hrK hcvK ⟨x, hxab, hxcv⟩
            have hrcv : r ⊆ cv := by
              rcases hcomp with h | h
              · exact h
              · have hc := Finset.card_le_card h
                rw [hcvcard, hrcard] at hc
                omega
            have hvco : cv ∈ faceCofaces K r 3 :=
              (mem_faceCofaces K).mpr ⟨hcvK, hcvcard, hrcv⟩
            have hcofacesr : faceCofaces K r 3 = {(f' a).1, (f' b).1} := by
              simpa only [r] using faceCofaces_sharedFace_eq_pair K hK (hmap' hab)
            rw [hcofacesr] at hvco
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvco
            have hva : v = a.1 ∨ v = b.1 := hvco.imp
              (fun h => hf_eq (by simpa only [cv, f'] using h))
              (fun h => hf_eq (by simpa only [cv, f'] using h))
            have hav : a.1 ≠ v := by
              simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using a.2
            have hbv : b.1 ≠ v := by
              simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using b.2
            exact (hva.elim (fun h => hav h.symm) (fun h => hbv h.symm)).elim
      · rintro x ⟨hxcw, hxq⟩
        have hwW : w ∈ W := by
          simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff] using hwv
        refine ⟨mem_embeddedDualTreeDerivedNeighborhood_iff K G' f' |>.mpr
          (Or.inl ⟨⟨w, hwW⟩, ?_⟩), Or.inl hxq⟩
        simpa only [cw, f'] using hxcw
    have hcwq : q ⊆ cw := Finset.inter_subset_right
    have hcwqne : cw ≠ q := by
      intro h
      have hc := congrArg Finset.card h
      rw [hcwcard, hqcard] at hc
      omega
    have hattach : IsPLBall 1 (embeddedDualTreeDerivedNeighborhood K G' f' ∩ A) := by
      rw [hinter]
      exact hKB.isPLBall_derivedNeighborhoodCell_inter hcwK hqK hcwqne (Or.inr hcwq)
    have hunion : embeddedDualTreeDerivedNeighborhood K G' f' ∪ A =
        embeddedDualTreeDerivedNeighborhood K G f := by
      ext x
      constructor
      · rintro (hxold | hxq | hxcv)
        · rcases mem_embeddedDualTreeDerivedNeighborhood_iff K G' f' |>.mp hxold with
              ⟨u, hxu⟩ | ⟨a, b, hab, hxab⟩
          · exact mem_embeddedDualTreeDerivedNeighborhood_iff K G f |>.mpr
              (Or.inl ⟨u.1, by simpa only [f'] using hxu⟩)
          · exact mem_embeddedDualTreeDerivedNeighborhood_iff K G f |>.mpr
              (Or.inr ⟨a.1, b.1, (SimpleGraph.induce_adj).mp hab,
                by simpa only [f'] using hxab⟩)
        · exact mem_embeddedDualTreeDerivedNeighborhood_iff K G f |>.mpr
            (Or.inr ⟨v, w, hvw, by simpa only [q] using hxq⟩)
        · exact mem_embeddedDualTreeDerivedNeighborhood_iff K G f |>.mpr
            (Or.inl ⟨v, by simpa only [cv] using hxcv⟩)
      · intro hx
        rcases mem_embeddedDualTreeDerivedNeighborhood_iff K G f |>.mp hx with
            ⟨u, hxu⟩ | ⟨a, b, hab, hxab⟩
        · by_cases huv : u = v
          · subst u
            exact Or.inr (Or.inr (by simpa only [cv] using hxu))
          · have huW : u ∈ W := by
              simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff]
            exact Or.inl (mem_embeddedDualTreeDerivedNeighborhood_iff K G' f' |>.mpr
              (Or.inl ⟨⟨u, huW⟩, by simpa only [f'] using hxu⟩))
        · by_cases hav : a = v
          · subst a
            have hbw : b = w := hadj_eq hab
            subst b
            exact Or.inr (Or.inl (by simpa only [q] using hxab))
          · by_cases hbv : b = v
            · subst b
              have haw : a = w := hadj_eq hab.symm
              subst a
              exact Or.inr (Or.inl (by simpa only [q, Finset.inter_comm] using hxab))
            · have haW : a ∈ W := by
                simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff]
              have hbW : b ∈ W := by
                simpa only [W, Set.mem_compl_iff, Set.mem_singleton_iff]
              have hab' : G'.Adj ⟨a, haW⟩ ⟨b, hbW⟩ := (SimpleGraph.induce_adj).mpr hab
              exact Or.inl (mem_embeddedDualTreeDerivedNeighborhood_iff K G' f' |>.mpr
                (Or.inr ⟨⟨a, haW⟩, ⟨b, hbW⟩, hab', by simpa only [f'] using hxab⟩))
    have hU := hKB.isPLBall_union_of_inter_isPLBall_one hprev hA
      (embeddedDualTreeDerivedNeighborhood_subset K G' f')
      (union_subset (derivedNeighborhoodCell_space_subset K q)
        (derivedNeighborhoodCell_space_subset K cv)) hattach
    rwa [hunion] at hU
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
    let _ : Subsingleton V := hsub
    let v : V := Classical.choice (inferInstance : Nonempty V)
    have heq : embeddedDualTreeDerivedNeighborhood K G f =
        (derivedNeighborhoodCell K (f v).1).space := by
      ext x
      constructor
      · intro hx
        rcases mem_embeddedDualTreeDerivedNeighborhood_iff K G f |>.mp hx with
            ⟨u, hxu⟩ | ⟨u, w, huw, -⟩
        · simpa only [Subsingleton.elim u v] using hxu
        · have huv : u = v := Subsingleton.elim _ _
          have hwv' : w = v := Subsingleton.elim _ _
          have hvv : G.Adj v v := by simpa only [huv, hwv'] using huw
          exact (G.loopless.irrefl v hvv).elim
      · intro hx
        exact mem_embeddedDualTreeDerivedNeighborhood_iff K G f |>.mpr (Or.inl ⟨v, hx⟩)
    rw [heq]
    exact hKB.isPLBall_derivedNeighborhoodCell (f v).2.1
termination_by Nat.card V
decreasing_by exact hcardlt

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceTreeNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSphereRecognition.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
noncomputable def derivedNeighborhoodCellsComplex
    (K : Geometry.SimplicialComplex ℝ E) (S : Set (Finset E)) :
    Geometry.SimplicialComplex ℝ E where
  faces := {u | ∃ s ∈ S, u ∈ (derivedNeighborhoodCell K s).faces}
  isRelLowerSet_faces := by
    rintro u ⟨s, hsS, hu⟩
    exact ⟨(derivedNeighborhoodCell K s).nonempty_of_mem_faces hu,
      fun t htu ht => ⟨s, hsS, (derivedNeighborhoodCell K s).down_closed hu htu ht⟩⟩
  indep := by
    rintro u ⟨s, -, hu⟩
    exact (secondDerived K).indep (derivedNeighborhoodCell_faces_subset K s hu)
  inter_subset_convexHull := by
    rintro u v ⟨s, -, hu⟩ ⟨t, -, hv⟩
    exact (secondDerived K).inter_subset_convexHull
      (derivedNeighborhoodCell_faces_subset K s hu)
      (derivedNeighborhoodCell_faces_subset K t hv)

theorem mem_derivedNeighborhoodCellsComplex_faces_iff
    (K : Geometry.SimplicialComplex ℝ E) (S : Set (Finset E)) {u : Finset E} :
    u ∈ (derivedNeighborhoodCellsComplex K S).faces ↔
      ∃ s ∈ S, u ∈ (derivedNeighborhoodCell K s).faces :=
  Iff.rfl

open Classical in
theorem derivedNeighborhoodCellsComplex_faces_subset
    (K : Geometry.SimplicialComplex ℝ E) (S : Set (Finset E)) :
    (derivedNeighborhoodCellsComplex K S).faces ⊆ (secondDerived K).faces := by
  rintro u ⟨s, -, hu⟩
  exact derivedNeighborhoodCell_faces_subset K s hu

open Classical in
theorem derivedNeighborhoodCellsComplex_faces_finite
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (S : Set (Finset E)) :
    (derivedNeighborhoodCellsComplex K S).faces.Finite :=
  (Set.toFinite (secondDerived K).faces).subset
    (derivedNeighborhoodCellsComplex_faces_subset K S)

open Classical in
theorem derivedNeighborhoodCellsComplex_space
    (K : Geometry.SimplicialComplex ℝ E) (S : Set (Finset E)) :
    (derivedNeighborhoodCellsComplex K S).space =
      ⋃ s ∈ S, (derivedNeighborhoodCell K s).space := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨u, ⟨s, hsS, hu⟩, hxu⟩ := (derivedNeighborhoodCellsComplex K S).mem_space_iff.mp hx
    exact mem_iUnion₂.mpr ⟨s, hsS,
      (derivedNeighborhoodCell K s).convexHull_subset_space hu hxu⟩
  · intro x hx
    obtain ⟨s, hsS, hxs⟩ := mem_iUnion₂.mp hx
    obtain ⟨u, hu, hxu⟩ := (derivedNeighborhoodCell K s).mem_space_iff.mp hxs
    exact (derivedNeighborhoodCellsComplex K S).convexHull_subset_space ⟨s, hsS, hu⟩ hxu

open Classical in
theorem exists_mem_derivedNeighborhoodCell_of_mem_secondDerived
    (K : Geometry.SimplicialComplex ℝ E) {u : Finset E}
    (hu : u ∈ (secondDerived K).faces) :
    ∃ s ∈ K.faces, u ∈ (derivedNeighborhoodCell K s).faces := by
  obtain ⟨d, hd, hdne, rfl⟩ := hu
  obtain ⟨e, he, hbot⟩ := hd.exists_bot hdne
  obtain ⟨s, hs, hse⟩ :=
    exists_mem_image_centroid_of_mem_barycentricSubdivision (hd.mem_faces he)
  refine ⟨s, hs, (mem_derivedNeighborhoodCell_faces_iff_of_flag hs hd hdne).mpr ?_⟩
  intro q hq
  exact hbot q hq hse

def commonFacesComplex (A B : Geometry.SimplicialComplex ℝ E) :
    Geometry.SimplicialComplex ℝ E where
  faces := A.faces ∩ B.faces
  isRelLowerSet_faces := by
    rintro s ⟨hsA, hsB⟩
    exact ⟨A.nonempty_of_mem_faces hsA, fun t hts ht =>
      ⟨A.down_closed hsA hts ht, B.down_closed hsB hts ht⟩⟩
  indep hs := A.indep hs.1
  inter_subset_convexHull hs ht := A.inter_subset_convexHull hs.1 ht.1

theorem commonFacesComplex_faces_finite
    (A B : Geometry.SimplicialComplex ℝ E) (hA : A.faces.Finite) :
    (commonFacesComplex A B).faces.Finite :=
  hA.subset fun _ hs => hs.1

instance finite_commonFacesComplex_faces
    (A B : Geometry.SimplicialComplex ℝ E) [Finite A.faces] :
    Finite (commonFacesComplex A B).faces :=
  (commonFacesComplex_faces_finite A B (Set.toFinite A.faces)).to_subtype

open Classical in
theorem commonFacesComplex_space_eq_inter_of_faces_subset
    (R A B : Geometry.SimplicialComplex ℝ E)
    (hAR : A.faces ⊆ R.faces) (hBR : B.faces ⊆ R.faces) :
    (commonFacesComplex A B).space = A.space ∩ B.space := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := (commonFacesComplex A B).mem_space_iff.mp hx
    exact ⟨A.convexHull_subset_space hs.1 hxs, B.convexHull_subset_space hs.2 hxs⟩
  · rintro x ⟨hxA, hxB⟩
    obtain ⟨s, hsA, hxs⟩ := exists_face_mem_openSimplex A hxA
    have hsB := mem_faces_of_mem_openSimplex_of_mem_space hBR (hAR hsA) hxs hxB
    exact (commonFacesComplex A B).convexHull_subset_space ⟨hsA, hsB⟩
      (openSimplex_subset_convexHull s hxs)

open Classical in
theorem union_space_eq_of_faces_cover
    (R A B : Geometry.SimplicialComplex ℝ E)
    (hAR : A.faces ⊆ R.faces) (hBR : B.faces ⊆ R.faces)
    (hcover : ∀ s ∈ R.faces, s ∈ A.faces ∨ s ∈ B.faces) :
    A.space ∪ B.space = R.space := by
  apply Subset.antisymm
  · exact union_subset (space_mono_of_faces_subset hAR) (space_mono_of_faces_subset hBR)
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp hx
    rcases hcover s hs with hsA | hsB
    · exact Or.inl (A.convexHull_subset_space hsA hxs)
    · exact Or.inr (B.convexHull_subset_space hsB hxs)

open Classical in
theorem subcomplexGeneratedBy_compl_eq_of_faces_cover_of_pure_inter
    [FiniteDimensional ℝ E] (R A B : Geometry.SimplicialComplex ℝ E)
    [Finite B.faces] (hB : IsPLBall 2 B.space)
    (hBR : B.faces ⊆ R.faces)
    (hcover : ∀ s ∈ R.faces, s ∈ A.faces ∨ s ∈ B.faces)
    (hpure : ∀ s, s ∈ A.faces → s ∈ B.faces →
      ∃ t ∈ A.faces ∩ B.faces, s ⊆ t ∧ t.card = 2) :
    subcomplexGeneratedBy R A.facesᶜ = B := by
  ext s
  constructor
  · rintro ⟨t, ⟨htR, htA⟩, hst, hs⟩
    rcases hcover t htR with htA' | htB
    · exact (htA htA').elim
    · exact B.down_closed htB hst hs
  · intro hsB
    obtain ⟨t, htB, hst, htcard⟩ := exists_face_superset_card_eq_of_isPLBall B hB hsB
    refine ⟨t, ⟨hBR htB, ?_⟩, hst, B.nonempty_of_mem_faces hsB⟩
    intro htA
    obtain ⟨u, -, htu, hucard⟩ := hpure t htA htB
    have hcard := Finset.card_le_card htu
    omega

open Classical in
theorem isPLSphere_two_of_isPLBall_faces_cover
    [FiniteDimensional ℝ E] (R A B : Geometry.SimplicialComplex ℝ E)
    [Finite R.faces] [Finite A.faces] [Finite B.faces]
    (hR : IsCombinatorialManifold 2 R)
    (hA : IsPLBall 2 A.space) (hB : IsPLBall 2 B.space)
    (hAR : A.faces ⊆ R.faces) (hBR : B.faces ⊆ R.faces)
    (hcover : ∀ s ∈ R.faces, s ∈ A.faces ∨ s ∈ B.faces)
    (hpure : ∀ s, s ∈ A.faces → s ∈ B.faces →
      ∃ t ∈ A.faces ∩ B.faces, s ⊆ t ∧ t.card = 2) :
    IsPLSphere 2 R.space := by
  let A' := boundaryRelSubdivision 2 A
  let I := boundaryComplex 2 A
  let _ : Finite A'.faces := (boundaryRelSubdivision_faces_finite 2 A).to_subtype
  let _ : Finite I.faces := (boundaryComplex_faces_finite 2 A).to_subtype
  have hcompA : subcomplexGeneratedBy R A.facesᶜ = B :=
    subcomplexGeneratedBy_compl_eq_of_faces_cover_of_pure_inter R A B hB hBR hcover hpure
  have hcompB : subcomplexGeneratedBy R B.facesᶜ = A :=
    subcomplexGeneratedBy_compl_eq_of_faces_cover_of_pure_inter R B A hA hAR
      (fun s hs => (hcover s hs).symm) fun s hsB hsA => by
        obtain ⟨t, ht, hst, htcard⟩ := hpure s hsA hsB
        exact ⟨t, ⟨ht.2, ht.1⟩, hst, htcard⟩
  have hBA : closure (R.space \ A.space) = B.space := by
    rw [closure_space_sdiff_space_eq_subcomplexGeneratedBy R R A Subset.rfl hAR, hcompA]
  have hAB : closure (R.space \ B.space) = A.space := by
    rw [closure_space_sdiff_space_eq_subcomplexGeneratedBy R R B Subset.rfl hBR, hcompB]
  have hinterA := inter_closure_sdiff_space_eq_boundaryComplex_of_isCombinatorialManifold
    R A hR hA.isCombinatorialManifoldWithBoundary hAR
  have hinterB := inter_closure_sdiff_space_eq_boundaryComplex_of_isCombinatorialManifold
    R B hR hB.isCombinatorialManifoldWithBoundary hBR
  rw [hBA] at hinterA
  rw [hAB] at hinterB
  have hboundary : boundaryComplex 2 A = boundaryComplex 2 B := by
    apply eq_of_faces_subset_of_space_eq (boundaryComplex 2 A) (boundaryComplex 2 B) R
    · exact (boundaryComplex_faces_subset 2 A).trans hAR
    · exact (boundaryComplex_faces_subset 2 B).trans hBR
    · calc
        (boundaryComplex 2 A).space = A.space ∩ B.space := hinterA.symm
        _ = B.space ∩ A.space := inter_comm _ _
        _ = (boundaryComplex 2 B).space := hinterB
  have hAsub : IsSubdivision A' A := boundaryRelSubdivision_isSubdivision 2 A
  have hA' : IsPLBall 2 A'.space := by
    rw [hAsub.space_eq]
    exact hA
  have hI1 : I = boundaryComplex 2 A' := by
    dsimp only [I, A']
    exact (boundaryComplex_boundaryRelSubdivision A
      hA.isCombinatorialManifoldWithBoundary).symm
  have hI2 : I = boundaryComplex 2 B := by
    simpa only [I] using hboundary
  have hIA' : I.faces ⊆ A'.faces := by
    rw [hI1]
    exact boundaryComplex_faces_subset 2 A'
  have hIB : I.faces ⊆ B.faces := by
    rw [hI2]
    exact boundaryComplex_faces_subset 2 B
  have hfull : ∀ s ∈ A'.faces, (∀ v ∈ s, {v} ∈ I.faces) → s ∈ I.faces := by
    intro s hs hv
    exact boundaryComplex_full_boundaryRelSubdivision 2 A s hs hv
  have hsphere := isPLSphere_gluedComplex_of_isPLBall A' B I hA' hB hI1 hI2 hfull
  have hgA : IsPLHomeomorphOn id A'.space A.space := by
    rw [hAsub.space_eq]
    exact (isPolyhedron_space A).isPLHomeomorphOn_id
  have hgB : IsPLHomeomorphOn id B.space B.space :=
    (isPolyhedron_space B).isPLHomeomorphOn_id
  have hcompat : ∀ x ∈ I.space, id (simplicialMap I id x) = id x := by
    intro x hx
    simpa only [id_eq] using simplicialMap_id_eq_of_mem I hx
  have hoverlap : A.space ∩ B.space = id '' I.space := by
    rw [hinterA]
    simp only [I, image_id]
  have hmap := isPLHomeomorphOn_gluedMap_of_full A' B I I id id
    (isGlueIso_id I) hIA' hIB hfull id id A.space B.space hgA hgB hcompat hoverlap
  have hunion : IsPLSphere 2 (A.space ∪ B.space) := hsphere.of_isPLHomeomorphOn hmap
  rwa [union_space_eq_of_faces_cover R A B hAR hBR hcover] at hunion

open Classical in
noncomputable def primalTreeCellFaces (K : Geometry.SimplicialComplex ℝ E)
    (T : SimpleGraph K.vertices) : Set (Finset E) :=
  {s | s ∈ K.faces ∧ (s.card = 1 ∨ s ∈ spanningTreeFaces K T)}

open Classical in
noncomputable def dualCotreeCellFaces (K : Geometry.SimplicialComplex ℝ E)
    (T : SimpleGraph K.vertices) : Set (Finset E) :=
  {s | s ∈ K.faces ∧
    (s.card = 3 ∨ s.card = 2 ∧ s ∉ spanningTreeFaces K T)}

open Classical in
noncomputable def primalTreeCellComplex (K : Geometry.SimplicialComplex ℝ E)
    (T : SimpleGraph K.vertices) : Geometry.SimplicialComplex ℝ E :=
  derivedNeighborhoodCellsComplex K (primalTreeCellFaces K T)

open Classical in
noncomputable def dualCotreeCellComplex (K : Geometry.SimplicialComplex ℝ E)
    (T : SimpleGraph K.vertices) : Geometry.SimplicialComplex ℝ E :=
  derivedNeighborhoodCellsComplex K (dualCotreeCellFaces K T)

open Classical in
theorem primalTreeCellFaces_subset_faces
    (K : Geometry.SimplicialComplex ℝ E) (T : SimpleGraph K.vertices) :
    primalTreeCellFaces K T ⊆ K.faces :=
  fun _ hs => hs.1

open Classical in
theorem dualCotreeCellFaces_subset_faces
    (K : Geometry.SimplicialComplex ℝ E) (T : SimpleGraph K.vertices) :
    dualCotreeCellFaces K T ⊆ K.faces :=
  fun _ hs => hs.1

open Classical in
theorem primalTreeCellFaces_disjoint_dualCotreeCellFaces
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {T : SimpleGraph K.vertices} (hT : T ≤ SimplicialComplex.edgeGraph K) :
    Disjoint (primalTreeCellFaces K T) (dualCotreeCellFaces K T) := by
  rw [Set.disjoint_left]
  intro s hsP hsD
  rcases hsP.2 with hcard | hsT
  · rcases hsD.2 with hcard' | hcard'
    · omega
    · omega
  · have hcard := (SimplicialComplex.mem_facesOfCard
      K.toPreAbstractSimplicialComplex).mp
        (spanningTreeFaces_subset_facesOfCard_two K hT hsT) |>.2
    rcases hsD.2 with hcard' | hcard'
    · omega
    · exact hcard'.2 hsT

open Classical in
theorem mem_primalTreeCellFaces_or_mem_dualCotreeCellFaces
    [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {T : SimpleGraph K.vertices}
    {s : Finset E} (hs : s ∈ K.faces) :
    s ∈ primalTreeCellFaces K T ∨ s ∈ dualCotreeCellFaces K T := by
  have hpos : 0 < s.card := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
  have hle : s.card ≤ 3 := by simpa using hK.card_le K hs
  rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with hcard | hcard | hcard
  · exact Or.inl ⟨hs, Or.inl hcard⟩
  · by_cases hst : s ∈ spanningTreeFaces K T
    · exact Or.inl ⟨hs, Or.inr hst⟩
    · exact Or.inr ⟨hs, Or.inr ⟨hcard, hst⟩⟩
  · exact Or.inr ⟨hs, Or.inl hcard⟩

open Classical in
theorem primalTreeCellComplex_space
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {T : SimpleGraph K.vertices} (hT : T ≤ SimplicialComplex.edgeGraph K) :
    (primalTreeCellComplex K T).space =
      embeddedGraphDerivedNeighborhood K T (fun v => v) := by
  rw [primalTreeCellComplex, derivedNeighborhoodCellsComplex_space]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, ⟨hsK, hs⟩, hxs⟩ := mem_iUnion₂.mp hx
    rcases hs with hscard | hsT
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hscard
      have hv : {v} ∈ K.faces := hsK
      exact mem_embeddedGraphDerivedNeighborhood_iff.mpr
        (Or.inl ⟨⟨v, hv⟩, by simpa only [embeddedVertexFace] using hxs⟩)
    · obtain ⟨e, heT, heq⟩ := hsT
      induction e using Sym2.inductionOn with
      | _ u v =>
          have huv : T.Adj u v := T.mem_edgeSet.mp heT
          apply mem_embeddedGraphDerivedNeighborhood_iff.mpr
          refine Or.inr ⟨u, v, huv, ?_⟩
          have hface : embeddedEdgeFace (fun z : K.vertices => z) u v = s := by
            simpa only [embeddedEdgeFace, edgeGraphFace, Sym2.map_mk,
              Sym2.toFinset_mk_eq] using heq
          simpa only [hface] using hxs
  · intro x hx
    rcases mem_embeddedGraphDerivedNeighborhood_iff.mp hx with
        ⟨u, hxu⟩ | ⟨u, v, huv, hxuv⟩
    · refine mem_iUnion₂.mpr ⟨{(u : E)}, ?_, by simpa only [embeddedVertexFace] using hxu⟩
      exact ⟨u.2, Or.inl (Finset.card_singleton _)⟩
    · let e : Sym2 K.vertices := s(u, v)
      have heT : e ∈ T.edgeSet := T.mem_edgeSet.mpr huv
      have heK : e ∈ (SimplicialComplex.edgeGraph K).edgeSet :=
        SimpleGraph.edgeSet_mono hT heT
      let q := edgeGraphFace K e
      refine mem_iUnion₂.mpr ⟨q, ?_, ?_⟩
      · exact ⟨(SimplicialComplex.mem_facesOfCard K.toPreAbstractSimplicialComplex).mp
          (edgeGraphFace_mem_facesOfCard_two K heK) |>.1,
          Or.inr ⟨e, heT, rfl⟩⟩
      · simpa only [q, e, embeddedEdgeFace, edgeGraphFace, Sym2.map_mk,
          Sym2.toFinset_mk_eq] using hxuv

open Classical in
theorem dualCotreeCellComplex_space
    [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (T : SimpleGraph K.vertices) :
    (dualCotreeCellComplex K T).space =
      embeddedDualTreeDerivedNeighborhood K (dualCotreeGraph K T) (fun s => s) := by
  rw [dualCotreeCellComplex, derivedNeighborhoodCellsComplex_space]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, ⟨hsK, hs⟩, hxs⟩ := mem_iUnion₂.mp hx
    rcases hs with hscard | hs
    · let t : {s : Finset E // s ∈ K.faces ∧ s.card = 3} := ⟨s, hsK, hscard⟩
      exact mem_embeddedDualTreeDerivedNeighborhood_iff K (dualCotreeGraph K T) (fun q => q) |>.mpr
        (Or.inl ⟨t, by simpa only [t] using hxs⟩)
    · have hsF : s ∈ SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex 2 :=
        (SimplicialComplex.mem_facesOfCard K.toPreAbstractSimplicialComplex).mpr ⟨hsK, hs.1⟩
      obtain ⟨e, he, heq⟩ :=
        (dualGraphSharedFace_bijOn_dualCotreeGraph K hK T).2.2 ⟨hsF, hs.2⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
          have huv : (dualCotreeGraph K T).Adj u v :=
            (dualCotreeGraph K T).mem_edgeSet.mp he
          apply mem_embeddedDualTreeDerivedNeighborhood_iff K (dualCotreeGraph K T) (fun q => q)
              |>.mpr
          refine Or.inr ⟨u, v, huv, ?_⟩
          have hface : u.1 ∩ v.1 = s := by
            simpa only [dualGraphSharedFace, Sym2.lift_mk] using heq
          simpa only [hface] using hxs
  · intro x hx
    rcases mem_embeddedDualTreeDerivedNeighborhood_iff K (dualCotreeGraph K T) (fun q => q) |>.mp hx
        with
        ⟨s, hxs⟩ | ⟨s, t, hst, hxst⟩
    · exact mem_iUnion₂.mpr ⟨s.1, ⟨s.2.1, Or.inl s.2.2⟩, hxs⟩
    · let q := s.1 ∩ t.1
      have hqF := dualGraph_sharedFace_mem_facesOfCard_two K hst.1
      obtain ⟨hqK, hqcard⟩ :=
        (SimplicialComplex.mem_facesOfCard K.toPreAbstractSimplicialComplex).mp hqF
      exact mem_iUnion₂.mpr ⟨q, ⟨hqK, Or.inr ⟨hqcard, hst.2⟩⟩,
        by simpa only [q] using hxst⟩

open Classical in
theorem isPLBall_primalTreeCellComplex
    [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {T : SimpleGraph K.vertices}
    (hT : T ≤ SimplicialComplex.edgeGraph K) (hTree : T.IsTree) :
    IsPLBall 2 (primalTreeCellComplex K T).space := by
  let _ : Finite K.vertices := (SimplicialComplex.finite_vertices K).to_subtype
  rw [primalTreeCellComplex_space K hT]
  exact isPLBall_embeddedGraphDerivedNeighborhood_of_isTree K hK T (fun v => v)
    Function.injective_id hT hTree

open Classical in
theorem isPLBall_dualCotreeCellComplex
    [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (T : SimpleGraph K.vertices)
    (hTree : (dualCotreeGraph K T).IsTree) :
    IsPLBall 2 (dualCotreeCellComplex K T).space := by
  have hfinite : Set.Finite {s : Finset E | s ∈ K.faces ∧ s.card = 3} :=
    (Set.toFinite K.faces).subset fun _ hs => hs.1
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = 3} := hfinite.to_subtype
  rw [dualCotreeCellComplex_space K hK T]
  exact isPLBall_embeddedDualTreeDerivedNeighborhood_of_isTree K hK
    (dualCotreeGraph K T) (fun s => s) Function.injective_id
    (dualCotreeGraph_le_dualGraph K T) hTree

open Classical in
theorem primalTreeCellComplex_faces_subset_secondDerived
    (K : Geometry.SimplicialComplex ℝ E) (T : SimpleGraph K.vertices) :
    (primalTreeCellComplex K T).faces ⊆ (secondDerived K).faces :=
  derivedNeighborhoodCellsComplex_faces_subset K (primalTreeCellFaces K T)

open Classical in
theorem dualCotreeCellComplex_faces_subset_secondDerived
    (K : Geometry.SimplicialComplex ℝ E) (T : SimpleGraph K.vertices) :
    (dualCotreeCellComplex K T).faces ⊆ (secondDerived K).faces :=
  derivedNeighborhoodCellsComplex_faces_subset K (dualCotreeCellFaces K T)

open Classical in
theorem mem_primalTreeCellComplex_or_mem_dualCotreeCellComplex
    [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (T : SimpleGraph K.vertices)
    {u : Finset E} (hu : u ∈ (secondDerived K).faces) :
    u ∈ (primalTreeCellComplex K T).faces ∨
      u ∈ (dualCotreeCellComplex K T).faces := by
  obtain ⟨s, hsK, hus⟩ := exists_mem_derivedNeighborhoodCell_of_mem_secondDerived K hu
  rcases mem_primalTreeCellFaces_or_mem_dualCotreeCellFaces K hK hsK with hs | hs
  · exact Or.inl ⟨s, hs, hus⟩
  · exact Or.inr ⟨s, hs, hus⟩

open Classical in
theorem primalTreeCellComplex_dualCotreeCellComplex_pure_inter
    [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {T : SimpleGraph K.vertices}
    (hT : T ≤ SimplicialComplex.edgeGraph K) {u : Finset E}
    (huP : u ∈ (primalTreeCellComplex K T).faces)
    (huD : u ∈ (dualCotreeCellComplex K T).faces) :
    ∃ v ∈ (primalTreeCellComplex K T).faces ∩ (dualCotreeCellComplex K T).faces,
      u ⊆ v ∧ v.card = 2 := by
  obtain ⟨s, hsP, hus⟩ := huP
  obtain ⟨t, htD, hut⟩ := huD
  have hst : s ≠ t := by
    intro heq
    subst t
    exact Set.disjoint_left.mp
      (primalTreeCellFaces_disjoint_dualCotreeCellFaces K hT) hsP htD
  have huNonempty := (derivedNeighborhoodCell K s).nonempty_of_mem_faces hus
  have hxu := centroid_mem_openSimplex huNonempty
  have hxuConvex := openSimplex_subset_convexHull u hxu
  have hnonempty :
      ((derivedNeighborhoodCell K s).space ∩
        (derivedNeighborhoodCell K t).space).Nonempty :=
    ⟨u.centroid ℝ id,
      (derivedNeighborhoodCell K s).convexHull_subset_space hus hxuConvex,
      (derivedNeighborhoodCell K t).convexHull_subset_space hut hxuConvex⟩
  have hball := hK.isCombinatorialManifoldWithBoundary
    |>.isPLBall_derivedNeighborhoodCell_inter_of_nonempty hsP.1 htD.1 hst hnonempty
  let C := commonFacesComplex (derivedNeighborhoodCell K s) (derivedNeighborhoodCell K t)
  let _ : Finite (derivedNeighborhoodCell K s).faces :=
    (derivedNeighborhoodCell_faces_finite K s).to_subtype
  let _ : Finite C.faces :=
    (commonFacesComplex_faces_finite (derivedNeighborhoodCell K s)
      (derivedNeighborhoodCell K t) (Set.toFinite (derivedNeighborhoodCell K s).faces)).to_subtype
  have hCspace : C.space =
      (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space :=
    commonFacesComplex_space_eq_inter_of_faces_subset (secondDerived K)
      (derivedNeighborhoodCell K s) (derivedNeighborhoodCell K t)
      (derivedNeighborhoodCell_faces_subset K s) (derivedNeighborhoodCell_faces_subset K t)
  have hCball : IsPLBall 1 C.space := by
    rw [hCspace]
    exact hball
  have huC : u ∈ C.faces := ⟨hus, hut⟩
  obtain ⟨v, hvC, huv, hvcard⟩ := exists_face_superset_card_eq_of_isPLBall C hCball huC
  exact ⟨v, ⟨⟨s, hsP, hvC.1⟩, ⟨t, htD, hvC.2⟩⟩, huv, hvcard⟩

open Classical in
theorem IsCombinatorialManifold.isPLSphere_two_of_faceEulerChar_eq_two
    [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    (hEuler : SimplicialComplex.faceEulerChar K.toPreAbstractSimplicialComplex = 2) :
    IsPLSphere 2 K.space := by
  obtain ⟨T, hT, hTree, hDualTree⟩ := exists_primalTree_dualCotree K hK hconn hEuler
  let R := _root_.DifferentialGeometry.Topology.PiecewiseLinear.secondDerived K
  let A := primalTreeCellComplex K T
  let B := dualCotreeCellComplex K T
  let _ : Finite R.faces := by
    dsimp only [R]
    infer_instance
  let _ : Finite A.faces := (derivedNeighborhoodCellsComplex_faces_finite K
    (primalTreeCellFaces K T)).to_subtype
  let _ : Finite B.faces := (derivedNeighborhoodCellsComplex_faces_finite K
    (dualCotreeCellFaces K T)).to_subtype
  have hR : IsCombinatorialManifold 2 R := hK.secondDerived
  have hA : IsPLBall 2 A.space := isPLBall_primalTreeCellComplex K hK hT hTree
  have hB : IsPLBall 2 B.space := isPLBall_dualCotreeCellComplex K hK T hDualTree
  have hAR : A.faces ⊆ R.faces := primalTreeCellComplex_faces_subset_secondDerived K T
  have hBR : B.faces ⊆ R.faces := dualCotreeCellComplex_faces_subset_secondDerived K T
  have hcover : ∀ s ∈ R.faces, s ∈ A.faces ∨ s ∈ B.faces :=
    fun _ hs => mem_primalTreeCellComplex_or_mem_dualCotreeCellComplex K hK T hs
  have hpure : ∀ s, s ∈ A.faces → s ∈ B.faces →
      ∃ t ∈ A.faces ∩ B.faces, s ⊆ t ∧ t.card = 2 :=
    fun _ hsA hsB => primalTreeCellComplex_dualCotreeCellComplex_pure_inter K hK hT hsA hsB
  have hsphere : IsPLSphere 2 R.space :=
    isPLSphere_two_of_isPLBall_faces_cover R A B hR hA hB hAR hBR hcover hpure
  rwa [(secondDerived_isSubdivision K).space_eq] at hsphere

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSphereRecognition.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/GeometricHomology.lean ======
section


open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology.SimplicialComplex

universe u

theorem isZero_singularHomology_geometricSpace_of_card_le
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {k : Type u} [Ring k] (R : ModuleCat.{u} k) (d : ℕ)
    (hd : ∀ s ∈ K.faces, s.card ≤ d) (q : ℕ) (hq : d ≤ q) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) q).obj R).obj (TopCat.of K.space)) := by
  classical
  let _ := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  let X := orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let _ : X.HasDimensionLT d := orderedSimplicialSet_hasDimensionLT K.toPreAbstractSimplicialComplex
      d hd
  have hX := X.isZero_homology_of_hasDimensionLT R q d hq
  have hT := hX.of_iso (DifferentialGeometry.SSet.realizationHomologyIso R X q).symm
  exact hT.of_iso (((singularHomologyFunctor (ModuleCat.{u} k) q).obj R).mapIso
    (TopCat.isoOfHomeo (geometricRealizationHomeomorphism K))).symm

end DifferentialGeometry.Topology.SimplicialComplex
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/GeometricHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BettiPolyhedra.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]

theorem bettiNumber_zero_of_isConnected (k : Type) [Field k] (hconn : IsConnected K.space) :
    Homology.bettiNumber k (TopCat.of K.space) 0 = 1 := by
  let _ : PathConnectedSpace K.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace K hconn)
  exact Homology.bettiNumber_zero_of_pathConnectedSpace k (TopCat.of K.space)

theorem bettiNumber_eq_zero_of_card_le (k : Type) [Field k] (d : ℕ)
    (hd : ∀ s ∈ K.faces, s.card ≤ d) (q : ℕ) (hq : d ≤ q) :
    Homology.bettiNumber k (TopCat.of K.space) q = 0 := by
  let _ := ModuleCat.subsingleton_of_isZero
    (SimplicialComplex.isZero_singularHomology_geometricSpace_of_card_le
      K (ModuleCat.of k k) d hd q hq)
  exact Module.finrank_zero_of_subsingleton

theorem eulerChar_eq_sum_bettiNumber (k : Type) [Field k] (n : ℕ)
    (hd : ∀ s ∈ K.faces, s.card ≤ n + 1) :
    eulerChar K = ∑ q ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ q * (Homology.bettiNumber k (TopCat.of K.space) q : ℤ) := by
  rw [eulerChar_eq_singular K k]
  exact Homology.eulerChar_eq_sum k n fun q hq =>
    SimplicialComplex.isZero_singularHomology_geometricSpace_of_card_le
      K (ModuleCat.of k k) (n + 1) hd q hq

theorem eulerChar_eq_bettiZero_sub_bettiOne_add_bettiTwo
    (hd : ∀ s ∈ K.faces, s.card ≤ 3) :
    eulerChar K = (Homology.bettiNumber ℚ (TopCat.of K.space) 0 : ℤ) -
      (Homology.bettiOne K.space : ℤ) + (Homology.bettiNumber ℚ (TopCat.of K.space) 2 : ℤ) := by
  rw [eulerChar_eq_sum_bettiNumber K ℚ 2 hd]
  norm_num [Finset.sum_range_succ, Homology.bettiOne]
  ring

theorem eulerChar_eq_one_sub_bettiOne_add_bettiTwo
    (hd : ∀ s ∈ K.faces, s.card ≤ 3) (hconn : IsConnected K.space) :
    eulerChar K = 1 - (Homology.bettiOne K.space : ℤ) +
      (Homology.bettiNumber ℚ (TopCat.of K.space) 2 : ℤ) := by
  rw [eulerChar_eq_bettiZero_sub_bettiOne_add_bettiTwo K hd,
    bettiNumber_zero_of_isConnected K ℚ hconn, Nat.cast_one]

theorem bettiOne_graph (hd : ∀ s ∈ K.faces, s.card ≤ 2) (hconn : IsConnected K.space) :
    (Homology.bettiOne K.space : ℤ) = 1 - eulerChar K := by
  have h := eulerChar_eq_sum_bettiNumber K ℚ 1 hd
  norm_num [Finset.sum_range_succ, bettiNumber_zero_of_isConnected K ℚ hconn] at h
  change (Homology.bettiNumber ℚ (TopCat.of K.space) 1 : ℤ) = 1 - eulerChar K
  omega

theorem bettiOne_polygon [FiniteDimensional ℝ E] (hK : IsPLSphere 1 K.space) :
    Homology.bettiOne K.space = 1 := by
  have hd : ∀ s ∈ K.faces, s.card ≤ 2 := fun _ hs =>
    hK.isCombinatorialManifold.card_le K hs
  have h := bettiOne_graph K hd hK.isConnected
  rw [eulerChar_of_isPLSphere_one K hK] at h
  omega

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BettiPolyhedra.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/OrderedChainCoordinates.lean ======
section


noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
namespace DifferentialGeometry.Topology.SimplicialComplex

universe u
variable {k ι : Type u} [Field k] [LinearOrder ι]

private def normalizedChainComplexXIso (K : PreAbstractSimplicialComplex ι) (n : ℕ) :
    ((orderedSimplicialSet K).normalizedChainComplex (ModuleCat.of k k)).X n ≅
      ModuleCat.of k (DirectSum ((orderedSimplicialSet K).nonDegenerate n) fun _ => k) := by
  classical
  exact ((orderedSimplicialSet K).isColimitCofanNormalizedChainComplex (ModuleCat.of k k) n)
    |>.coconePointUniqueUpToIso
      (ModuleCat.coproductCoconeIsColimit
        (fun _ : (orderedSimplicialSet K).nonDegenerate n => ModuleCat.of k k))

noncomputable def orderedNormalizedChainEquiv (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ) :
    ((orderedSimplicialSet K).normalizedChainComplex (ModuleCat.of k k)).X n ≃ₗ[k]
      ({s : Finset ι // s ∈ K ∧ s.card = n + 1} → k) := by
  letI : Fintype ((orderedSimplicialSet K).nonDegenerate n) := Fintype.ofFinite _
  exact (normalizedChainComplexXIso (k := k) K n).toLinearEquiv |>.trans
    (DirectSum.linearEquivFunOnFintype k _ (fun _ => k)) |>.trans
    (LinearEquiv.funCongrLeft k k (orderedNondegenerateFaceEquiv K n).symm)

theorem orderedNormalizedChainEquiv_generator (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ) (s : {s : Finset ι // s ∈ K ∧ s.card = n + 1}) :
    orderedNormalizedChainEquiv (k := k) K n
        (((orderedSimplicialSet K).ιNormalizedChainComplex
          (R := ModuleCat.of k k) (orderedSimplexOfFace K s.1 s.2.1 s.2.2).1).hom 1) =
      Pi.single s 1 := by
  classical
  let _ : Fintype ((orderedSimplicialSet K).nonDegenerate n) := Fintype.ofFinite _
  let x := orderedSimplexOfFace K s.1 s.2.1 s.2.2
  have hx : (orderedNondegenerateFaceEquiv K n).symm s = x := by
    rfl
  have hxs : (orderedNondegenerateFaceEquiv K n) x = s := by
    rw [← hx]
    exact (orderedNondegenerateFaceEquiv K n).apply_symm_apply s
  have hgen :
      (normalizedChainComplexXIso (k := k) K n).toLinearEquiv
          (((orderedSimplicialSet K).ιNormalizedChainComplex
            (R := ModuleCat.of k k) x.1).hom 1) =
        DirectSum.lof k ((orderedSimplicialSet K).nonDegenerate n) (fun _ => k) x 1 := by
    change ((normalizedChainComplexXIso (k := k) K n).hom.hom
        (((orderedSimplicialSet K).ιNormalizedChainComplex
          (R := ModuleCat.of k k) x.1).hom 1)) = _
    have hcomp :=
      ((orderedSimplicialSet K).isColimitCofanNormalizedChainComplex (ModuleCat.of k k) n)
        |>.comp_coconePointUniqueUpToIso_hom
          (ModuleCat.coproductCoconeIsColimit
            (fun _ : (orderedSimplicialSet K).nonDegenerate n => ModuleCat.of k k))
          ⟨x⟩
    change (orderedSimplicialSet K).ιNormalizedChainComplex x.1 ≫
        (normalizedChainComplexXIso (k := k) K n).hom =
      ModuleCat.ofHom
        (DirectSum.lof k ((orderedSimplicialSet K).nonDegenerate n) (fun _ => k) x) at hcomp
    simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_ofHom] using congr($(hcomp) (1 : k))
  change (LinearEquiv.funCongrLeft k k (orderedNondegenerateFaceEquiv K n).symm)
      ((DirectSum.linearEquivFunOnFintype k _ (fun _ => k))
        ((normalizedChainComplexXIso (k := k) K n).toLinearEquiv
          (((orderedSimplicialSet K).ιNormalizedChainComplex
            (R := ModuleCat.of k k) x.1).hom 1))) = _
  rw [hgen, DirectSum.linearEquivFunOnFintype_lof]
  apply funext
  intro t
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  by_cases h : s = t
  · subst t
    rw [hx]
    simp
  · have hxt : x ≠ (orderedNondegenerateFaceEquiv K n).symm t := by
      intro hxt
      apply h
      have := congrArg (orderedNondegenerateFaceEquiv K n) hxt
      rw [hxs, (orderedNondegenerateFaceEquiv K n).apply_symm_apply] at this
      exact this
    simp [hxt, h]

theorem orderedNormalizedChainEquiv_ι (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ) (x : (orderedSimplicialSet K).nonDegenerate n) :
    orderedNormalizedChainEquiv (k := k) K n
        (((orderedSimplicialSet K).ιNormalizedChainComplex
          (R := ModuleCat.of k k) x.1).hom 1) =
      Pi.single (orderedNondegenerateFaceEquiv K n x) 1 := by
  let s := orderedNondegenerateFaceEquiv K n x
  have hy : orderedSimplexOfFace K s.1 s.2.1 s.2.2 = x := by
    exact (orderedNondegenerateFaceEquiv K n).symm_apply_apply x
  have h := orderedNormalizedChainEquiv_generator (k := k) K n s
  rw [show (orderedSimplexOfFace K s.1 s.2.1 s.2.2).1 = x.1 from
    congrArg Subtype.val hy] at h
  simpa [s] using h

noncomputable def orderedNormalizedBoundary (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ) :
    ({s : Finset ι // s ∈ K ∧ s.card = n + 2} → k) →ₗ[k]
      ({s : Finset ι // s ∈ K ∧ s.card = n + 1} → k) := by
  let C := (orderedSimplicialSet K).normalizedChainComplex (ModuleCat.of k k)
  let eTop := orderedNormalizedChainEquiv (k := k) K (n + 1)
  exact (orderedNormalizedChainEquiv (k := k) K n).toLinearMap.comp
    ((C.d (n + 1) n).hom.comp eTop.symm.toLinearMap)

theorem vertices_delta_orderedSimplexOfFace (K : PreAbstractSimplicialComplex ι)
    {n : ℕ} (s : Finset ι) (hs : s ∈ K) (hn : s.card = n + 2) (i : Fin (n + 2)) :
    Finset.univ.image
        (((orderedSimplicialSet K).δ i (orderedSimplexOfFace K s hs hn).1).val.obj) =
      s.erase (s.orderEmbOfFin hn i) := by
  classical
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨j, hj⟩
    change s.orderEmbOfFin hn (i.succAbove j) = v at hj
    refine ⟨?_, ?_⟩
    · intro hv
      have heq : i.succAbove j = i := by
        apply (s.orderEmbOfFin hn).injective
        exact hj.trans hv
      exact Fin.succAbove_ne i j heq
    · rw [← hj]
      exact Finset.orderEmbOfFin_mem s hn _
  · rintro ⟨hvi, hvs⟩
    have hvRange : v ∈ Set.range (s.orderEmbOfFin hn) := by
      rw [Finset.range_orderEmbOfFin]
      exact hvs
    obtain ⟨j, hj⟩ := hvRange
    have hji : j ≠ i := by
      intro hji
      apply hvi
      rw [← hj, hji]
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hji
    refine ⟨q, ?_⟩
    change s.orderEmbOfFin hn (i.succAbove q) = v
    rw [hq, hj]

def orderedFaceErase (K : PreAbstractSimplicialComplex ι) {n : ℕ}
    (s : {s : Finset ι // s ∈ K ∧ s.card = n + 2}) (i : Fin (n + 2)) :
    {t : Finset ι // t ∈ K ∧ t.card = n + 1} := by
  let v := s.1.orderEmbOfFin s.2.2 i
  have hv : v ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 i
  refine ⟨s.1.erase v, ?_, ?_⟩
  · exact (K.isRelLowerSet_faces s.2.1).2 (Finset.erase_subset v s.1)
      (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, s.2.2]; omega))
  · rw [Finset.card_erase_of_mem hv, s.2.2]
    omega

theorem orderedSimplicialSet_nonDegenerate_delta (K : PreAbstractSimplicialComplex ι)
    {n : ℕ} (x : (orderedSimplicialSet K).nonDegenerate (n + 1)) (i : Fin (n + 2)) :
    (orderedSimplicialSet K).δ i x.1 ∈ (orderedSimplicialSet K).nonDegenerate n := by
  let _ : (orderedSimplicialSet K).Nonsingular := by
    unfold orderedSimplicialSet
    infer_instance
  exact SSet.nonDegenerate_δ x.2 i

theorem orderedNondegenerateFaceEquiv_delta (K : PreAbstractSimplicialComplex ι)
    {n : ℕ} (s : {s : Finset ι // s ∈ K ∧ s.card = n + 2}) (i : Fin (n + 2)) :
    orderedNondegenerateFaceEquiv K n
        ⟨(orderedSimplicialSet K).δ i (orderedSimplexOfFace K s.1 s.2.1 s.2.2).1,
          orderedSimplicialSet_nonDegenerate_delta K
            (orderedSimplexOfFace K s.1 s.2.1 s.2.2) i⟩ =
      orderedFaceErase K s i := by
  apply Subtype.ext
  exact vertices_delta_orderedSimplexOfFace K s.1 s.2.1 s.2.2 i

theorem orderedNormalizedBoundary_single (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ)
    (s : {s : Finset ι // s ∈ K ∧ s.card = n + 2}) :
    orderedNormalizedBoundary (k := k) K n (Pi.single s 1) =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.1 • Pi.single (orderedFaceErase K s i) 1 := by
  classical
  let X := orderedSimplicialSet K
  let x := orderedSimplexOfFace K s.1 s.2.1 s.2.2
  let C := X.normalizedChainComplex (ModuleCat.of k k)
  let eTop := orderedNormalizedChainEquiv (k := k) K (n + 1)
  have hinput : eTop.symm (Pi.single s 1) =
      (X.ιNormalizedChainComplex (R := ModuleCat.of k k) x.1).hom 1 := by
    apply eTop.injective
    simp only [eTop, LinearEquiv.apply_symm_apply]
    exact (orderedNormalizedChainEquiv_generator (k := k) K (n + 1) s).symm
  change orderedNormalizedChainEquiv (k := k) K n
      ((C.d (n + 1) n).hom (eTop.symm (Pi.single s 1))) = _
  rw [hinput]
  have hd := X.ιNormalizedChainComplex_d (R := ModuleCat.of k k) x.1
  have hd1 := congr($(hd) (1 : k))
  change (C.d (n + 1) n).hom
      ((X.ιNormalizedChainComplex (R := ModuleCat.of k k) x.1).hom 1) = _ at hd1
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
    LinearMap.smul_apply] at hd1
  rw [hd1, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_zsmul]
  rw [orderedNormalizedChainEquiv_ι (k := k) K n
    ⟨X.δ i x.1, orderedSimplicialSet_nonDegenerate_delta K x i⟩]
  rw [orderedNondegenerateFaceEquiv_delta K s i]
  rw [← Int.cast_smul_eq_zsmul k]
  simp

end DifferentialGeometry.Topology.SimplicialComplex

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u
variable {E : Type u}

theorem incidenceIndex_orderEmbOfFin (r : LinearOrder E) (s : Finset E)
    {n : ℕ} (hn : s.card = n) (i : Fin n) :
    incidenceIndex r s (s.orderEmbOfFin hn i) = i := by
  let _ := r
  classical
  have hfilter : s.filter (fun w => w < s.orderEmbOfFin hn i) =
      (Finset.Iio i).image (s.orderEmbOfFin hn) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hws, hwi⟩
      have hwRange : w ∈ Set.range (s.orderEmbOfFin hn) := by
        rw [Finset.range_orderEmbOfFin]
        exact hws
      obtain ⟨j, rfl⟩ := hwRange
      exact ⟨j, (s.orderEmbOfFin hn).lt_iff_lt.mp hwi, rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s hn j, (s.orderEmbOfFin hn).lt_iff_lt.mpr hji⟩
  rw [incidenceIndex, hfilter, Finset.card_image_of_injective _
    (s.orderEmbOfFin hn).injective, Fin.card_Iio]

theorem incidenceSign_orderEmbOfFin (r : LinearOrder E) (s : Finset E)
    {n : ℕ} (hn : s.card = n) (i : Fin n) :
    incidenceSign r s (s.orderEmbOfFin hn i) = (-1 : ℤ) ^ i.1 := by
  let _ := r
  rw [incidenceSign, incidenceIndex_orderEmbOfFin r s hn i]

end DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.SimplicialComplex

universe u
variable {k ι : Type u} [Field k] [LinearOrder ι]

theorem orderedNormalizedBoundary_single_apply (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ)
    (s : {s : Finset ι // s ∈ K ∧ s.card = n + 2})
    (t : {t : Finset ι // t ∈ K ∧ t.card = n + 1}) :
    orderedNormalizedBoundary (k := k) K n (Pi.single s 1) t =
      (DifferentialGeometry.Topology.PiecewiseLinear.simplexBoundaryCoefficient
        (inferInstance : LinearOrder ι) s.1 t.1 : k) := by
  classical
  let f : ι → k := fun v =>
    if s.1.erase v = t.1 then
      (DifferentialGeometry.Topology.PiecewiseLinear.incidenceSign
        (inferInstance : LinearOrder ι) s.1 v : k)
    else 0
  calc
    orderedNormalizedBoundary (k := k) K n (Pi.single s 1) t =
        (∑ i : Fin (n + 2), (-1 : k) ^ i.1 • Pi.single (orderedFaceErase K s i) 1) t :=
      congrFun (orderedNormalizedBoundary_single (k := k) K n s) t
    _ = ∑ i : Fin (n + 2), f ((s.1.orderIsoOfFin s.2.2) i) := by
      simp only [Finset.sum_apply, Pi.smul_apply]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hst : orderedFaceErase K s i = t
      · subst t
        rw [Pi.single_eq_same]
        simp [f, orderedFaceErase,
          DifferentialGeometry.Topology.PiecewiseLinear.incidenceSign_orderEmbOfFin]
      · have hv : s.1.erase (s.1.orderEmbOfFin s.2.2 i) ≠ t.1 := by
          intro hv
          apply hst
          apply Subtype.ext
          exact hv
        rw [Pi.single_eq_of_ne (fun h => hst h.symm)]
        simp [f, hv]
    _ = ∑ v : s.1, f v :=
      (s.1.orderIsoOfFin s.2.2).toEquiv.sum_comp (fun v : s.1 => f v)
    _ = ∑ v ∈ s.1, if s.1.erase v = t.1 then
          (DifferentialGeometry.Topology.PiecewiseLinear.incidenceSign
            (inferInstance : LinearOrder ι) s.1 v : k) else 0 := by
      change (∑ v : s.1, f v) = ∑ v ∈ s.1, f v
      simpa only using Finset.sum_coe_sort s.1 f
    _ = _ := by
      rw [DifferentialGeometry.Topology.PiecewiseLinear.simplexBoundaryCoefficient]
      push_cast
      rfl

theorem orderedNormalizedBoundary_apply (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ)
    (c : {s : Finset ι // s ∈ K ∧ s.card = n + 2} → k)
    (t : {t : Finset ι // t ∈ K ∧ t.card = n + 1}) :
    orderedNormalizedBoundary (k := k) K n c t =
      ∑ᶠ s, c s *
        (DifferentialGeometry.Topology.PiecewiseLinear.simplexBoundaryCoefficient
          (inferInstance : LinearOrder ι) s.1 t.1 : k) := by
  classical
  let _ : Finite {s : Finset ι // s ∈ K ∧ s.card = n + 2} :=
    Finite.of_injective
      (fun s => (⟨s.1, s.2.1⟩ : K.faces))
      (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset ι // s ∈ K ∧ s.card = n + 2} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hdecomp : c = ∑ s, Pi.single s (c s) := by
    ext s
    simpa only [Finset.sum_apply] using (Fintype.sum_pi_single s c).symm
  calc
    orderedNormalizedBoundary (k := k) K n c t =
        orderedNormalizedBoundary (k := k) K n (∑ s, Pi.single s (c s)) t :=
      congrArg (fun x => orderedNormalizedBoundary (k := k) K n x t) hdecomp
    _ = ∑ s, orderedNormalizedBoundary (k := k) K n (Pi.single s (c s)) t := by
      rw [map_sum, Finset.sum_apply]
    _ = ∑ s, c s *
        (DifferentialGeometry.Topology.PiecewiseLinear.simplexBoundaryCoefficient
          (inferInstance : LinearOrder ι) s.1 t.1 : k) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsingle : Pi.single s (c s) = c s • Pi.single s (1 : k) := by
        ext u
        by_cases hsu : s = u <;> simp [hsu]
      rw [hsingle, map_smul, Pi.smul_apply,
        orderedNormalizedBoundary_single_apply]
      exact smul_eq_mul (c s) _

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/OrderedChainCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryHomology.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology.SimplicialComplex

universe u
variable {k ι : Type u} [Field k]

def faceSubtypeEquivFacesOfCard (K : PreAbstractSimplicialComplex ι) [Finite K.faces] (m : ℕ) :
    {s : Finset ι // s ∈ K ∧ s.card = m} ≃ {s : Finset ι // s ∈ facesOfCard K m} where
  toFun s := ⟨s.1, (mem_facesOfCard K).mpr s.2⟩
  invFun s := ⟨s.1, (mem_facesOfCard K).mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem orderedNormalizedBoundary_boundary [LinearOrder ι]
    (K : PreAbstractSimplicialComplex ι) [Finite K.faces] (n : ℕ)
    (c : {s : Finset ι // s ∈ K ∧ s.card = n + 3} → k) :
    orderedNormalizedBoundary (k := k) K n
      (orderedNormalizedBoundary (k := k) K (n + 1) c) = 0 := by
  let C := (orderedSimplicialSet K).normalizedChainComplex (ModuleCat.of k k)
  let x := (orderedNormalizedChainEquiv (k := k) K (n + 2)).symm c
  have hdd : C.d (n + 1) n (C.d (n + 2) (n + 1) x) = 0 :=
    congrArg (fun f : C.X (n + 2) ⟶ C.X n => f x)
      (C.d_comp_d (n + 2) (n + 1) n)
  simpa [orderedNormalizedBoundary, C, x] using
    congrArg (orderedNormalizedChainEquiv (k := k) K n) hdd

end DifferentialGeometry.Topology.SimplicialComplex

namespace DifferentialGeometry.ShortComplex

universe v
variable {k : Type} [Field k]

theorem finrank_ker_eq_homology_add_range
    (S : CategoryTheory.ShortComplex (ModuleCat.{v} k)) [FiniteDimensional k S.X₂] :
    Module.finrank k (LinearMap.ker S.g.hom) = Module.finrank k S.homology +
      Module.finrank k (LinearMap.range S.f.hom) := by
  have h := finrank_eq_homology_add_range S
  have hr := S.g.hom.finrank_range_add_finrank_ker
  omega

end DifferentialGeometry.ShortComplex

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field k]

noncomputable def facePoint (K : Geometry.SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) : K.space :=
  ⟨s.centroid ℝ id, K.convexHull_subset_space hs
    (openSimplex_subset_convexHull s
      (centroid_mem_openSimplex (K.nonempty_of_mem_faces hs)))⟩

noncomputable def connectedComponentOfFace (K : Geometry.SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) : ConnectedComponents K.space :=
  ConnectedComponents.mk (facePoint K hs)

open Classical in
theorem mem_connectedComponentComplex_connectedComponentOfFace
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) :
    s ∈ (connectedComponentComplex K (connectedComponentOfFace K hs)).faces := by
  rw [connectedComponentOfFace, connectedComponentComplex_mk, mem_restrict_faces_iff]
  refine ⟨hs, ?_⟩
  exact (convex_convexHull ℝ (s : Set E)).isPreconnected.subset_connectedComponentIn
    (openSimplex_subset_convexHull s
      (centroid_mem_openSimplex (K.nonempty_of_mem_faces hs)))
    (K.convexHull_subset_space hs)

open Classical in
theorem connectedComponentOfFace_eq_of_mem
    (K : Geometry.SimplicialComplex ℝ E) (c : ConnectedComponents K.space)
    {s : Finset E} (hs : s ∈ K.faces)
    (hsc : s ∈ (connectedComponentComplex K c).faces) :
    connectedComponentOfFace K hs = c := by
  have hpC : (facePoint K hs : E) ∈ (connectedComponentComplex K c).space :=
    (connectedComponentComplex K c).convexHull_subset_space hsc
      (openSimplex_subset_convexHull s
        (centroid_mem_openSimplex (K.nonempty_of_mem_faces hs)))
  rw [connectedComponentComplex_space] at hpC
  obtain ⟨q, hq, hqp⟩ := hpC
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hq
  have hpq : facePoint K hs = q := Subtype.ext hqp.symm
  rw [connectedComponentOfFace, hpq]
  exact hq

open Classical in
theorem connectedComponentOfFace_eq_of_subset
    (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hts : t ⊆ s) :
    connectedComponentOfFace K ht = connectedComponentOfFace K hs := by
  let c := connectedComponentOfFace K hs
  have hsC := mem_connectedComponentComplex_connectedComponentOfFace K hs
  have htC : t ∈ (connectedComponentComplex K c).faces :=
    (connectedComponentComplex K c).down_closed hsC hts (K.nonempty_of_mem_faces ht)
  exact connectedComponentOfFace_eq_of_mem K c ht htC

open Classical in
theorem mem_connectedComponentComplex_faces_iff_connectedComponentOfFace_eq
    (K : Geometry.SimplicialComplex ℝ E) (c : ConnectedComponents K.space)
    {s : Finset E} (hs : s ∈ K.faces) :
    s ∈ (connectedComponentComplex K c).faces ↔ connectedComponentOfFace K hs = c := by
  constructor
  · exact connectedComponentOfFace_eq_of_mem K c hs
  · intro h
    have hm := mem_connectedComponentComplex_connectedComponentOfFace K hs
    simpa only [h] using hm

open Classical in
theorem exists_face_card_three_in_connectedComponent
    [FiniteDimensional ℝ E]
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsCombinatorialManifold 2 B) (c : ConnectedComponents B.space) :
    ∃ t : {t : Finset E // t ∈ B.faces ∧ t.card = 3},
      connectedComponentOfFace B t.2.1 = c := by
  let C := connectedComponentComplex B c
  let _ : Finite C.faces := (connectedComponentComplex_faces_finite B c).to_subtype
  have hC : IsCombinatorialManifoldWithBoundary 2 C :=
    hB.isCombinatorialManifoldWithBoundary.connectedComponentComplex c
  obtain ⟨p, hp⟩ := ConnectedComponents.surjective_coe c
  have hpC : (p : E) ∈ C.space := by
    change (p : E) ∈ (connectedComponentComplex B c).space
    rw [connectedComponentComplex_space]
    exact ⟨p, by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hp, rfl⟩
  obtain ⟨s, hsC, -⟩ := C.mem_space_iff.mp hpC
  obtain ⟨t, htC, -, htcard⟩ := hC.exists_face_superset_card_eq hsC
  have htB : t ∈ B.faces := by
    exact htC.1
  exact ⟨⟨t, htB, htcard⟩, connectedComponentOfFace_eq_of_mem B c htB htC⟩

open Classical in
theorem faceEulerChar_eq_sum_connectedComponentComplex
    [FiniteDimensional ℝ E]
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (c₀ : ConnectedComponents B.space) :
    let _ : Fintype (ConnectedComponents B.space) :=
      @Fintype.ofFinite (ConnectedComponents B.space) (finite_connectedComponents_space B)
    SimplicialComplex.faceEulerChar B.toPreAbstractSimplicialComplex =
      ∑ c : ConnectedComponents B.space,
        let _ : Finite (connectedComponentComplex B c).faces :=
          (connectedComponentComplex_faces_finite B c).to_subtype
        SimplicialComplex.faceEulerChar
          (connectedComponentComplex B c).toPreAbstractSimplicialComplex := by
  dsimp
  let _ : Finite (ConnectedComponents B.space) := finite_connectedComponents_space B
  let _ : Fintype (ConnectedComponents B.space) := Fintype.ofFinite _
  let S := (Set.toFinite B.faces).toFinset
  let g : Finset E → ConnectedComponents B.space := fun s =>
    if hs : s ∈ B.faces then connectedComponentOfFace B hs else c₀
  let f : Finset E → ℤ := fun s => -(-1 : ℤ) ^ s.card
  unfold SimplicialComplex.faceEulerChar
  rw [← Finset.sum_fiberwise S g f]
  apply Finset.sum_congr rfl
  intro c _
  let C := connectedComponentComplex B c
  let _ : Finite C.faces := (connectedComponentComplex_faces_finite B c).to_subtype
  apply Finset.sum_congr
  · ext s
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, S]
    constructor
    · rintro ⟨hsB, hg⟩
      have hcomp : connectedComponentOfFace B hsB = c := by
        simpa only [g, dite_eq_left hsB] using hg
      exact (mem_connectedComponentComplex_faces_iff_connectedComponentOfFace_eq
        B c hsB).mpr hcomp
    · intro hsC
      have hsB : s ∈ B.faces := hsC.1
      refine ⟨hsB, ?_⟩
      have hcomp := connectedComponentOfFace_eq_of_mem B c hsB hsC
      simpa only [g, dite_eq_left hsB] using hcomp
  · intro s _
    rfl

open Classical in
theorem faceEulerChar_lt_two_mul_card_of_component_not_sphere
    [FiniteDimensional ℝ E]
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsCombinatorialManifold 2 B)
    (c₀ : ConnectedComponents B.space)
    (hnot : ¬ IsPLSphere 2 (connectedComponentComplex B c₀).space) :
    SimplicialComplex.faceEulerChar B.toPreAbstractSimplicialComplex <
      (2 : ℤ) * Nat.card (ConnectedComponents B.space) := by
  let _ : Finite (ConnectedComponents B.space) := finite_connectedComponents_space B
  let _ : Fintype (ConnectedComponents B.space) := Fintype.ofFinite _
  rw [faceEulerChar_eq_sum_connectedComponentComplex B c₀]
  calc
    (∑ c : ConnectedComponents B.space,
        let _ : Finite (connectedComponentComplex B c).faces :=
          (connectedComponentComplex_faces_finite B c).to_subtype
        SimplicialComplex.faceEulerChar
          (connectedComponentComplex B c).toPreAbstractSimplicialComplex) <
        ∑ _c : ConnectedComponents B.space, (2 : ℤ) := by
      apply Finset.sum_lt_sum
      · intro c _
        let _ : Finite (connectedComponentComplex B c).faces :=
          (connectedComponentComplex_faces_finite B c).to_subtype
        exact (hB.connectedComponentComplex c).faceEulerChar_le_two
          (connectedComponentComplex B c)
          (isConnected_connectedComponentComplex_space B c)
      · refine ⟨c₀, Finset.mem_univ _, ?_⟩
        let _ : Finite (connectedComponentComplex B c₀).faces :=
          (connectedComponentComplex_faces_finite B c₀).to_subtype
        have hle := (hB.connectedComponentComplex c₀).faceEulerChar_le_two
          (connectedComponentComplex B c₀)
          (isConnected_connectedComponentComplex_space B c₀)
        have hne : SimplicialComplex.faceEulerChar
            (connectedComponentComplex B c₀).toPreAbstractSimplicialComplex ≠ 2 := by
          intro heq
          exact hnot ((hB.connectedComponentComplex c₀).isPLSphere_two_of_faceEulerChar_eq_two
            (connectedComponentComplex B c₀)
            (isConnected_connectedComponentComplex_space B c₀) heq)
        change SimplicialComplex.faceEulerChar
          (connectedComponentComplex B c₀).toPreAbstractSimplicialComplex < 2
        omega
    _ = (2 : ℤ) * Nat.card (ConnectedComponents B.space) := by
      rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
      simp [mul_comm]

theorem orderedNormalizedBoundary_intCast_apply
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (n : ℕ) (c : Finset E → ℤ)
    (t : {t : Finset E // t ∈ K.faces ∧ t.card = n + 1}) :
    let _ := r
    SimplicialComplex.orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex n
        (fun s => (c s.1 : k)) t =
      (orientedBoundary r K (n + 1) c t.1 : k) := by
  dsimp
  let _ := r
  classical
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = n + 2} :=
    Finite.of_injective
      (fun s => (⟨s.1, s.2.1⟩ : K.faces))
      (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = n + 2} := Fintype.ofFinite _
  rw [SimplicialComplex.orderedNormalizedBoundary_apply, finsum_eq_sum_of_fintype,
    orientedBoundary]
  push_cast
  let e := SimplicialComplex.faceSubtypeEquivFacesOfCard
    K.toPreAbstractSimplicialComplex (n + 2)
  calc
    (∑ s : {s : Finset E // s ∈ K.faces ∧ s.card = n + 2},
        (c s.1 : k) * (simplexBoundaryCoefficient r s.1 t.1 : k)) =
      ∑ s : {s : Finset E // s ∈ SimplicialComplex.facesOfCard
          K.toPreAbstractSimplicialComplex (n + 2)},
        (c s.1 : k) * (simplexBoundaryCoefficient r s.1 t.1 : k) := by
      exact e.sum_comp
        (fun s : {s : Finset E // s ∈ SimplicialComplex.facesOfCard
          K.toPreAbstractSimplicialComplex (n + 2)} =>
          (c s.1 : k) * (simplexBoundaryCoefficient r s.1 t.1 : k))
    _ = ∑ s ∈ SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex (n + 2),
        (c s : k) * (simplexBoundaryCoefficient r s t.1 : k) := by
      exact Finset.sum_coe_sort
        (SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex (n + 2))
        (fun s : Finset E => (c s : k) * (simplexBoundaryCoefficient r s t.1 : k))

theorem orderedNormalizedBoundary_apply_eq_sum_faceCofaces
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (n : ℕ) (c : Finset E → k)
    (t : {t : Finset E // t ∈ K.faces ∧ t.card = n + 1}) :
    let _ := r
    SimplicialComplex.orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex n
        (fun s => c s.1) t =
      ∑ s ∈ faceCofaces K t.1 (n + 2),
        c s * (simplexBoundaryCoefficient r s t.1 : k) := by
  dsimp
  let _ := r
  classical
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = n + 2} :=
    Finite.of_injective
      (fun s => (⟨s.1, s.2.1⟩ : K.faces))
      (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = n + 2} := Fintype.ofFinite _
  rw [SimplicialComplex.orderedNormalizedBoundary_apply, finsum_eq_sum_of_fintype]
  let e := SimplicialComplex.faceSubtypeEquivFacesOfCard
    K.toPreAbstractSimplicialComplex (n + 2)
  calc
    (∑ s : {s : Finset E // s ∈ K.faces ∧ s.card = n + 2},
        c s.1 * (simplexBoundaryCoefficient r s.1 t.1 : k)) =
      ∑ s : {s : Finset E // s ∈ SimplicialComplex.facesOfCard
          K.toPreAbstractSimplicialComplex (n + 2)},
        c s.1 * (simplexBoundaryCoefficient r s.1 t.1 : k) := by
      exact e.sum_comp
        (fun s : {s : Finset E // s ∈ SimplicialComplex.facesOfCard
          K.toPreAbstractSimplicialComplex (n + 2)} =>
          c s.1 * (simplexBoundaryCoefficient r s.1 t.1 : k))
    _ = ∑ s ∈ SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex (n + 2),
        c s * (simplexBoundaryCoefficient r s t.1 : k) := by
      exact Finset.sum_coe_sort
        (SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex (n + 2))
        (fun s : Finset E => c s * (simplexBoundaryCoefficient r s t.1 : k))
    _ = ∑ s ∈ faceCofaces K t.1 (n + 2),
        c s * (simplexBoundaryCoefficient r s t.1 : k) := by
      symm
      apply Finset.sum_subset
      · intro s hs
        exact (SimplicialComplex.mem_facesOfCard K.toPreAbstractSimplicialComplex).mpr
          ⟨((mem_faceCofaces K).mp hs).1, ((mem_faceCofaces K).mp hs).2.1⟩
      · intro s hs hst
        suffices simplexBoundaryCoefficient r s t.1 = 0 by rw [this, Int.cast_zero, mul_zero]
        rw [simplexBoundaryCoefficient]
        apply Finset.sum_eq_zero
        intro v hv
        rw [ite_eq_right]
        intro herase
        apply hst
        apply (mem_faceCofaces K).mpr
        refine ⟨((SimplicialComplex.mem_facesOfCard
          K.toPreAbstractSimplicialComplex).mp hs).1,
          ((SimplicialComplex.mem_facesOfCard
            K.toPreAbstractSimplicialComplex).mp hs).2, ?_⟩
        rw [← herase]
        exact Finset.erase_subset v s

open Classical in
noncomputable def componentOrientationChain
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (o : CoherentOrientation 2 B) (c : ConnectedComponents B.space) : Finset E → ℤ :=
  fun s => if hs : s ∈ B.faces ∧ s.card = 3 then
    if connectedComponentOfFace B hs.1 = c then o.sign s else 0 else 0

open Classical in
noncomputable def boundaryComponentCycle
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (o : CoherentOrientation 2 B) (c : ConnectedComponents B.space) :
    {s : Finset E // s ∈ B.faces ∧ s.card = 3} → k :=
  fun s => (componentOrientationChain B o c s.1 : k)

open Classical in
theorem orientedBoundary_componentOrientationChain
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (o : CoherentOrientation 2 B) (c : ConnectedComponents B.space)
    (t : {t : Finset E // t ∈ B.faces ∧ t.card = 2}) :
    orientedBoundary o.vertexOrder B 2 (componentOrientationChain B o c) t.1 =
      if connectedComponentOfFace B t.2.1 = c then
        orientedBoundary o.vertexOrder B 2 o.sign t.1 else 0 := by
  rw [orientedBoundary_eq_sum_faceCofaces, orientedBoundary_eq_sum_faceCofaces]
  by_cases htc : connectedComponentOfFace B t.2.1 = c
  · rw [ite_eq_left htc]
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨hsB, hscard, hts⟩ := (mem_faceCofaces B).mp hs
    have hcomp := connectedComponentOfFace_eq_of_subset B hsB t.2.1 hts
    have hcard : s.card = 3 := by omega
    have hsc : connectedComponentOfFace B hsB = c := hcomp.symm.trans htc
    simp [componentOrientationChain, hsB, hcard, hsc]
  · rw [ite_eq_right htc]
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨hsB, hscard, hts⟩ := (mem_faceCofaces B).mp hs
    have hcomp := connectedComponentOfFace_eq_of_subset B hsB t.2.1 hts
    have hcard : s.card = 3 := by omega
    have hsc : connectedComponentOfFace B hsB ≠ c := fun h => htc (hcomp.trans h)
    simp [componentOrientationChain, hsB, hcard, hsc]

open Classical in
theorem orderedNormalizedBoundary_boundaryComponentCycle
    [FiniteDimensional ℝ E]
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsCombinatorialManifold 2 B) (o : CoherentOrientation 2 B)
    (c : ConnectedComponents B.space) :
    let _ := o.vertexOrder
    SimplicialComplex.orderedNormalizedBoundary (k := k) B.toPreAbstractSimplicialComplex 1
      (boundaryComponentCycle B o c) = 0 := by
  dsimp
  let _ := o.vertexOrder
  ext t
  rw [show boundaryComponentCycle B o c =
      fun s => (componentOrientationChain B o c s.1 : k) from rfl]
  change SimplicialComplex.orderedNormalizedBoundary (k := k)
    B.toPreAbstractSimplicialComplex 1
      (fun s => (componentOrientationChain B o c s.1 : k)) t = 0
  rw [orderedNormalizedBoundary_intCast_apply o.vertexOrder B 1
    (componentOrientationChain B o c) t]
  rw [orientedBoundary_componentOrientationChain B o c t]
  have hzero := o.coherent t.1 t.2.1 t.2.2 (by
    rw [hB.card_faceCofaces_eq_two B t.2.1 t.2.2]
    omega)
  by_cases htc : connectedComponentOfFace B t.2.1 = c
  · rw [ite_eq_left htc, hzero]
    norm_num
  · rw [ite_eq_right htc]
    norm_num

abbrev OtherBoundaryComponent
    (B : Geometry.SimplicialComplex ℝ E) (c₀ : ConnectedComponents B.space) :=
  {c : ConnectedComponents B.space // c ≠ c₀}

open Classical in
noncomputable def boundaryComponentCombinationCoeff
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (o : CoherentOrientation 2 B) (c₀ : ConnectedComponents B.space)
    (a : OtherBoundaryComponent B c₀ → k) : Finset E → k :=
  fun s => if hs : s ∈ B.faces ∧ s.card = 3 then
    if hc : connectedComponentOfFace B hs.1 ≠ c₀ then
      a ⟨connectedComponentOfFace B hs.1, hc⟩ * (o.sign s : k)
    else 0 else 0

open Classical in
noncomputable def boundaryComponentCombination
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (o : CoherentOrientation 2 B) (c₀ : ConnectedComponents B.space) :
    (OtherBoundaryComponent B c₀ → k) →ₗ[k]
      ({s : Finset E // s ∈ B.faces ∧ s.card = 3} → k) where
  toFun a s := boundaryComponentCombinationCoeff B o c₀ a s.1
  map_add' a b := by
    ext s
    change boundaryComponentCombinationCoeff B o c₀ (a + b) s.1 =
      boundaryComponentCombinationCoeff B o c₀ a s.1 +
        boundaryComponentCombinationCoeff B o c₀ b s.1
    by_cases hc : connectedComponentOfFace B s.2.1 = c₀
    · simp [boundaryComponentCombinationCoeff, s.2.1, s.2.2, hc]
    · simp [boundaryComponentCombinationCoeff, s.2.1, s.2.2, hc, add_mul]
  map_smul' q a := by
    ext s
    change boundaryComponentCombinationCoeff B o c₀ (q • a) s.1 =
      q • boundaryComponentCombinationCoeff B o c₀ a s.1
    by_cases hc : connectedComponentOfFace B s.2.1 = c₀
    · simp [boundaryComponentCombinationCoeff, s.2.1, s.2.2, hc]
    · simp [boundaryComponentCombinationCoeff, s.2.1, s.2.2, hc, mul_assoc]

open Classical in
theorem orderedNormalizedBoundary_boundaryComponentCombination
    [FiniteDimensional ℝ E]
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsCombinatorialManifold 2 B) (o : CoherentOrientation 2 B)
    (c₀ : ConnectedComponents B.space) (a : OtherBoundaryComponent B c₀ → k) :
    let _ := o.vertexOrder
    SimplicialComplex.orderedNormalizedBoundary (k := k) B.toPreAbstractSimplicialComplex 1
      (boundaryComponentCombination B o c₀ a) = 0 := by
  dsimp
  let _ := o.vertexOrder
  ext t
  change SimplicialComplex.orderedNormalizedBoundary (k := k)
    B.toPreAbstractSimplicialComplex 1
      (fun s => boundaryComponentCombinationCoeff B o c₀ a s.1) t = 0
  rw [orderedNormalizedBoundary_apply_eq_sum_faceCofaces o.vertexOrder B 1
    (boundaryComponentCombinationCoeff B o c₀ a) t]
  let d := connectedComponentOfFace B t.2.1
  by_cases hd : d = c₀
  · apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨hsB, hscard, hts⟩ := (mem_faceCofaces B).mp hs
    have hcard : s.card = 3 := by omega
    have hcomp := connectedComponentOfFace_eq_of_subset B hsB t.2.1 hts
    have hsbase : connectedComponentOfFace B hsB = c₀ := hcomp.symm.trans hd
    simp [boundaryComponentCombinationCoeff, hsB, hcard, hsbase]
  · let d' : OtherBoundaryComponent B c₀ := ⟨d, hd⟩
    have hzero := o.coherent t.1 t.2.1 t.2.2 (by
      rw [hB.card_faceCofaces_eq_two B t.2.1 t.2.2]
      omega)
    calc
      (∑ s ∈ faceCofaces B t.1 (1 + 2),
          boundaryComponentCombinationCoeff B o c₀ a s *
            (simplexBoundaryCoefficient o.vertexOrder s t.1 : k)) =
        ∑ s ∈ faceCofaces B t.1 3,
          a d' * ((o.sign s : k) *
            (simplexBoundaryCoefficient o.vertexOrder s t.1 : k)) := by
          apply Finset.sum_congr rfl
          intro s hs
          obtain ⟨hsB, hscard, hts⟩ := (mem_faceCofaces B).mp hs
          have hcard : s.card = 3 := by omega
          have hcomp := connectedComponentOfFace_eq_of_subset B hsB t.2.1 hts
          have hsc : connectedComponentOfFace B hsB = d := hcomp.symm
          have hsnot : connectedComponentOfFace B hsB ≠ c₀ := hsc.trans_ne hd
          have hsub : (⟨connectedComponentOfFace B hsB, hsnot⟩ :
              OtherBoundaryComponent B c₀) = d' := Subtype.ext hsc
          simp [boundaryComponentCombinationCoeff, hsB, hcard, hsnot, hsub]
          ring
      _ = a d' * ∑ s ∈ faceCofaces B t.1 3,
          (o.sign s : k) *
            (simplexBoundaryCoefficient o.vertexOrder s t.1 : k) := by
          rw [Finset.mul_sum]
      _ = a d' * (orientedBoundary o.vertexOrder B 2 o.sign t.1 : k) := by
          rw [orientedBoundary_eq_sum_faceCofaces]
          push_cast
          rfl
      _ = 0 := by rw [hzero, Int.cast_zero, mul_zero]

open Classical in
noncomputable def boundaryComponentCombinationIn
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space) :
    (OtherBoundaryComponent (boundaryComplex 3 K) c₀ → k) →ₗ[k]
      ({s : Finset E // s ∈ K.faces ∧ s.card = 3} → k) where
  toFun a s := boundaryComponentCombinationCoeff (boundaryComplex 3 K)
    (o.boundary K hK) c₀ a s.1
  map_add' a b := by
    ext s
    change boundaryComponentCombinationCoeff (boundaryComplex 3 K)
        (o.boundary K hK) c₀ (a + b) s.1 =
      boundaryComponentCombinationCoeff (boundaryComplex 3 K)
          (o.boundary K hK) c₀ a s.1 +
        boundaryComponentCombinationCoeff (boundaryComplex 3 K)
          (o.boundary K hK) c₀ b s.1
    by_cases hs : s.1 ∈ (boundaryComplex 3 K).faces
    · have hscard : s.1.card = 3 := s.2.2
      by_cases hc : connectedComponentOfFace (boundaryComplex 3 K) hs = c₀
      · simp [boundaryComponentCombinationCoeff, hs, hscard, hc]
      · simp [boundaryComponentCombinationCoeff, hs, hscard, hc, add_mul]
    · simp [boundaryComponentCombinationCoeff, hs]
  map_smul' q a := by
    ext s
    change boundaryComponentCombinationCoeff (boundaryComplex 3 K)
        (o.boundary K hK) c₀ (q • a) s.1 =
      q • boundaryComponentCombinationCoeff (boundaryComplex 3 K)
        (o.boundary K hK) c₀ a s.1
    by_cases hs : s.1 ∈ (boundaryComplex 3 K).faces
    · have hscard : s.1.card = 3 := s.2.2
      by_cases hc : connectedComponentOfFace (boundaryComplex 3 K) hs = c₀
      · simp [boundaryComponentCombinationCoeff, hs, hscard, hc]
      · simp [boundaryComponentCombinationCoeff, hs, hscard, hc, mul_assoc]
    · simp [boundaryComponentCombinationCoeff, hs]

open Classical in
theorem orderedNormalizedBoundary_boundaryComponentCombinationIn
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space)
    (a : OtherBoundaryComponent (boundaryComplex 3 K) c₀ → k) :
    let _ := o.vertexOrder
    SimplicialComplex.orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1
      (boundaryComponentCombinationIn K hK o c₀ a) = 0 := by
  dsimp
  let B : Geometry.SimplicialComplex ℝ E := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  let oB : CoherentOrientation 2 B := o.boundary K hK
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex K hK
  have hBK : B.faces ⊆ K.faces := by
    simpa only [B] using boundaryComplex_faces_subset 3 K
  let _ := o.vertexOrder
  ext t
  change SimplicialComplex.orderedNormalizedBoundary (k := k)
    K.toPreAbstractSimplicialComplex 1
      (fun s => boundaryComponentCombinationCoeff B oB c₀ a s.1) t = 0
  rw [orderedNormalizedBoundary_apply_eq_sum_faceCofaces o.vertexOrder K 1
    (boundaryComponentCombinationCoeff B oB c₀ a) t]
  by_cases htB : t.1 ∈ B.faces
  · let tB : {t : Finset E // t ∈ B.faces ∧ t.card = 2} := ⟨t.1, htB, t.2.2⟩
    have hcycle := congrFun
      (orderedNormalizedBoundary_boundaryComponentCombination B hB oB c₀ a) tB
    change SimplicialComplex.orderedNormalizedBoundary (k := k)
      B.toPreAbstractSimplicialComplex 1
        (fun s => boundaryComponentCombinationCoeff B oB c₀ a s.1) tB = 0 at hcycle
    rw [orderedNormalizedBoundary_apply_eq_sum_faceCofaces o.vertexOrder B 1
      (boundaryComponentCombinationCoeff B oB c₀ a) tB] at hcycle
    rw [← hcycle]
    symm
    apply Finset.sum_subset
    · intro s hs
      obtain ⟨hsB, hscard, hts⟩ := (mem_faceCofaces B).mp hs
      exact (mem_faceCofaces K).mpr
        ⟨hBK hsB, hscard, hts⟩
    · intro s hsK hsB
      obtain ⟨hsKface, hscard, hts⟩ := (mem_faceCofaces K).mp hsK
      have hsnot : s ∉ B.faces := by
        intro hs
        apply hsB
        exact (mem_faceCofaces B).mpr ⟨hs, hscard, hts⟩
      simp [boundaryComponentCombinationCoeff, hsnot]
  · apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨hsK, hscard, hts⟩ := (mem_faceCofaces K).mp hs
    have hsnot : s ∉ B.faces := by
      intro hsB
      apply htB
      exact B.down_closed hsB hts (K.nonempty_of_mem_faces t.2.1)
    simp [boundaryComponentCombinationCoeff, hsnot]

open Classical in
noncomputable def orientedTopChainCoeff
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (o : CoherentOrientation 3 K)
    (x : {s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) : Finset E → k :=
  fun s => if hs : s ∈ K.faces ∧ s.card = 4 then
    x ⟨s, hs⟩ * (o.sign s : k) else 0

open Classical in
noncomputable def orientedTopChain
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (o : CoherentOrientation 3 K) :
    ({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) →ₗ[k]
      ({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) where
  toFun x s := orientedTopChainCoeff K o x s.1
  map_add' x y := by
    ext s
    simp [orientedTopChainCoeff, s.2.1, s.2.2, add_mul]
  map_smul' q x := by
    ext s
    simp [orientedTopChainCoeff, s.2.1, s.2.2, mul_assoc]

theorem orderedNormalizedBoundary_orientedTopChain_apply_of_faceCofaces_eq_singleton
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (o : CoherentOrientation 3 K)
    (x : {s : Finset E // s ∈ K.faces ∧ s.card = 4} → k)
    (t : {t : Finset E // t ∈ K.faces ∧ t.card = 3})
    (s : {s : Finset E // s ∈ K.faces ∧ s.card = 4}) :
    let _ := r
    faceCofaces K t.1 4 = {s.1} →
    SimplicialComplex.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o x) t =
      x s * (o.sign s.1 : k) *
        (simplexBoundaryCoefficient r s.1 t.1 : k) := by
  dsimp
  let _ := r
  intro hcofaces
  change SimplicialComplex.orderedNormalizedBoundary (k := k)
      K.toPreAbstractSimplicialComplex 2
        (fun s => orientedTopChainCoeff K o x s.1) t = _
  rw [orderedNormalizedBoundary_apply_eq_sum_faceCofaces r K 2
    (orientedTopChainCoeff K o x) t, hcofaces]
  simp [orientedTopChainCoeff, s.2.1, s.2.2]

theorem orderedNormalizedBoundary_orientedTopChain_apply_of_faceCofaces_eq_pair
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (o : CoherentOrientation 3 K)
    (x : {s : Finset E // s ∈ K.faces ∧ s.card = 4} → k)
    (f : {f : Finset E // f ∈ K.faces ∧ f.card = 3})
    (s t : {s : Finset E // s ∈ K.faces ∧ s.card = 4}) (hst : s.1 ≠ t.1) :
    let _ := r
    faceCofaces K f.1 4 = {s.1, t.1} →
    SimplicialComplex.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o x) f =
      x s * (o.sign s.1 : k) *
          (simplexBoundaryCoefficient r s.1 f.1 : k) +
        x t * (o.sign t.1 : k) *
          (simplexBoundaryCoefficient r t.1 f.1 : k) := by
  dsimp
  let _ := r
  intro hcofaces
  change SimplicialComplex.orderedNormalizedBoundary (k := k)
      K.toPreAbstractSimplicialComplex 2
        (fun s => orientedTopChainCoeff K o x s.1) f = _
  rw [orderedNormalizedBoundary_apply_eq_sum_faceCofaces r K 2
    (orientedTopChainCoeff K o x) f, hcofaces]
  simp [orientedTopChainCoeff, s.2.1, s.2.2, t.2.1, t.2.2, hst]

open Classical in
theorem orientedTopChain_coeff_eq_of_boundary_apply_eq_zero
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (o : CoherentOrientation 3 K)
    (x : {s : Finset E // s ∈ K.faces ∧ s.card = 4} → k)
    (f : {f : Finset E // f ∈ K.faces ∧ f.card = 3})
    (s t : {s : Finset E // s ∈ K.faces ∧ s.card = 4}) (hst : s.1 ≠ t.1)
    (hcofaces : faceCofaces K f.1 4 = {s.1, t.1})
    (hzero : let _ := o.vertexOrder
      SimplicialComplex.orderedNormalizedBoundary (k := k)
          K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o x) f = 0) :
    x s = x t := by
  have hsco : s.1 ∈ faceCofaces K f.1 4 := by
    rw [hcofaces]
    exact Finset.mem_insert_self _ _
  have htco : t.1 ∈ faceCofaces K f.1 4 := by
    rw [hcofaces]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨-, -, hfs⟩ := (mem_faceCofaces K).mp hsco
  obtain ⟨-, -, hft⟩ := (mem_faceCofaces K).mp htco
  have hcancel := o.pair_cancel_of_faceCofaces_eq f.2.1 f.2.2 hst hcofaces
  let _ := o.vertexOrder
  have hsco' : s.1 ∈ faceCofaces K f.1 4 :=
    (mem_faceCofaces K).mpr ⟨s.2.1, s.2.2, hfs⟩
  have htco' : t.1 ∈ faceCofaces K f.1 4 :=
    (mem_faceCofaces K).mpr ⟨t.2.1, t.2.2, hft⟩
  have hsub : ({s.1, t.1} : Finset (Finset E)) ⊆ faceCofaces K f.1 4 := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hsco', htco'⟩
  have htwo : (faceCofaces K f.1 4).card = 2 :=
    (hK.card_faceCofaces_eq_one_or_two K f.2.1 f.2.2).resolve_left (by
      have hge := Finset.card_le_card hsub
      rw [Finset.card_pair hst] at hge
      intro hone
      rw [hone] at hge
      omega)
  have hcofaces' : faceCofaces K f.1 4 = {s.1, t.1} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [htwo, Finset.card_pair hst]
  have hvalue := orderedNormalizedBoundary_orientedTopChain_apply_of_faceCofaces_eq_pair
    o.vertexOrder K o x f s t hst hcofaces'
  dsimp at hzero hvalue
  have hcancelQ :
      (o.sign s.1 : k) * (simplexBoundaryCoefficient o.vertexOrder s.1 f.1 : k) +
        (o.sign t.1 : k) * (simplexBoundaryCoefficient o.vertexOrder t.1 f.1 : k) = 0 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_zero] using
      congrArg (fun z : ℤ => (z : k)) hcancel
  rw [hvalue] at hzero
  let A : k := (o.sign s.1 : k) *
    (simplexBoundaryCoefficient o.vertexOrder s.1 f.1 : k)
  let B : k := (o.sign t.1 : k) *
    (simplexBoundaryCoefficient o.vertexOrder t.1 f.1 : k)
  have hAne : A ≠ 0 := by
    apply mul_ne_zero
    · rcases o.sign_top s.1 s.2.1 s.2.2 with h | h <;> simp [h]
    · rcases simplexBoundaryCoefficient_eq_one_or_neg_one o.vertexOrder hfs
        (by omega) with h | h <;> simp [h]
  have hAB : A + B = 0 := by simpa only [A, B] using hcancelQ
  have hB : B = -A := eq_neg_of_add_eq_zero_right hAB
  have hprod : (x s - x t) * A = 0 := by
    calc
      (x s - x t) * A = x s * A + x t * B := by rw [hB]; ring
      _ = 0 := by simpa only [A, B, mul_assoc] using hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hAne)

open Classical in
noncomputable def topBoundaryAndBoundaryComponents
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space) :
    (({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) ×
      (OtherBoundaryComponent (boundaryComplex 3 K) c₀ → k)) →ₗ[k]
        ({s : Finset E // s ∈ K.faces ∧ s.card = 3} → k) := by
  let _ := o.vertexOrder
  exact {
    toFun := fun z =>
      SimplicialComplex.orderedNormalizedBoundary (k := k)
          K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o z.1) +
        boundaryComponentCombinationIn K hK o c₀ z.2
    map_add' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
    map_smul' := by
      intro q x
      simp }

open Classical in
theorem orderedNormalizedBoundary_topBoundaryAndBoundaryComponents
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space)
    (z : ({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) ×
      (OtherBoundaryComponent (boundaryComplex 3 K) c₀ → k)) :
    let _ := o.vertexOrder
    SimplicialComplex.orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1
      (topBoundaryAndBoundaryComponents K hK o c₀ z) = 0 := by
  dsimp
  let _ := o.vertexOrder
  rw [show topBoundaryAndBoundaryComponents K hK o c₀ z =
    SimplicialComplex.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o z.1) +
      boundaryComponentCombinationIn K hK o c₀ z.2 from rfl]
  rw [map_add, SimplicialComplex.orderedNormalizedBoundary_boundary,
    orderedNormalizedBoundary_boundaryComponentCombinationIn, zero_add]

open Classical in
theorem topBoundaryAndBoundaryComponents_fst_eq_of_dualGraph_adj
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space)
    (z : ({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) ×
      (OtherBoundaryComponent (boundaryComplex 3 K) c₀ → k))
    (hz : topBoundaryAndBoundaryComponents K hK o c₀ z = 0)
    {s t : {s : Finset E // s ∈ K.faces ∧ s.card = 4}}
    (hadj : (dualGraph 3 K).Adj s t) :
    z.1 s = z.1 t := by
  obtain ⟨hne, f, hf, hfcard, hfs, hft⟩ := hadj
  have hst : s.1 ≠ t.1 := fun h => hne (Subtype.ext h)
  have hsco : s.1 ∈ faceCofaces K f 4 :=
    (mem_faceCofaces K).mpr ⟨s.2.1, s.2.2, hfs⟩
  have htco : t.1 ∈ faceCofaces K f 4 :=
    (mem_faceCofaces K).mpr ⟨t.2.1, t.2.2, hft⟩
  have hsub : ({s.1, t.1} : Finset (Finset E)) ⊆ faceCofaces K f 4 := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hsco, htco⟩
  have htwo : (faceCofaces K f 4).card = 2 :=
    (hK.card_faceCofaces_eq_one_or_two K hf hfcard).resolve_left (by
      have hge := Finset.card_le_card hsub
      rw [Finset.card_pair hst] at hge
      intro hone
      rw [hone] at hge
      omega)
  have hpair : faceCofaces K f 4 = {s.1, t.1} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [htwo, Finset.card_pair hst]
  have hfnot : f ∉ (boundaryComplex 3 K).faces := by
    intro hfB
    have hone := (hK.mem_boundaryComplex_iff_card_cofaces_eq_one K hf hfcard).mp hfB
    rw [hpair, Finset.card_pair hst] at hone
    omega
  let f' : {f : Finset E // f ∈ K.faces ∧ f.card = 3} := ⟨f, hf, hfcard⟩
  have hD : let _ := o.vertexOrder
      SimplicialComplex.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o z.1) f' = 0 := by
    dsimp
    let B : Geometry.SimplicialComplex ℝ E := boundaryComplex 3 K
    let oB : CoherentOrientation 2 B := o.boundary K hK
    let _ := o.vertexOrder
    have hb : boundaryComponentCombinationIn K hK o c₀ z.2 f' = 0 := by
      change boundaryComponentCombinationCoeff B oB c₀ z.2 f = 0
      simp [boundaryComponentCombinationCoeff, B, hfnot]
    have hzval := congrFun hz f'
    rw [show topBoundaryAndBoundaryComponents K hK o c₀ z =
      SimplicialComplex.orderedNormalizedBoundary (k := k)
          K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o z.1) +
        boundaryComponentCombinationIn K hK o c₀ z.2 from rfl] at hzval
    simpa only [Pi.add_apply, hb, add_zero, Pi.zero_apply] using hzval
  exact orientedTopChain_coeff_eq_of_boundary_apply_eq_zero
    K hK o z.1 f' s t hst hpair hD

open Classical in
theorem topBoundaryAndBoundaryComponents_fst_eq_of_dualGraph_reachable
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space)
    (z : ({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) ×
      (OtherBoundaryComponent (boundaryComplex 3 K) c₀ → k))
    (hz : topBoundaryAndBoundaryComponents K hK o c₀ z = 0)
    {s t : {s : Finset E // s ∈ K.faces ∧ s.card = 4}}
    (hreach : (dualGraph 3 K).Reachable s t) :
    z.1 s = z.1 t := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | cons h _ ih =>
      exact (topBoundaryAndBoundaryComponents_fst_eq_of_dualGraph_adj
        K hK o c₀ z hz h).trans ih

open Classical in
theorem topBoundaryAndBoundaryComponents_fst_eq_zero_of_base_boundary_face
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space)
    (z : ({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) ×
      (OtherBoundaryComponent (boundaryComplex 3 K) c₀ → k))
    (hz : topBoundaryAndBoundaryComponents K hK o c₀ z = 0)
    (t : {t : Finset E // t ∈ K.faces ∧ t.card = 3})
    (htB : t.1 ∈ (boundaryComplex 3 K).faces)
    (hcomp : connectedComponentOfFace (boundaryComplex 3 K) htB = c₀)
    (s : {s : Finset E // s ∈ K.faces ∧ s.card = 4})
    (hcofaces : faceCofaces K t.1 4 = {s.1}) :
    z.1 s = 0 := by
  have hsco : s.1 ∈ faceCofaces K t.1 4 := by
    rw [hcofaces]
    exact Finset.mem_singleton_self _
  obtain ⟨-, -, hts⟩ := (mem_faceCofaces K).mp hsco
  let B : Geometry.SimplicialComplex ℝ E := boundaryComplex 3 K
  let oB : CoherentOrientation 2 B := o.boundary K hK
  let F : Finset (Finset E) := faceCofaces K t.1 4
  let S : Finset (Finset E) := {s.1}
  have hFS : F = S := hcofaces
  let _ := o.vertexOrder
  have hcurF : faceCofaces K t.1 4 = F := by
    apply Finset.ext
    intro u
    simp only [mem_faceCofaces, F]
  have hScur : S = ({s.1} : Finset (Finset E)) := by
    apply Finset.ext
    intro u
    simp only [S, Finset.mem_singleton]
  have hcofaces' : faceCofaces K t.1 4 = {s.1} := hcurF.trans (hFS.trans hScur)
  have hb : boundaryComponentCombinationIn K hK o c₀ z.2 t = 0 := by
    change boundaryComponentCombinationCoeff B oB c₀ z.2 t.1 = 0
    simp [boundaryComponentCombinationCoeff, B, htB, t.2.2, hcomp]
  have hD : SimplicialComplex.orderedNormalizedBoundary (k := k)
      K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o z.1) t = 0 := by
    have hzval := congrFun hz t
    rw [show topBoundaryAndBoundaryComponents K hK o c₀ z =
      SimplicialComplex.orderedNormalizedBoundary (k := k)
          K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o z.1) +
        boundaryComponentCombinationIn K hK o c₀ z.2 from rfl] at hzval
    simpa only [Pi.add_apply, hb, add_zero, Pi.zero_apply] using hzval
  have hvalue := orderedNormalizedBoundary_orientedTopChain_apply_of_faceCofaces_eq_singleton
    o.vertexOrder K o z.1 t s hcofaces'
  dsimp at hvalue
  rw [hvalue] at hD
  have hsign : (o.sign s.1 : k) ≠ 0 := by
    rcases o.sign_top s.1 s.2.1 s.2.2 with h | h <;> simp [h]
  have hcoefficient : (simplexBoundaryCoefficient o.vertexOrder s.1 t.1 : k) ≠ 0 := by
    rcases simplexBoundaryCoefficient_eq_one_or_neg_one o.vertexOrder hts
      (by omega) with h | h <;> simp [h]
  have hprod : z.1 s * ((o.sign s.1 : k) *
      (simplexBoundaryCoefficient o.vertexOrder s.1 t.1 : k)) = 0 := by
    simpa only [mul_assoc] using hD
  exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hsign hcoefficient)

open Classical in
theorem topBoundaryAndBoundaryComponents_fst_eq_zero
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space)
    (z : ({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) ×
      (OtherBoundaryComponent (boundaryComplex 3 K) c₀ → k))
    (hz : topBoundaryAndBoundaryComponents K hK o c₀ z = 0) :
    z.1 = 0 := by
  let B : Geometry.SimplicialComplex ℝ E := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex K hK
  obtain ⟨tB, htcomp⟩ := exists_face_card_three_in_connectedComponent B hB c₀
  let t : {t : Finset E // t ∈ K.faces ∧ t.card = 3} :=
    ⟨tB.1, boundaryComplex_faces_subset 3 K tB.2.1, tB.2.2⟩
  have hone := (hK.mem_boundaryComplex_iff_card_cofaces_eq_one K t.2.1 t.2.2).mp tB.2.1
  obtain ⟨s, hcofaces⟩ := Finset.card_eq_one.mp hone
  have hsco : s ∈ faceCofaces K t.1 4 := by
    rw [hcofaces]
    exact Finset.mem_singleton_self _
  obtain ⟨hsK, hscard, -⟩ := (mem_faceCofaces K).mp hsco
  let s₀ : {s : Finset E // s ∈ K.faces ∧ s.card = 4} := ⟨s, hsK, hscard⟩
  have hs₀zero : z.1 s₀ = 0 :=
    topBoundaryAndBoundaryComponents_fst_eq_zero_of_base_boundary_face
      K hK o c₀ z hz t tB.2.1 htcomp s₀ hcofaces
  funext q
  have hreach : (dualGraph 3 K).Reachable s₀ q :=
    hK.dualGraph_preconnected hconn.isPreconnected s₀ q
  have heq := topBoundaryAndBoundaryComponents_fst_eq_of_dualGraph_reachable
    K hK o c₀ z hz hreach
  exact heq.symm.trans hs₀zero

open Classical in
theorem topBoundaryAndBoundaryComponents_snd_apply_eq_zero_of_fst_eq_zero
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space)
    (z : ({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) ×
      (OtherBoundaryComponent (boundaryComplex 3 K) c₀ → k))
    (hz : topBoundaryAndBoundaryComponents K hK o c₀ z = 0)
    (hfst : z.1 = 0) (c : OtherBoundaryComponent (boundaryComplex 3 K) c₀) :
    z.2 c = 0 := by
  let B : Geometry.SimplicialComplex ℝ E := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  let oB : CoherentOrientation 2 B := o.boundary K hK
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex K hK
  obtain ⟨tB, htcomp⟩ := exists_face_card_three_in_connectedComponent B hB c.1
  let t : {t : Finset E // t ∈ K.faces ∧ t.card = 3} :=
    ⟨tB.1, boundaryComplex_faces_subset 3 K tB.2.1, tB.2.2⟩
  have htop : let _ := o.vertexOrder
      SimplicialComplex.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o z.1) t = 0 := by
    dsimp
    let _ := o.vertexOrder
    rw [hfst, map_zero, map_zero]
    rfl
  have hbc : boundaryComponentCombinationIn K hK o c₀ z.2 t = 0 := by
    let _ := o.vertexOrder
    have hzval := congrFun hz t
    rw [show topBoundaryAndBoundaryComponents K hK o c₀ z =
      SimplicialComplex.orderedNormalizedBoundary (k := k)
          K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o z.1) +
        boundaryComponentCombinationIn K hK o c₀ z.2 from rfl] at hzval
    dsimp at htop
    simpa only [Pi.add_apply, htop, zero_add, Pi.zero_apply] using hzval
  have hcnot : connectedComponentOfFace B tB.2.1 ≠ c₀ := htcomp.trans_ne c.2
  have hcsub : (⟨connectedComponentOfFace B tB.2.1, hcnot⟩ :
      OtherBoundaryComponent B c₀) = c := Subtype.ext htcomp
  change boundaryComponentCombinationCoeff B oB c₀ z.2 tB.1 = 0 at hbc
  simp only [boundaryComponentCombinationCoeff, tB.2.1, tB.2.2, and_self,
    dite_true, hcsub] at hbc
  by_cases hc : connectedComponentOfFace B tB.2.1 ≠ c₀
  · rw [dite_eq_left hc] at hbc
    have hsign : (oB.sign tB.1 : k) ≠ 0 := by
      rcases oB.sign_top tB.1 tB.2.1 tB.2.2 with h | h <;> simp [h]
    exact (mul_eq_zero.mp hbc).resolve_right hsign
  · exact (hc hcnot).elim

open Classical in
theorem topBoundaryAndBoundaryComponents_eq_zero
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space)
    (z : ({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) ×
      (OtherBoundaryComponent (boundaryComplex 3 K) c₀ → k))
    (hz : topBoundaryAndBoundaryComponents K hK o c₀ z = 0) :
    z = 0 := by
  have hfst := topBoundaryAndBoundaryComponents_fst_eq_zero K hK hconn o c₀ z hz
  apply Prod.ext hfst
  funext c
  exact topBoundaryAndBoundaryComponents_snd_apply_eq_zero_of_fst_eq_zero
    K hK o c₀ z hz hfst c

open Classical in
theorem topBoundaryAndBoundaryComponents_injective
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space) :
    Function.Injective (topBoundaryAndBoundaryComponents (k := k) K hK o c₀) := by
  intro z w hzw
  apply sub_eq_zero.mp
  apply topBoundaryAndBoundaryComponents_eq_zero (k := k) K hK hconn o c₀
  rw [map_sub, hzw, sub_self]

open Classical in
noncomputable def topBoundaryAndBoundaryComponentsToCycles
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space) :
    let B := boundaryComplex 3 K
    let _ := o.vertexOrder
    (({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) ×
      (OtherBoundaryComponent B c₀ → k)) →ₗ[k]
      LinearMap.ker
        (((SimplicialComplex.orderedSimplicialSet
          K.toPreAbstractSimplicialComplex).normalizedChainComplex
          (ModuleCat.of k k)).d 2 1).hom := by
  dsimp
  let _ := o.vertexOrder
  let X := SimplicialComplex.orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let C := X.normalizedChainComplex (ModuleCat.of k k)
  let e₁ := SimplicialComplex.orderedNormalizedChainEquiv (k := k)
    K.toPreAbstractSimplicialComplex 1
  let e₂ := SimplicialComplex.orderedNormalizedChainEquiv (k := k)
    K.toPreAbstractSimplicialComplex 2
  let L := topBoundaryAndBoundaryComponents (k := k) K hK o c₀
  exact {
    toFun := fun z => ⟨e₂.symm (L z), by
      have hcoord := orderedNormalizedBoundary_topBoundaryAndBoundaryComponents
        (k := k) K hK o c₀ z
      dsimp at hcoord
      have heq : e₁ (C.d 2 1 (e₂.symm (L z))) = 0 := by
        simpa [SimplicialComplex.orderedNormalizedBoundary, X, C, e₁, e₂, L] using hcoord
      exact e₁.injective (by simpa using heq)⟩
    map_add' := by
      intro z w
      apply Subtype.ext
      simp [e₂, L]
    map_smul' := by
      intro q z
      apply Subtype.ext
      simp [e₂, L] }

open Classical in
theorem topBoundaryAndBoundaryComponentsToCycles_injective
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space) :
    let _ := o.vertexOrder
    Function.Injective (topBoundaryAndBoundaryComponentsToCycles (k := k) K hK o c₀) := by
  dsimp
  let _ := o.vertexOrder
  let e₂ := SimplicialComplex.orderedNormalizedChainEquiv (k := k)
    K.toPreAbstractSimplicialComplex 2
  intro z w hzw
  apply topBoundaryAndBoundaryComponents_injective (k := k) K hK hconn o c₀
  apply e₂.symm.injective
  exact congrArg Subtype.val hzw

open Classical in
theorem card_otherBoundaryComponent_le_bettiNumber_two
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space) :
    Nat.card (OtherBoundaryComponent (boundaryComplex 3 K) c₀) ≤
      Homology.bettiNumber k (TopCat.of K.space) 2 := by
  let B : Geometry.SimplicialComplex ℝ E := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  let _ : Finite (ConnectedComponents B.space) := finite_connectedComponents_space B
  let _ : Fintype (ConnectedComponents B.space) := Fintype.ofFinite _
  let _ : Fintype (OtherBoundaryComponent B c₀) := Fintype.ofFinite _
  let Top := {s : Finset E // s ∈ K.faces ∧ s.card = 4}
  let _ : Finite Top := Finite.of_injective
    (fun s => (⟨s.1, s.2.1⟩ : K.faces))
    (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype Top := Fintype.ofFinite _
  let _ := o.vertexOrder
  let X := SimplicialComplex.orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let R := ModuleCat.of k k
  let C := X.normalizedChainComplex R
  let _ : FiniteDimensional k (C.X 2) :=
    DifferentialGeometry.SSet.finiteDimensional_normalizedChainComplex_X X R 2
  let _ : FiniteDimensional k (C.X 3) :=
    DifferentialGeometry.SSet.finiteDimensional_normalizedChainComplex_X X R 3
  let _ : FiniteDimensional k (C.sc' 3 2 1).X₂ := by
    change FiniteDimensional k (C.X 2)
    infer_instance
  let J := topBoundaryAndBoundaryComponentsToCycles (k := k) K hK o c₀
  have hJ : Function.Injective J :=
    topBoundaryAndBoundaryComponentsToCycles_injective (k := k) K hK hconn o c₀
  have hinj := LinearMap.finrank_le_finrank_of_injective hJ
  have hdomain : Module.finrank k (Top → k) +
      Module.finrank k (OtherBoundaryComponent B c₀ → k) ≤
      Module.finrank k (LinearMap.ker (C.d 2 1).hom) := by
    simpa [J, Top, B, C, X, R, Module.finrank_prod] using hinj
  have hker := DifferentialGeometry.ShortComplex.finrank_ker_eq_homology_add_range
    (C.sc' 3 2 1)
  change Module.finrank k (LinearMap.ker (C.d 2 1).hom) =
    Module.finrank k (C.sc' 3 2 1).homology +
      Module.finrank k (LinearMap.range (C.d 3 2).hom) at hker
  have hsc := (CategoryTheory.ShortComplex.homologyMapIso
    (C.isoSc' 3 2 1 (by simp) (by simp))).toLinearEquiv.finrank_eq
  change Module.finrank k (C.homology 2) =
    Module.finrank k (C.sc' 3 2 1).homology at hsc
  have hrange := LinearMap.finrank_range_le (C.d 3 2).hom
  let e₃ := SimplicialComplex.orderedNormalizedChainEquiv (k := k)
    K.toPreAbstractSimplicialComplex 3
  have hC3 : Module.finrank k (C.X 3) = Fintype.card Top := by
    have he := e₃.finrank_eq
    change Module.finrank k (C.X 3) = Module.finrank k (Top → k) at he
    rw [Module.finrank_pi] at he
    exact he
  have hnorm := (isoOfQuasiIsoAt (X.toNormalizedChainComplex R) 2).toLinearEquiv.finrank_eq
  change Module.finrank k ((X.chainComplex R).homology 2) =
    Module.finrank k (C.homology 2) at hnorm
  have hreal := (DifferentialGeometry.SSet.realizationHomologyIso R X 2).toLinearEquiv.finrank_eq
  let F := (singularHomologyFunctor (ModuleCat k) 2).obj R
  let e : _root_.SSet.toTop.obj X ≅ TopCat.of K.space :=
    TopCat.isoOfHomeo (by simpa [X] using
      SimplicialComplex.geometricRealizationHomeomorphism K)
  have hhomeo := (F.mapIso e).toLinearEquiv.finrank_eq
  have hbetti : Module.finrank k (C.homology 2) =
      Homology.bettiNumber k (TopCat.of K.space) 2 := by
    calc
      Module.finrank k (C.homology 2) =
          Module.finrank k ((X.chainComplex R).homology 2) := hnorm.symm
      _ = Module.finrank k (((singularHomologyFunctor (ModuleCat k) 2).obj R).obj
          (_root_.SSet.toTop.obj X)) := hreal
      _ = Module.finrank k (((singularHomologyFunctor (ModuleCat k) 2).obj R).obj
          (TopCat.of K.space)) := by simpa [F, X] using hhomeo
      _ = Homology.bettiNumber k (TopCat.of K.space) 2 := rfl
  rw [Module.finrank_pi, Module.finrank_pi] at hdomain
  rw [← hsc, hbetti] at hker
  rw [hC3] at hrange
  change Nat.card (OtherBoundaryComponent B c₀) ≤
    Homology.bettiNumber k (TopCat.of K.space) 2
  rw [Nat.card_eq_fintype_card]
  omega

open Classical in
theorem orientedTopChain_involutive
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (o : CoherentOrientation 3 K)
    (x : {s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) :
    orientedTopChain K o (orientedTopChain K o x) = x := by
  funext s
  rcases o.sign_top s.1 s.2.1 s.2.2 with h | h <;>
    simp [orientedTopChain, orientedTopChainCoeff, s.2.1, s.2.2, h]

open Classical in
theorem orientedTopChain_injective
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (o : CoherentOrientation 3 K) : Function.Injective (orientedTopChain (k := k) K o) := by
  intro x y hxy
  calc
    x = orientedTopChain K o (orientedTopChain K o x) :=
      (orientedTopChain_involutive (k := k) K o x).symm
    _ = orientedTopChain K o (orientedTopChain K o y) :=
      congrArg (orientedTopChain (k := k) K o) hxy
    _ = y := orientedTopChain_involutive (k := k) K o y

open Classical in
theorem orderedNormalizedBoundary_two_injective
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space) :
    let _ := o.vertexOrder
    Function.Injective
      (SimplicialComplex.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2) := by
  dsimp
  let B := boundaryComplex 3 K
  let L := topBoundaryAndBoundaryComponents (k := k) K hK o c₀
  let Q := boundaryComponentCombinationIn (k := k) K hK o c₀
  have hLzero : ∀ z, L z = 0 → z = 0 := by
    intro z hz
    exact topBoundaryAndBoundaryComponents_eq_zero (k := k) K hK hconn o c₀ z hz
  let _ := o.vertexOrder
  intro u v huv
  let a := orientedTopChain K o (u - v)
  let z : ({s : Finset E // s ∈ K.faces ∧ s.card = 4} → k) ×
      (OtherBoundaryComponent B c₀ → k) := (a, 0)
  have hz : L z = 0 := by
    change SimplicialComplex.orderedNormalizedBoundary (k := k)
          K.toPreAbstractSimplicialComplex 2 (orientedTopChain K o a) +
        Q 0 = 0
    rw [orientedTopChain_involutive]
    simp only [map_sub, huv, sub_self, map_zero, add_zero]
  have hzzero := hLzero z hz
  have ha : a = 0 := congrArg Prod.fst hzzero
  apply sub_eq_zero.mp
  apply orientedTopChain_injective (k := k) K o
  simpa only [a, map_zero] using ha

open Classical in
theorem normalizedChainDifferential_three_two_injective
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space) :
    let _ := o.vertexOrder
    Function.Injective
      (((SimplicialComplex.orderedSimplicialSet
          K.toPreAbstractSimplicialComplex).normalizedChainComplex
        (ModuleCat.of k k)).d 3 2).hom := by
  dsimp
  have hcoord := orderedNormalizedBoundary_two_injective (k := k) K hK hconn o c₀
  let _ := o.vertexOrder
  let X := SimplicialComplex.orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let C := X.normalizedChainComplex (ModuleCat.of k k)
  let e₂ := SimplicialComplex.orderedNormalizedChainEquiv (k := k)
    K.toPreAbstractSimplicialComplex 2
  let e₃ := SimplicialComplex.orderedNormalizedChainEquiv (k := k)
    K.toPreAbstractSimplicialComplex 3
  intro x y hxy
  apply e₃.injective
  apply hcoord
  have heq := congrArg e₂ hxy
  simpa [SimplicialComplex.orderedNormalizedBoundary, X, C, e₂, e₃] using heq

open Classical in
theorem bettiNumber_three_eq_zero_of_coherentOrientation
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space) :
    Homology.bettiNumber k (TopCat.of K.space) 3 = 0 := by
  have hinj₀ := normalizedChainDifferential_three_two_injective (k := k) K hK hconn o c₀
  let _ := o.vertexOrder
  let X := SimplicialComplex.orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let R := ModuleCat.of k k
  let C := X.normalizedChainComplex R
  let _ : FiniteDimensional k (C.X 3) :=
    DifferentialGeometry.SSet.finiteDimensional_normalizedChainComplex_X X R 3
  let _ : FiniteDimensional k (C.sc' 4 3 2).X₂ := by
    change FiniteDimensional k (C.X 3)
    infer_instance
  have hinj : Function.Injective (C.d 3 2).hom := hinj₀
  have hker : Module.finrank k (LinearMap.ker (C.d 3 2).hom) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  have hrank := DifferentialGeometry.ShortComplex.finrank_ker_eq_homology_add_range
    (C.sc' 4 3 2)
  change Module.finrank k (LinearMap.ker (C.d 3 2).hom) =
    Module.finrank k (C.sc' 4 3 2).homology +
      Module.finrank k (LinearMap.range (C.d 4 3).hom) at hrank
  have hsc := (CategoryTheory.ShortComplex.homologyMapIso
    (C.isoSc' 4 3 2 (by simp) (by simp))).toLinearEquiv.finrank_eq
  change Module.finrank k (C.homology 3) =
    Module.finrank k (C.sc' 4 3 2).homology at hsc
  have hCzero : Module.finrank k (C.homology 3) = 0 := by
    rw [hker, ← hsc] at hrank
    omega
  have hnorm := (isoOfQuasiIsoAt (X.toNormalizedChainComplex R) 3).toLinearEquiv.finrank_eq
  change Module.finrank k ((X.chainComplex R).homology 3) =
    Module.finrank k (C.homology 3) at hnorm
  have hreal := (DifferentialGeometry.SSet.realizationHomologyIso R X 3).toLinearEquiv.finrank_eq
  let F := (singularHomologyFunctor (ModuleCat k) 3).obj R
  let e : _root_.SSet.toTop.obj X ≅ TopCat.of K.space :=
    TopCat.isoOfHomeo (by simpa [X] using
      SimplicialComplex.geometricRealizationHomeomorphism K)
  have hhomeo := (F.mapIso e).toLinearEquiv.finrank_eq
  change Module.finrank k (((singularHomologyFunctor (ModuleCat k) 3).obj R).obj
    (TopCat.of K.space)) = 0
  calc
    Module.finrank k (((singularHomologyFunctor (ModuleCat k) 3).obj R).obj
        (TopCat.of K.space)) =
        Module.finrank k (((singularHomologyFunctor (ModuleCat k) 3).obj R).obj
          (_root_.SSet.toTop.obj X)) := by simpa [F, X] using hhomeo.symm
    _ = Module.finrank k ((X.chainComplex R).homology 3) := hreal.symm
    _ = Module.finrank k (C.homology 3) := hnorm
    _ = 0 := hCzero

open Classical in
theorem eulerChar_eq_one_sub_bettiNumber_one_add_bettiNumber_two_of_coherentOrientation
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space) :
    eulerChar K = 1 - (Homology.bettiNumber k (TopCat.of K.space) 1 : ℤ) +
      (Homology.bettiNumber k (TopCat.of K.space) 2 : ℤ) := by
  have hb₀ := bettiNumber_zero_of_isConnected K k hconn
  have hb₃ := bettiNumber_three_eq_zero_of_coherentOrientation (k := k) K hK hconn o c₀
  rw [eulerChar_eq_sum_bettiNumber K k 3 (fun s hs => hK.card_le K hs)]
  norm_num [Finset.sum_range_succ, hb₀, hb₃]
  ring

open Classical in
theorem eulerChar_eq_one_sub_bettiOne_add_bettiTwo_of_coherentOrientation
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (o : CoherentOrientation 3 K)
    (c₀ : ConnectedComponents (boundaryComplex 3 K).space) :
    eulerChar K = 1 - (Homology.bettiOne K.space : ℤ) +
      (Homology.bettiNumber ℚ (TopCat.of K.space) 2 : ℤ) := by
  simpa only [Homology.bettiOne] using
    eulerChar_eq_one_sub_bettiNumber_one_add_bettiNumber_two_of_coherentOrientation
      (k := ℚ) K hK hconn o c₀

end DifferentialGeometry.Topology.PiecewiseLinear
end
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryHomology.lean ======
