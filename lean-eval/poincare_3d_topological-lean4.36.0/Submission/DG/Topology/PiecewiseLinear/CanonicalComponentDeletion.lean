-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CanonicalClosedWindowReduction.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalAnnularWindow.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceComponentRemoval.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalComponentDeletion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CanonicalClosedComponentDeletion
import Submission.DG.Topology.PiecewiseLinear.CanonicalWindowComponentClassification
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceState
import Submission.DG.Topology.PiecewiseLinear.CircleCappingComponentInvariants
import Submission.DG.Topology.PiecewiseLinear.SurfaceTraceMonotonicity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalClosedWindowReduction.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure IsCanonicalClosedWindowReduction [DecidableEq E3]
    (X Y : ℤ → Geometry.SimplicialComplex ℝ E3) (S' T : ℤ → Set E3)
    (I : Set E3) (P' a b : E3) (rows : Finset ℤ) (F : Set E3) : Prop where
  source : IsCanonicalSurface X S' T I P' a b
  target : IsCanonicalSurface Y S' T I P' a b
  embeddings : ∀ i, HasEssentialBoundaryPLEmbeddings (Y i) (T (2 * i + 1))
  closedFree : ∀ i ∈ rows, ∀ c : ConnectedComponents (Y i).space,
    (boundaryComplex 2 (connectedComponentComplex (Y i) c)).space ≠ ∅
  steps : Relation.ReflTransGen (fun U V =>
    IsCanonicalSurface U S' T I P' a b ∧ IsCanonicalSurface V S' T I P' a b ∧
      ∃ i ∈ rows, ∃ c : ConnectedComponents (U i).space,
        (boundaryComplex 2 (connectedComponentComplex (U i) c)).space = ∅ ∧
        IsCanonicalClosedDeletion i U V ∧
        IsTypeOneDeletion I {a} {b} (connectedComponentComplex (U i) c).space
          (towerSurface T (fun j => (V j).space) P')
          (towerSurface T (fun j => (U j).space) P')
          (towerSurface T (fun j => (V j).space) P') F) X Y
  pieceSubset : ∀ i, (Y i).space ⊆ (X i).space
  unchanged : ∀ i, i ∉ rows → Y i = X i
  boundary : ∀ i, (boundaryComplex 2 (Y i)).space = (boundaryComplex 2 (X i)).space
  evenTrace : ∀ i k, (Y i).space ∩ T (2 * k) = (X i).space ∩ T (2 * k)
  nullRankEq : ∀ window, windowNullRank Y T window = windowNullRank X T window
  componentEmbedding : ∀ i,
    ∃ e : ConnectedComponents (Y i).space ↪ ConnectedComponents (X i).space,
      ∀ c, (connectedComponentComplex (Y i) c).space =
        (connectedComponentComplex (X i) (e c)).space
  fixedSet : towerSurface T (fun i => (Y i).space) P' ∩ F =
    towerSurface T (fun i => (X i).space) P' ∩ F
  rankLE : windowComponentRank Y rows ≤ windowComponentRank X rows

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}

open Classical in
theorem IsCanonicalSurface.exists_window_closed_reduction [d : DecidableEq E3]
    (ht : IsTube K N C D Dbd h N')
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (havoid : ∀ i : ℤ, Disjoint (φ '' S i) ({h u, h v} : Set E3))
    {X : ℤ → Geometry.SimplicialComplex ℝ E3}
    (hX : IsCanonicalSurface X (fun i => φ '' S i) T''
      (interior (h '' C u ∪ h '' C v)) P' (h u) (h v))
    (hmodel : ∀ i, HasEssentialBoundaryPLEmbeddings (X i) (T'' (2 * i + 1)))
    (rows : Finset ℤ) {F : Set E3}
    (hF : ∀ i ∈ rows, Disjoint F ((X i).space \ (boundaryComplex 2 (X i)).space)) :
    ∃ Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalClosedWindowReduction X Y (fun i => φ '' S i) T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) rows F := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  induction hn : windowComponentRank X rows using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases hdone : ∀ i ∈ rows, ∀ c : ConnectedComponents (X i).space,
        (boundaryComplex 2 (connectedComponentComplex (X i) c)).space ≠ ∅
    · exact ⟨X,
        { source := hX
          target := hX
          embeddings := hmodel
          closedFree := hdone
          steps := Relation.ReflTransGen.refl
          pieceSubset := fun _ => Subset.rfl
          unchanged := fun _ _ => rfl
          boundary := fun _ => rfl
          evenTrace := fun _ _ => rfl
          nullRankEq := fun _ => rfl
          componentEmbedding := fun _ => ⟨Function.Embedding.refl _, fun _ => rfl⟩
          fixedSet := rfl
          rankLE := le_rfl }⟩
    · push Not at hdone
      obtain ⟨i, hi, c, hclosed⟩ := hdone
      have hsub : (connectedComponentComplex (X i) c).space ⊆
          (X i).space \ (boundaryComplex 2 (X i)).space := by
        intro x hx
        refine ⟨(iUnion_connectedComponentComplex_space (X i)).subset
          (mem_iUnion.mpr ⟨c, hx⟩), ?_⟩
        intro hxB
        have hxC := (boundaryComplex_space_connectedComponentComplex 2 (X i) c).symm.subset
          ⟨hxB, hx⟩
        exact notMem_empty x (hclosed ▸ hxC)
      obtain ⟨X₁, hX₁, hstep, hdel⟩ :=
        IsCanonicalSurface.exists_closed_component_deletion_step ht hu hv huv he htw havoid
          hX i c hclosed ((hF i hi).mono_right hsub)
      have hmodel₁ := hstep.preserves_subsurface_embeddings hX hX₁ hmodel
      have hF₁ : ∀ j ∈ rows, Disjoint F ((X₁ j).space \ (boundaryComplex 2 (X₁ j)).space) := by
        intro j hj
        apply (hF j hj).mono_right
        rw [hstep.boundary_eq htw hX hX₁ j]
        exact sdiff_subset_sdiff (hstep.space_subset j) Subset.rfl
      have hlt : windowComponentRank X₁ rows < n := hn ▸ hstep.windowComponentRank_lt hi
      obtain ⟨Y, hred⟩ := ih (windowComponentRank X₁ rows) hlt hX₁ hmodel₁ hF₁ rfl
      have hfix : towerSurface T'' (fun j => (X₁ j).space) P' ∩ F =
          towerSurface T'' (fun j => (X j).space) P' ∩ F := by
        obtain ⟨-, -, -, -, -, -, -, hfix⟩ := hdel
        exact hfix
      refine ⟨Y,
        { source := hX
          target := hred.target
          embeddings := hred.embeddings
          closedFree := hred.closedFree
          steps := ?_
          pieceSubset := fun j => (hred.pieceSubset j).trans (hstep.space_subset j)
          unchanged := ?_
          boundary := fun j => (hred.boundary j).trans (hstep.boundary_eq htw hX hX₁ j)
          evenTrace := fun j k => (hred.evenTrace j k).trans (hstep.inter_even_eq htw hX j k)
          nullRankEq := fun window => (hred.nullRankEq window).trans
            (hstep.windowNullRank_eq htw hX window)
          componentEmbedding := ?_
          fixedSet := hred.fixedSet.trans hfix
          rankLE := hred.rankLE.trans (hstep.windowComponentRank_lt hi).le }⟩
      · apply Relation.ReflTransGen.trans ?_ hred.steps
        exact Relation.ReflTransGen.single ⟨hX, hX₁, i, hi, c, hclosed, hstep, hdel⟩
      · intro j hj
        exact (hred.unchanged j hj).trans (hstep.unchanged j (fun hji => hj (hji.symm ▸ hi)))
      · intro j
        obtain ⟨e₁, he₁⟩ := hstep.exists_component_embedding j
        obtain ⟨e₂, he₂⟩ := hred.componentEmbedding j
        exact ⟨e₂.trans e₁, fun c => (he₂ c).trans (he₁ (e₂ c))⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalClosedWindowReduction.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalAnnularWindow.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure IsCanonicalAnnularWindow [DecidableEq E3]
    (Y : ℤ → Geometry.SimplicialComplex ℝ E3) (S' S'' T'' : ℤ → Set E3)
    (I : Set E3) (P' a b : E3) (rows : Finset ℤ) : Prop where
  surface : IsCanonicalSurface Y S' T'' I P' a b
  embeddings : ∀ i, HasEssentialBoundaryPLEmbeddings (Y i) (T'' (2 * i + 1))
  nullRank : windowNullRank Y T'' (towerWindowSeams rows) = 0
  generators : ∀ i ∈ towerWindowSeams rows,
    ∀ G ∈ traceCircles ((Y (i - 1)).space ∪ (Y i).space) (T'' (2 * i)),
      ∀ hsub : G ⊆ S'' (2 * i), ∀ x : G,
        Function.Surjective (FundamentalGroup.map
          (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, S'' (2 * i))) x)
  components : ∀ i ∈ rows, ∀ c : ConnectedComponents (Y i).space,
    ∃ J₀ J₁ : Set E3, IsPLAnnulusWithEnds (connectedComponentComplex (Y i) c).space J₀ J₁ ∧
      Disjoint J₀ J₁ ∧
      (J₀ ∈ traceCircles (connectedComponentComplex (Y i) c).space (T'' (2 * i)) ∨
        J₀ ∈ traceCircles (connectedComponentComplex (Y i) c).space (T'' (2 * (i + 1)))) ∧
      (J₁ ∈ traceCircles (connectedComponentComplex (Y i) c).space (T'' (2 * i)) ∨
        J₁ ∈ traceCircles (connectedComponentComplex (Y i) c).space (T'' (2 * (i + 1)))) ∧
      ¬ boundsDiskIn J₀ (T'' (2 * i + 1)) ∧ ¬ boundsDiskIn J₁ (T'' (2 * i + 1))

theorem IsCanonicalWindowClassification.disjoint_row_interiors [DecidableEq E3]
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {S' S'' T'' : ℤ → Set E3}
    {I F : Set E3} {P' a b : E3} {rows : Finset ℤ}
    (hclass : IsCanonicalWindowClassification X Y S' S'' T'' I P' a b rows F)
    (hFO : ∀ k ∈ towerWindowSeams rows, Disjoint F (interior (S' (2 * k))))
    (hF : ∀ i ∈ rows, Disjoint F ((X i).space \ (boundaryComplex 2 (X i)).space)) :
    ∀ i ∈ rows, Disjoint F ((Y i).space \ (boundaryComplex 2 (Y i)).space) := by
  have hsupport : Disjoint F (towerWindowSupport S' (towerWindowSeams rows)) := by
    apply disjoint_left.mpr
    intro x hxF hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    exact disjoint_left.mp (hFO k hk) hxF hxk
  intro i hi
  apply disjoint_left.mpr
  intro x hxF hxY
  have hout : x ∉ towerWindowSupport S' (towerWindowSeams rows) :=
    disjoint_left.mp hsupport hxF
  have hxX : x ∈ (X i).space := ((hclass.outside i).subset ⟨hxY.1, hout⟩).1
  apply disjoint_left.mp (hF i hi) hxF
  refine ⟨hxX, ?_⟩
  intro hxB
  have hxt := ((hclass.source.boundary i).subset hxB).2
  exact hxY.2 ((hclass.target.boundary i).symm.subset ⟨hxY.1, hxt⟩)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}

open Classical in
theorem IsCanonicalWindowClassification.exists_annular_window [d : DecidableEq E3]
    (ht : IsTube K N C D Dbd h N')
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (havoid : ∀ i : ℤ, Disjoint (φ '' S i) ({h u, h v} : Set E3))
    {X₀ X : ℤ → Geometry.SimplicialComplex ℝ E3} {rows : Finset ℤ} {F : Set E3}
    (hclass : IsCanonicalWindowClassification X₀ X (fun i => φ '' S i) S'' T''
      (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) rows F)
    (hF : ∀ i ∈ rows, Disjoint F ((X i).space \ (boundaryComplex 2 (X i)).space)) :
    ∃ Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalClosedWindowReduction X Y (fun i => φ '' S i) T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) rows F ∧
      IsCanonicalAnnularWindow Y (fun i => φ '' S i) S'' T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) rows := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  obtain ⟨Y, hred⟩ := IsCanonicalSurface.exists_window_closed_reduction ht hu hv huv he htw
    havoid hclass.target hclass.embeddings rows hF
  refine ⟨Y, hred,
    { surface := hred.target
      embeddings := hred.embeddings
      nullRank := (hred.nullRankEq (towerWindowSeams rows)).trans hclass.nullRank
      generators := ?_
      components := ?_ }⟩
  · intro i hi G hG
    have htrace : traceCircles ((Y (i - 1)).space ∪ (Y i).space) (T'' (2 * i)) =
        traceCircles ((X (i - 1)).space ∪ (X i).space) (T'' (2 * i)) := by
      apply traceCircles_eq_of_inter_eq
      rw [union_inter_distrib_right, union_inter_distrib_right,
        hred.evenTrace (i - 1) i, hred.evenTrace i i]
    exact hclass.generators i hi G (htrace.subset hG)
  · intro i hi c
    let _ : Finite (X i).faces := (hclass.target.finiteFaces i).to_subtype
    let _ : Finite (Y i).faces := (hred.target.finiteFaces i).to_subtype
    let _ (q : ConnectedComponents (X i).space) :
        Finite (connectedComponentComplex (X i) q).faces :=
      (connectedComponentComplex_faces_finite (X i) q).to_subtype
    let _ (q : ConnectedComponents (Y i).space) :
        Finite (connectedComponentComplex (Y i) q).faces :=
      (connectedComponentComplex_faces_finite (Y i) q).to_subtype
    obtain ⟨e, heq⟩ := hred.componentEmbedding i
    have hf : IsPLHomeomorphOn (id : E3 → E3) (connectedComponentComplex (X i) (e c)).space
        (connectedComponentComplex (Y i) c).space := by
      rw [heq c]
      exact (isPolyhedron_space (connectedComponentComplex (X i) (e c))).isPLHomeomorphOn_id
    have hbd : (boundaryComplex 2 (connectedComponentComplex (Y i) c)).space =
        (boundaryComplex 2 (connectedComponentComplex (X i) (e c))).space := by
      simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn
        (connectedComponentComplex (X i) (e c)) (connectedComponentComplex (Y i) c)
        ((hclass.target.manifold i).connectedComponentComplex (e c)) hf
    rcases hclass.components i hi (e c) with hempty | hann
    · exact (hred.closedFree i hi c (hbd.trans hempty)).elim
    · simpa only [heq c] using hann

open Classical in
theorem IsCanonicalTower.exists_initial_annular_window [DecidableEq E3]
    (ht : IsTube K N C D Dbd h N')
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (havoid : ∀ i : ℤ, Disjoint (φ '' S i) ({h u, h v} : Set E3))
    (hcl : IsClosed (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹'
      initialSurface S'' T'' P'))
    (hsep : Separates (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹'
        initialSurface S'' T'' P')
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h u})
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h v}))
    (h303 : Moise303) (h286 : Moise286) (h314 : Moise314)
    (rows : Finset ℤ) {F : Set E3}
    (hFO : ∀ i ∈ towerWindowSeams rows, Disjoint F (interior (φ '' S (2 * i))))
    (hF : ∀ i ∈ rows, Disjoint F
      (canonicalOddPiece S'' T'' i \ (T'' (2 * i) ∪ T'' (2 * (i + 1))))) :
    ∃ X₀ X Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      (∀ i, (X₀ i).space = canonicalOddPiece S'' T'' i) ∧
      towerSurface T'' (fun i => (X₀ i).space) P' = initialSurface S'' T'' P' ∧
      IsCanonicalWindowClassification X₀ X (fun i => φ '' S i) S'' T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) rows F ∧
      IsCanonicalClosedWindowReduction X Y (fun i => φ '' S i) T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) rows F ∧
      IsCanonicalAnnularWindow Y (fun i => φ '' S i) S'' T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) rows ∧
      towerSurface T'' (fun i => (Y i).space) P' ∩ F = initialSurface S'' T'' P' ∩ F := by
  obtain ⟨X₀, X, hspace, hinit, hclass⟩ :=
    IsCanonicalTower.exists_initial_window_component_classification ht hu hv huv he htw havoid
      hcl hsep h303 h286 h314 rows hFO
  have hF₀ : ∀ i ∈ rows, Disjoint F ((X₀ i).space \ (boundaryComplex 2 (X₀ i)).space) := by
    intro i hi
    apply (hF i hi).mono_right
    intro x hx
    refine ⟨(hspace i).subset hx.1, ?_⟩
    intro hxt
    exact hx.2 ((hclass.source.boundary i).symm.subset ⟨hx.1, hxt⟩)
  obtain ⟨Y, hred, hann⟩ := hclass.exists_annular_window ht hu hv huv he htw havoid
    (hclass.disjoint_row_interiors hFO hF₀)
  refine ⟨X₀, X, Y, hspace, hinit, hclass, hred, hann, ?_⟩
  rw [hred.fixedSet, hclass.fixedSet, hinit]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalAnnularWindow.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceComponentRemoval.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCanonicalSurface.of_component_complement [DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3} {S' T : ℤ → Set E3}
    {I : Set E3} {P' a b : E3} (hX : IsCanonicalSurface X S' T I P' a b)
    (i : ℤ) (c : ConnectedComponents (X i).space)
    (R : Geometry.SimplicialComplex ℝ E3) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 2 R) (hRo : IsOrientable 2 R)
    (hRspace : R.space = (X i).space \ (connectedComponentComplex (X i) c).space)
    (hRb : (boundaryComplex 2 R).space =
      (boundaryComplex 2 (X i)).space \ (connectedComponentComplex (X i) c).space)
    (hsep : IsSeparatorIn I (towerSurface T (fun j => (Function.update X i R j).space) P')
      {a} {b}) : IsCanonicalSurface (Function.update X i R) S' T I P' a b := by
  classical
  let _ : Finite (X i).faces := (hX.finiteFaces i).to_subtype
  let _ : Finite (connectedComponentComplex (X i) c).faces :=
    (connectedComponentComplex_faces_finite (X i) c).to_subtype
  let Y := Function.update X i R
  let Z := (connectedComponentComplex (X i) c).space
  have hZX : Z ⊆ (X i).space :=
    (subset_iUnion (fun q => (connectedComponentComplex (X i) q).space) c).trans
      (iUnion_connectedComponentComplex_space (X i)).subset
  have hcover : R.space ∪ Z = (X i).space := by
    rw [hRspace]
    exact sdiff_union_of_subset hZX
  have hdis : Disjoint R.space Z := by
    rw [hRspace]
    exact disjoint_sdiff_left
  have htrace (V : Set E3) (hk : HasFiniteCollaredTrace (X i).space V) :
      HasFiniteCollaredTrace R.space V :=
    (hcover.symm ▸ hk).of_disjoint_union_left (isPolyhedron_space R)
      (isPolyhedron_space (connectedComponentComplex (X i) c)).isClosed hdis
  have htraceSub (V : Set E3) (hk : HasFiniteCollaredTrace (X i).space V) :
      traceCircles R.space V ⊆ traceCircles (X i).space V :=
    traceCircles_subset_of_inter_subset hk.traceCover
      (inter_subset_inter_left V (hRspace.subset.trans sdiff_subset))
  have hbasic : ∀ j, ∃ hf : (Y j).faces.Finite,
      IsCombinatorialManifoldWithBoundary 2 (Y j) ∧
        letI := hf.to_subtype; IsOrientable 2 (Y j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Y, Function.update_self]
      exact ⟨Set.toFinite _, hR, hRo⟩
    · simp only [Y, Function.update_of_ne hji]
      exact ⟨hX.finiteFaces j, hX.manifold j, hX.orientable j⟩
  have hsub : ∀ j, (Y j).space ⊆ (X j).space := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using hRspace.subset.trans sdiff_subset
    · simpa only [Y, Function.update_of_ne hji] using
        (Subset.rfl : (X j).space ⊆ (X j).space)
  have hboundary : (boundaryComplex 2 R).space =
      R.space ∩ (T (2 * i) ∪ T (2 * (i + 1))) := by
    rw [hRb, hRspace, hX.boundary i]
    ext x
    exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩,
      fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
  refine
    { finiteFaces := fun j => (hbasic j).choose
      manifold := fun j => (hbasic j).choose_spec.1
      orientable := fun j => (hbasic j).choose_spec.2
      interiorCarrier := fun j => (hsub j).trans (hX.interiorCarrier j)
      piecesDisjoint := fun j k hjk => (hX.piecesDisjoint hjk).mono (hsub j) (hsub k)
      boundary := ?_
      lowerTrace := ?_
      upperTrace := ?_
      lowerOrigin := ?_
      upperOrigin := ?_
      centerNotMem := fun j hx => hX.centerNotMem j (hsub j hx)
      subsetInterior := ?_
      separator := hsep }
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using hboundary
    · simpa only [Y, Function.update_of_ne hji] using hX.boundary j
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using htrace (T (2 * i)) (hX.lowerTrace i)
    · simpa only [Y, Function.update_of_ne hji] using hX.lowerTrace j
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using htrace (T (2 * (i + 1))) (hX.upperTrace i)
    · simpa only [Y, Function.update_of_ne hji] using hX.upperTrace j
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using
        (htraceSub (T (2 * i)) (hX.lowerTrace i)).trans (hX.lowerOrigin i)
    · simpa only [Y, Function.update_of_ne hji] using hX.lowerOrigin j
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using
        (htraceSub (T (2 * (i + 1))) (hX.upperTrace i)).trans (hX.upperOrigin i)
    · simpa only [Y, Function.update_of_ne hji] using hX.upperOrigin j
  · intro x hx
    apply hX.subsetInterior
    rcases hx with hx | hxP
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact Or.inl (mem_iUnion.mpr ⟨j, hj.imp id (fun hy => hsub j hy)⟩)
    · exact Or.inr hxP

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceComponentRemoval.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalComponentDeletion.lean ======
section


open Set
open scoped BigOperators

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure IsCanonicalComponentDeletion (i : ℤ)
    (X Y : ℤ → Geometry.SimplicialComplex ℝ E3)
    (c : ConnectedComponents (X i).space) : Prop where
  unchanged : ∀ j, j ≠ i → Y j = X j
  space : (Y i).space = (X i).space \ (connectedComponentComplex (X i) c).space
  retained : ∃ e : {q : ConnectedComponents (X i).space // q ≠ c} ≃
      ConnectedComponents (Y i).space,
    ∀ q, (connectedComponentComplex (Y i) (e q)).space =
      (connectedComponentComplex (X i) q).space
  componentCount : Nat.card (ConnectedComponents (Y i).space) + 1 =
    Nat.card (ConnectedComponents (X i).space)

variable {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {i : ℤ}
  {c : ConnectedComponents (X i).space}

theorem IsCanonicalComponentDeletion.space_subset
    (h : IsCanonicalComponentDeletion i X Y c) (j : ℤ) : (Y j).space ⊆ (X j).space := by
  classical
  by_cases hji : j = i
  · subst j
    exact h.space.subset.trans sdiff_subset
  · rw [h.unchanged j hji]

theorem IsCanonicalComponentDeletion.windowComponentRank_lt
    (h : IsCanonicalComponentDeletion i X Y c) {rows : Finset ℤ} (hi : i ∈ rows) :
    windowComponentRank Y rows < windowComponentRank X rows := by
  classical
  have hlt : Nat.card (ConnectedComponents (Y i).space) <
      Nat.card (ConnectedComponents (X i).space) := by
    have hc := h.componentCount
    omega
  unfold windowComponentRank
  apply Finset.sum_lt_sum ?_ ⟨i, hi, hlt⟩
  intro j _
  by_cases hji : j = i
  · exact hji ▸ hlt.le
  · exact (congrArg (fun Q : Geometry.SimplicialComplex ℝ E3 =>
      Nat.card (ConnectedComponents Q.space)) (h.unchanged j hji)).le

theorem IsCanonicalComponentDeletion.exists_component_embedding
    (h : IsCanonicalComponentDeletion i X Y c) (j : ℤ) :
    ∃ e : ConnectedComponents (Y j).space ↪ ConnectedComponents (X j).space,
      ∀ q, (connectedComponentComplex (Y j) q).space =
        (connectedComponentComplex (X j) (e q)).space := by
  classical
  by_cases hji : j = i
  · subst j
    obtain ⟨e, he⟩ := h.retained
    refine ⟨⟨fun q => (e.symm q).val, ?_⟩, ?_⟩
    · intro q r hqr
      exact e.symm.injective (Subtype.ext hqr)
    · intro q
      change (connectedComponentComplex (Y i) q).space =
        (connectedComponentComplex (X i) (e.symm q).val).space
      simpa only [e.apply_symm_apply] using he (e.symm q)
  · rw [h.unchanged j hji]
    exact ⟨Function.Embedding.refl _, fun _ => rfl⟩

variable [DecidableEq E3] {S' S'' T'' : ℤ → Set E3} {I : Set E3} {P' a b : E3}

theorem IsCanonicalComponentDeletion.boundary_eq_sdiff
    (h : IsCanonicalComponentDeletion i X Y c)
    (hX : IsCanonicalSurface X S' T'' I P' a b)
    (hY : IsCanonicalSurface Y S' T'' I P' a b) :
    (boundaryComplex 2 (Y i)).space =
      (boundaryComplex 2 (X i)).space \ (connectedComponentComplex (X i) c).space := by
  rw [hY.boundary i, h.space, hX.boundary i]
  ext x
  exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩,
    fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩

theorem IsCanonicalComponentDeletion.adjacent_trace_subset
    (h : IsCanonicalComponentDeletion i X Y c)
    (hX : IsCanonicalSurface X S' T'' I P' a b) (k : ℤ) :
    traceCircles ((Y (k - 1)).space ∪ (Y k).space) (T'' (2 * k)) ⊆
      traceCircles ((X (k - 1)).space ∪ (X k).space) (T'' (2 * k)) :=
  traceCircles_subset_of_inter_subset (hX.adjacentTrace k).traceCover
    (inter_subset_inter_left _ (union_subset_union (h.space_subset _) (h.space_subset _)))

theorem IsCanonicalComponentDeletion.windowNullRank_le
    (h : IsCanonicalComponentDeletion i X Y c)
    (hX : IsCanonicalSurface X S' T'' I P' a b) (window : Finset ℤ) :
    windowNullRank Y T'' window ≤ windowNullRank X T'' window := by
  unfold windowNullRank
  exact Finset.sum_le_sum fun k _ =>
    nullTraceCount_le_of_traceCircles_subset (hX.adjacentTrace k).finiteTrace
      (h.adjacent_trace_subset hX k)

theorem IsCanonicalAnnularWindow.of_component_deletion
    {rows : Finset ℤ} (hX : IsCanonicalAnnularWindow X S' S'' T'' I P' a b rows)
    (hd : IsCanonicalComponentDeletion i X Y c)
    (hY : IsCanonicalSurface Y S' T'' I P' a b) :
    IsCanonicalAnnularWindow Y S' S'' T'' I P' a b rows := by
  refine
    { surface := hY
      embeddings := ?_
      nullRank := Nat.eq_zero_of_le_zero ((hd.windowNullRank_le hX.surface _).trans_eq hX.nullRank)
      generators := fun k hk G hG => hX.generators k hk G
        (hd.adjacent_trace_subset hX.surface k hG)
      components := ?_ }
  · intro j
    let _ : Finite (X j).faces := (hX.surface.finiteFaces j).to_subtype
    let _ : Finite (Y j).faces := (hY.finiteFaces j).to_subtype
    obtain ⟨e, he⟩ := hd.exists_component_embedding j
    exact HasEssentialBoundaryPLEmbeddings.of_component_space_eq (X j) (Y j)
      (hX.surface.manifold j) (hX.embeddings j) e he
  · intro j hj q
    obtain ⟨e, he⟩ := hd.exists_component_embedding j
    simpa only [he q] using hX.components j hj (e q)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T : ℤ → Set E3}
  {Dimg Dbdimg W : Set E3}

theorem IsCanonicalComponentDeletion.towerSurface_eq_sdiff_interior
    (hd : IsCanonicalComponentDeletion i X Y c)
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') :
    towerSurface T'' (fun j => (Y j).space) P' =
      towerSurface T'' (fun j => (X j).space) P' \
        ((connectedComponentComplex (X i) c).space \
          (boundaryComplex 2 (connectedComponentComplex (X i) c)).space) := by
  have hCX : (connectedComponentComplex (X i) c).space ⊆ (X i).space :=
    (subset_iUnion (fun q => (connectedComponentComplex (X i) q).space) c).trans
      (iUnion_connectedComponentComplex_space (X i)).subset
  have hbd := boundaryComplex_space_connectedComponentComplex 2 (X i) c
  have htorus (k : ℤ) {x : E3} (hx : x ∈ T'' (2 * k)) :
      x ∉ (connectedComponentComplex (X i) c).space \
        (boundaryComplex 2 (connectedComponentComplex (X i) c)).space := by
    rintro ⟨hxC, hxB⟩
    exact hxB (hbd.symm.subset ⟨hX.inter_even_subset_boundary htw i k ⟨hCX hxC, hx⟩, hxC⟩)
  ext x
  constructor
  · rintro (hx | hxP)
    · obtain ⟨j, hxT | hxY⟩ := mem_iUnion.mp hx
      · exact ⟨Or.inl (mem_iUnion.mpr ⟨j, Or.inl hxT⟩), htorus j hxT⟩
      · refine ⟨Or.inl (mem_iUnion.mpr ⟨j, Or.inr (hd.space_subset j hxY)⟩), ?_⟩
        rintro ⟨hxC, -⟩
        by_cases hji : j = i
        · subst j
          exact (hd.space.subset hxY).2 hxC
        · exact disjoint_left.mp (hX.piecesDisjoint hji) (hd.space_subset j hxY) (hCX hxC)
    · refine ⟨Or.inr hxP, ?_⟩
      rintro ⟨hxC, -⟩
      exact hX.centerNotMem i (hxP ▸ hCX hxC)
  · rintro ⟨hx | hxP, hxnot⟩
    · obtain ⟨j, hxT | hxX⟩ := mem_iUnion.mp hx
      · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inl hxT⟩)
      · by_cases hji : j = i
        · subst j
          by_cases hxC : x ∈ (connectedComponentComplex (X i) c).space
          · have hxB : x ∈ (boundaryComplex 2 (X i)).space :=
              (hbd.subset (by by_contra h; exact hxnot ⟨hxC, h⟩)).1
            rcases ((hX.boundary i).subset hxB).2 with hxlo | hxhi
            · exact Or.inl (mem_iUnion.mpr ⟨i, Or.inl hxlo⟩)
            · exact Or.inl (mem_iUnion.mpr ⟨i + 1, Or.inl hxhi⟩)
          · exact Or.inl (mem_iUnion.mpr ⟨i, Or.inr (hd.space.symm.subset ⟨hxX, hxC⟩)⟩)
        · apply Or.inl
          refine mem_iUnion.mpr ⟨j, Or.inr ?_⟩
          simpa only [hd.unchanged j hji] using hxX
    · exact Or.inr hxP

theorem IsCanonicalComponentDeletion.towerSurface_inter_eq
    (hd : IsCanonicalComponentDeletion i X Y c)
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {F : Set E3} (hF : Disjoint F ((connectedComponentComplex (X i) c).space \
      (boundaryComplex 2 (connectedComponentComplex (X i) c)).space)) :
    towerSurface T'' (fun j => (Y j).space) P' ∩ F =
      towerSurface T'' (fun j => (X j).space) P' ∩ F := by
  rw [hd.towerSurface_eq_sdiff_interior hX htw]
  ext x
  exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
    fun hx => ⟨⟨hx.1, disjoint_left.mp hF hx.2⟩, hx.2⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalComponentDeletion.lean ======
