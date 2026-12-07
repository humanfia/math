-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceNullNormalization.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceSubsurface.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceAnnularComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalWindowComponentClassification.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceSplit
import Submission.DG.Topology.PiecewiseLinear.ComponentSubsurfaceEmbedding
import Submission.DG.Topology.PiecewiseLinear.CanonicalComponentSeamDisks
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceEssentialSeams

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceNullNormalization.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def towerWindowSupport (S' : ℤ → Set E3) (window : Finset ℤ) : Set E3 :=
  ⋃ i ∈ window, interior (S' (2 * i))

theorem IsCanonicalNullSplit.outside_window {S' T : ℤ → Set E3} {i : ℤ}
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} (hstep : IsCanonicalNullSplit S' T i X Y)
    {window : Finset ℤ} (hi : i ∈ window) (j : ℤ) :
    (Y j).space \ towerWindowSupport S' window = (X j).space \ towerWindowSupport S' window := by
  have hsub : interior (S' (2 * i)) ⊆ towerWindowSupport S' window :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  ext x
  exact ⟨fun hx => ⟨((hstep.outside j).subset ⟨hx.1, fun hO => hx.2 (hsub hO)⟩).1, hx.2⟩,
    fun hx => ⟨((hstep.outside j).symm.subset ⟨hx.1, fun hO => hx.2 (hsub hO)⟩).1, hx.2⟩⟩

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}

open Classical in
theorem IsCanonicalSurface.exists_window_null_normalization [DecidableEq E3]
    (ht : IsTube K N C D Dbd h N')
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (havoid : ∀ k : ℤ, Disjoint (φ '' S k) ({h u, h v} : Set E3)) (h303 : Moise303)
    {X : ℤ → Geometry.SimplicialComplex ℝ E3}
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T''
      (interior (h '' C u ∪ h '' C v)) P' (h u) (h v))
    (window : Finset ℤ) {F : Set E3}
    (hFO : ∀ i ∈ window, Disjoint F (interior (φ '' S (2 * i)))) :
    ∃ Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalSurface Y (fun j => φ '' S j) T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) ∧
      windowNullRank Y T'' window = 0 ∧
      Relation.ReflTransGen (fun U V =>
        IsCanonicalSurface U (fun j => φ '' S j) T''
          (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) ∧
        IsCanonicalSurface V (fun j => φ '' S j) T''
          (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) ∧
        ∃ i ∈ window, IsCanonicalNullSplit (fun j => φ '' S j) T'' i U V) X Y ∧
      (∀ j, (Y j).space \ towerWindowSupport (fun k => φ '' S k) window =
        (X j).space \ towerWindowSupport (fun k => φ '' S k) window) ∧
      towerSurface T'' (fun j => (Y j).space) P' ∩ F =
        towerSurface T'' (fun j => (X j).space) P' ∩ F := by
  induction hn : windowNullRank X T'' window using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases hz : n = 0
    · exact ⟨X, hX, hn.trans hz, Relation.ReflTransGen.refl, fun _ => rfl, rfl⟩
    · have hpos : 0 < windowNullRank X T'' window := hn ▸ Nat.pos_of_ne_zero hz
      obtain ⟨i, hi, G, hG, hbound⟩ := (hX.windowNullRank_pos_iff window).mp hpos
      obtain ⟨X₁, hX₁, hstep, hprot⟩ :=
        IsCanonicalSurface.exists_null_seam_split ht hu hv huv he htw havoid h303 hX i
          (hFO i hi) ⟨G, hG, hbound⟩
      have hlt : windowNullRank X₁ T'' window < n :=
        hn ▸ IsCanonicalNullSplit.windowNullRank_lt htw hstep hi
      obtain ⟨Y, hY, hzero, hpath, hout, hfix⟩ :=
        ih (windowNullRank X₁ T'' window) hlt hX₁ rfl
      refine ⟨Y, hY, hzero, ?_, fun j => (hout j).trans (hstep.outside_window hi j),
        hfix.trans hprot.2⟩
      apply Relation.ReflTransGen.trans ?_ hpath
      exact Relation.ReflTransGen.single ⟨hX, hX₁, i, hi, hstep⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceNullNormalization.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceSubsurface.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalNullSplit.preserves_subsurface_embeddings [DecidableEq E3]
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {i : ℤ}
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (hY : IsCanonicalSurface Y (fun j => φ '' S j) T'' I P' a b)
    (hstep : IsCanonicalNullSplit (fun j => φ '' S j) T'' i X Y)
    (hmodel : ∀ j, HasEssentialBoundaryPLEmbeddings (X j) (T'' (2 * j + 1))) :
    ∀ j, HasEssentialBoundaryPLEmbeddings (Y j) (T'' (2 * j + 1)) := by
  let _ (j : ℤ) : Finite (X j).faces := (hX.finiteFaces j).to_subtype
  let _ (j : ℤ) : Finite (Y j).faces := (hY.finiteFaces j).to_subtype
  have hBleft : (boundaryComplex 2 (X (i - 1))).space =
      (X (i - 1)).space ∩ (T'' (2 * (i - 1)) ∪ T'' (2 * i)) := by
    simpa only [sub_add_cancel] using hX.boundary (i - 1)
  intro j
  by_cases hj : j = i - 1
  · subst j
    rcases hstep.capping with ⟨hcap, f, hf, hfix⟩ | ⟨⟨f, hf, hfix⟩, hcap⟩
    · apply HasEssentialBoundaryPLEmbeddings.of_circle_capping (X (i - 1)) (Y (i - 1))
        (hX.manifold _) (hY.manifold _) (htw.boundary_isPLTorus _) (hmodel (i - 1))
        (by rw [hBleft]; exact hcap)
      intro c G hG hnull
      have hiff : boundsDiskIn G (T'' (2 * i)) ↔
          boundsDiskIn G (T'' (2 * (i - 1) + 1)) := by
        simpa only [sub_add_cancel] using hX.upper_component_boundsDiskIn_iff htw h314 (i - 1) c
          (by simpa only [sub_add_cancel] using hG)
      exact hiff.mp hnull
    · exact HasEssentialBoundaryPLEmbeddings.of_isPLHomeomorphOn (X (i - 1)) (Y (i - 1))
        (hX.manifold _) (hmodel (i - 1)) hf (by rw [hBleft]; exact hfix)
  · by_cases hji : j = i
    · subst j
      rcases hstep.capping with ⟨hcap, f, hf, hfix⟩ | ⟨⟨f, hf, hfix⟩, hcap⟩
      · exact HasEssentialBoundaryPLEmbeddings.of_isPLHomeomorphOn (X i) (Y i)
          (hX.manifold _) (hmodel i) hf (by rw [hX.boundary i]; exact hfix)
      · apply HasEssentialBoundaryPLEmbeddings.of_circle_capping (X i) (Y i)
          (hX.manifold _) (hY.manifold _) (htw.boundary_isPLTorus _) (hmodel i)
          (by rw [hX.boundary i]; exact hcap)
        intro c G hG hnull
        exact (hX.lower_component_boundsDiskIn_iff htw h314 i c hG).mp hnull
    · rw [hstep.unchanged j hj hji]
      exact hmodel j

theorem IsCanonicalTower.subsurface_embeddings_of_null_splits [DecidableEq E3]
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} (window : Finset ℤ)
    (hmodel : ∀ j, HasEssentialBoundaryPLEmbeddings (X j) (T'' (2 * j + 1)))
    (hpath : Relation.ReflTransGen (fun U V =>
      IsCanonicalSurface U (fun j => φ '' S j) T'' I P' a b ∧
      IsCanonicalSurface V (fun j => φ '' S j) T'' I P' a b ∧
      ∃ i ∈ window, IsCanonicalNullSplit (fun j => φ '' S j) T'' i U V) X Y) :
    ∀ j, HasEssentialBoundaryPLEmbeddings (Y j) (T'' (2 * j + 1)) := by
  induction hpath with
  | refl => exact hmodel
  | tail hpath hlast ih =>
    obtain ⟨hU, hV, i, -, hstep⟩ := hlast
    exact hstep.preserves_subsurface_embeddings htw h314 hU hV ih

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceSubsurface.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceAnnularComponents.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalSurface.component_boundary_empty_or_annulus [d : DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3}
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h286 : Moise286) (h314 : Moise314) (i : ℤ)
    (hmodel : HasEssentialBoundaryPLEmbeddings (X i) (T'' (2 * i + 1)))
    (hzero₀ : nullTraceCount ((X (i - 1)).space ∪ (X i).space) (T'' (2 * i)) = 0)
    (hzero₁ : nullTraceCount ((X i).space ∪ (X (i + 1)).space) (T'' (2 * (i + 1))) = 0)
    (c : ConnectedComponents (X i).space) :
    (boundaryComplex 2 (connectedComponentComplex (X i) c)).space = ∅ ∨
      ∃ J₀ J₁ : Set E3, IsPLAnnulusWithEnds (connectedComponentComplex (X i) c).space J₀ J₁ ∧
        Disjoint J₀ J₁ ∧
        (J₀ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * i)) ∨
          J₀ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * (i + 1)))) ∧
        (J₁ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * i)) ∨
          J₁ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * (i + 1)))) ∧
        ¬ boundsDiskIn J₀ (T'' (2 * i + 1)) ∧ ¬ boundsDiskIn J₁ (T'' (2 * i + 1)) := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let _ : Finite (X i).faces := (hX.finiteFaces i).to_subtype
  let L := connectedComponentComplex (X i) c
  let _ : Finite L.faces := (connectedComponentComplex_faces_finite (X i) c).to_subtype
  have hsub : L.space ⊆ (X i).space :=
    (subset_iUnion (fun d => (connectedComponentComplex (X i) d).space) c).trans
      (iUnion_connectedComponentComplex_space (X i)).subset
  have hlo := (hX.lowerTrace i).of_connected_component (X i) c
  have hhi := (hX.upperTrace i).of_connected_component (X i) c
  let Γ := traceCircles L.space (T'' (2 * i)) ∪ traceCircles L.space (T'' (2 * (i + 1)))
  have hfinite : Γ.Finite := hlo.finiteTrace.union hhi.finiteTrace
  have hboundary : (boundaryComplex 2 L).space =
      L.space ∩ (T'' (2 * i) ∪ T'' (2 * (i + 1))) := by
    dsimp only [L]
    rw [boundaryComplex_space_connectedComponentComplex, hX.boundary i]
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hsub hx.1, hx.2⟩, hx.1⟩⟩
  have hcover : (boundaryComplex 2 L).space = ⋃ G ∈ Γ, G := by
    rw [hboundary, inter_union_distrib_left, hlo.traceCover, hhi.traceCover]
    ext x
    simp only [Γ, L, mem_union, mem_iUnion, exists_prop, or_and_right, exists_or]
  have hsphere : ∀ G ∈ Γ, IsPLSphere 1 G := by
    intro G hG
    rcases hG with hG | hG
    · exact traceCircles_isPLSphere hG
    · exact traceCircles_isPLSphere hG
  have hessential : ∀ G ∈ Γ, ¬ boundsDiskIn G (T'' (2 * i + 1)) := by
    intro G hG
    rcases hG with hG | hG
    · have hrow := traceCircles_subset_of_inter_subset (hX.lowerTrace i).traceCover
        (fun _ hx => ⟨hsub hx.1, hx.2⟩) hG
      exact hX.lower_seam_not_boundsDiskIn htw h314 i hzero₀ hrow
    · have hrow := traceCircles_subset_of_inter_subset (hX.upperTrace i).traceCover
        (fun _ hx => ⟨hsub hx.1, hx.2⟩) hG
      exact hX.upper_seam_not_boundsDiskIn htw h314 i hzero₁ hrow
  have hTdis : Disjoint (T'' (2 * i)) (T'' (2 * (i + 1))) :=
    (htw.apart (2 * i) (2 * (i + 1)) (by rw [le_abs]; omega)).mono
      (htw.boundary_subset_outer _) (htw.boundary_subset_outer _)
  have hdis : ∀ G ∈ Γ, ∀ H ∈ Γ, G ≠ H → Disjoint G H := by
    intro G hG H hH hGH
    rcases hG with hG | hG <;> rcases hH with hH | hH
    · exact pairwiseDisjoint_traceCircles _ _ hG hH hGH
    · exact hTdis.mono ((traceCircles_subset hG).trans inter_subset_right)
        ((traceCircles_subset hH).trans inter_subset_right)
    · exact hTdis.symm.mono ((traceCircles_subset hG).trans inter_subset_right)
        ((traceCircles_subset hH).trans inter_subset_right)
    · exact pairwiseDisjoint_traceCircles _ _ hG hH hGH
  by_cases hclosed : (boundaryComplex 2 L).space = ∅
  · exact Or.inl hclosed
  · right
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hclosed
    obtain ⟨H, hH, -⟩ := mem_iUnion₂.mp (hcover.subset hx)
    have hHbd : H ⊆ (boundaryComplex 2 L).space :=
      fun y hy => hcover.symm.subset (mem_iUnion₂.mpr ⟨H, hH, hy⟩)
    have hmodelL := hmodel c H (hsphere H hH) hHbd (hessential H hH)
    let _ : Finite Γ := hfinite.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Γ
    let G : Fin n → Set E3 := fun k => (e.symm k).val
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (e ⟨H, hH⟩).isLt
    have hGmem (k : Fin n) : G k ∈ Γ := (e.symm k).property
    have hGdis : Pairwise fun j k => Disjoint (G j) (G k) := by
      intro j k hjk
      exact hdis _ (hGmem j) _ (hGmem k) fun heq => hjk (e.symm.injective (Subtype.ext heq))
    have hGcover : (boundaryComplex 2 L).space = ⋃ k, G k := by
      ext y
      constructor
      · intro hy
        obtain ⟨G', hG', hyG⟩ := mem_iUnion₂.mp (hcover.subset hy)
        exact mem_iUnion.mpr ⟨e ⟨G', hG'⟩, by simpa only [G, Equiv.symm_apply_apply] using hyG⟩
      · intro hy
        obtain ⟨k, hyG⟩ := mem_iUnion.mp hy
        exact hcover.symm.subset (mem_iUnion₂.mpr ⟨G k, hGmem k, hyG⟩)
    have hS : IsCombinatorialSolidTorus (S'' (2 * i + 1)) := by
      simpa using (htw.config (2 * i + 1)).isPolyhedralSolidTorus 0
    rw [htw.boundary_eq (2 * i + 1)] at hmodelL
    obtain ⟨j, k, hjk, hann⟩ := hmodelL.exists_annulus_of_essential_boundary L
      ((hX.manifold i).connectedComponentComplex c)
      (isConnected_connectedComponentComplex_space _ _)
      hS h286 n G hn (fun k => hsphere _ (hGmem k)) hGdis hGcover (fun k => by
        rw [← htw.boundary_eq (2 * i + 1)]
        exact hessential _ (hGmem k))
    exact ⟨G j, G k, hann, hGdis hjk, hGmem j, hGmem k,
      hessential _ (hGmem j), hessential _ (hGmem k)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceAnnularComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalWindowComponentClassification.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def towerWindowSeams (rows : Finset ℤ) : Finset ℤ := rows ∪ rows.image (fun i => i + 1)

structure IsCanonicalWindowClassification [DecidableEq E3]
    (X Y : ℤ → Geometry.SimplicialComplex ℝ E3) (S' S'' T'' : ℤ → Set E3)
    (I : Set E3) (P' a b : E3) (rows : Finset ℤ) (F : Set E3) : Prop where
  source : IsCanonicalSurface X S' T'' I P' a b
  target : IsCanonicalSurface Y S' T'' I P' a b
  embeddings : ∀ i, HasEssentialBoundaryPLEmbeddings (Y i) (T'' (2 * i + 1))
  nullRank : windowNullRank Y T'' (towerWindowSeams rows) = 0
  splits : Relation.ReflTransGen (fun U V =>
    IsCanonicalSurface U S' T'' I P' a b ∧ IsCanonicalSurface V S' T'' I P' a b ∧
      ∃ i ∈ towerWindowSeams rows, IsCanonicalNullSplit S' T'' i U V) X Y
  outside : ∀ i, (Y i).space \ towerWindowSupport S' (towerWindowSeams rows) =
    (X i).space \ towerWindowSupport S' (towerWindowSeams rows)
  unchanged : ∀ i, i ∉ towerWindowSeams rows → i + 1 ∉ towerWindowSeams rows → Y i = X i
  fixedSet : towerSurface T'' (fun i => (Y i).space) P' ∩ F =
    towerSurface T'' (fun i => (X i).space) P' ∩ F
  generators : ∀ i ∈ towerWindowSeams rows,
    ∀ G ∈ traceCircles ((Y (i - 1)).space ∪ (Y i).space) (T'' (2 * i)),
      ∀ hsub : G ⊆ S'' (2 * i), ∀ x : G,
        Function.Surjective (FundamentalGroup.map
          (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, S'' (2 * i))) x)
  components : ∀ i ∈ rows, ∀ c : ConnectedComponents (Y i).space,
    (boundaryComplex 2 (connectedComponentComplex (Y i) c)).space = ∅ ∨
      ∃ J₀ J₁ : Set E3, IsPLAnnulusWithEnds (connectedComponentComplex (Y i) c).space J₀ J₁ ∧
        Disjoint J₀ J₁ ∧
        (J₀ ∈ traceCircles (connectedComponentComplex (Y i) c).space (T'' (2 * i)) ∨
          J₀ ∈ traceCircles (connectedComponentComplex (Y i) c).space (T'' (2 * (i + 1)))) ∧
        (J₁ ∈ traceCircles (connectedComponentComplex (Y i) c).space (T'' (2 * i)) ∨
          J₁ ∈ traceCircles (connectedComponentComplex (Y i) c).space (T'' (2 * (i + 1)))) ∧
        ¬ boundsDiskIn J₀ (T'' (2 * i + 1)) ∧ ¬ boundsDiskIn J₁ (T'' (2 * i + 1))

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}

open Classical in
theorem IsCanonicalSurface.exists_window_component_classification [DecidableEq E3]
    (ht : IsTube K N C D Dbd h N')
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (havoid : ∀ i : ℤ, Disjoint (φ '' S i) ({h u, h v} : Set E3))
    (h303 : Moise303) (h286 : Moise286) (h314 : Moise314)
    {X : ℤ → Geometry.SimplicialComplex ℝ E3}
    (hX : IsCanonicalSurface X (fun i => φ '' S i) T''
      (interior (h '' C u ∪ h '' C v)) P' (h u) (h v))
    (hmodel : ∀ i, HasEssentialBoundaryPLEmbeddings (X i) (T'' (2 * i + 1)))
    (rows : Finset ℤ) {F : Set E3}
    (hFO : ∀ i ∈ towerWindowSeams rows, Disjoint F (interior (φ '' S (2 * i)))) :
    ∃ Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalWindowClassification X Y (fun i => φ '' S i) S'' T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) rows F := by
  obtain ⟨Y, hY, hzero, hpath, hout, hfix⟩ :=
    IsCanonicalSurface.exists_window_null_normalization ht hu hv huv he htw havoid h303
      hX (towerWindowSeams rows) hFO
  have hmodels := htw.subsurface_embeddings_of_null_splits h314 (towerWindowSeams rows)
    hmodel hpath
  have hzeroAt (i : ℤ) (hi : i ∈ towerWindowSeams rows) :
      nullTraceCount ((Y (i - 1)).space ∪ (Y i).space) (T'' (2 * i)) = 0 := by
    have hsum := hzero
    unfold windowNullRank at hsum
    exact (Finset.sum_eq_zero_iff.mp hsum) i hi
  have hunchanged : ∀ i, i ∉ towerWindowSeams rows → i + 1 ∉ towerWindowSeams rows → Y i = X i := by
    intro i hi hi₁
    clear hzeroAt hmodels hfix hout hzero hY
    induction hpath with
    | refl => rfl
    | tail hpath hlast ih =>
      obtain ⟨-, -, k, hk, hstep⟩ := hlast
      apply (hstep.unchanged i ?_ ?_).trans ih
      · intro hik
        have hik₁ : i + 1 = k := by omega
        exact hi₁ (hik₁.symm ▸ hk)
      · intro hik
        exact hi (hik.symm ▸ hk)
  refine ⟨Y,
    { source := hX
      target := hY
      embeddings := hmodels
      nullRank := hzero
      splits := hpath
      outside := hout
      unchanged := hunchanged
      fixedSet := hfix
      generators := ?_
      components := ?_ }⟩
  · intro i hi
    exact hY.seam_generators_of_nullTraceCount_eq_zero htw h314 i (hzeroAt i hi)
  · intro i hi c
    have hi₀ : i ∈ towerWindowSeams rows := Finset.mem_union_left _ hi
    have hi₁ : i + 1 ∈ towerWindowSeams rows :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    have hright : nullTraceCount ((Y i).space ∪ (Y (i + 1)).space) (T'' (2 * (i + 1))) = 0 := by
      simpa only [add_sub_cancel_right] using hzeroAt (i + 1) hi₁
    exact hY.component_boundary_empty_or_annulus htw h286 h314 i (hmodels i)
      (hzeroAt i hi₀) hright c

open Classical in
theorem IsCanonicalTower.exists_initial_window_component_classification [DecidableEq E3]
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
    (hFO : ∀ i ∈ towerWindowSeams rows, Disjoint F (interior (φ '' S (2 * i)))) :
    ∃ X Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      (∀ i, (X i).space = canonicalOddPiece S'' T'' i) ∧
      towerSurface T'' (fun i => (X i).space) P' = initialSurface S'' T'' P' ∧
      IsCanonicalWindowClassification X Y (fun i => φ '' S i) S'' T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) rows F := by
  obtain ⟨X, hX, hspace⟩ := htw.exists_initial_surface_state (h u) (h v) hcl hsep
  have hmodel (i : ℤ) : HasEssentialBoundaryPLEmbeddings (X i) (T'' (2 * i + 1)) := by
    let _ : Finite (X i).faces := (hX.finiteFaces i).to_subtype
    apply HasEssentialBoundaryPLEmbeddings.of_subset (X i)
    rw [hspace i]
    exact sdiff_subset
  obtain ⟨Y, hclass⟩ := IsCanonicalSurface.exists_window_component_classification
    ht hu hv huv he htw havoid h303 h286 h314 hX hmodel rows hFO
  refine ⟨X, Y, hspace, ?_, hclass⟩
  rw [htw.initialSurface_eq_iUnion]
  simp only [towerSurface, hspace]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalWindowComponentClassification.lean ======
