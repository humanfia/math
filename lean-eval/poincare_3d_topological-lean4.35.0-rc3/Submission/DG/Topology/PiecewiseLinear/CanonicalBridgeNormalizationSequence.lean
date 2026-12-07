-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CanonicalComponentMarkRetention.lean, DifferentialGeometry/Topology/PiecewiseLinear/CollaredTraceCircleMembership.lean, DifferentialGeometry/Topology/PiecewiseLinear/CircleCappingMarkedComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceEssentialBoundaryTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeWitnesses.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeNormalization.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSingleBridgeRows.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalNullSplitLocality.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeNormalizationLocality.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeNormalizationSequence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CanonicalBridgeWindowReduction
import Submission.DG.Topology.PiecewiseLinear.SurfaceTraceMonotonicity
import Submission.DG.Topology.PiecewiseLinear.CollaredTraceUnion
import Submission.DG.Topology.PiecewiseLinear.CircleCappingComponentInvariants
import Submission.DG.Topology.PiecewiseLinear.ComponentSubsurfaceEmbedding
import Submission.DG.Topology.PiecewiseLinear.CanonicalComponentSeamDisks
import Submission.DG.Topology.PiecewiseLinear.CanonicalWindowComponentClassification

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalComponentMarkRetention.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E3] {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {i : ℤ}

theorem IsCanonicalClosedDeletion.exists_component_of_boundary_nonempty
    (hd : IsCanonicalClosedDeletion i X Y) (j : ℤ) (c : ConnectedComponents (X j).space)
    (hc : (boundaryComplex 2 (connectedComponentComplex (X j) c)).space ≠ ∅) :
    ∃ d : ConnectedComponents (Y j).space,
      (connectedComponentComplex (Y j) d).space = (connectedComponentComplex (X j) c).space := by
  by_cases hji : j = i
  · subst j
    obtain ⟨c₀, hc₀, -, e, he⟩ := hd.removed
    have hne : c ≠ c₀ := fun h => hc (h.symm ▸ hc₀)
    exact ⟨e ⟨c, hne⟩, he ⟨c, hne⟩⟩
  · rw [hd.unchanged j hji]
    exact ⟨c, rfl⟩

variable {S' T'' : ℤ → Set E3} {I : Set E3} {P' a b : E3}

private theorem seam_subset_component_boundary
    (hX : IsCanonicalSurface X S' T'' I P' a b) (j : ℤ)
    (c : ConnectedComponents (X j).space) {G : Set E3} (k : ℤ)
    (hk : k = j ∨ k = j + 1)
    (hG : G ∈ traceCircles (connectedComponentComplex (X j) c).space (T'' (2 * k))) :
    G ⊆ (boundaryComplex 2 (connectedComponentComplex (X j) c)).space := by
  intro x hx
  have hxG := traceCircles_subset hG hx
  apply (boundaryComplex_space_connectedComponentComplex 2 (X j) c).symm.subset
  refine ⟨(hX.boundary j).symm.subset ⟨?_, ?_⟩, hxG.1⟩
  · exact (iUnion_connectedComponentComplex_space (X j)).subset (mem_iUnion.mpr ⟨c, hxG.1⟩)
  · rcases hk with rfl | rfl
    · exact Or.inl hxG.2
    · exact Or.inr hxG.2

theorem IsCanonicalClosedWindowReduction.exists_component_containing_opposite_seams
    {rows : Finset ℤ} {F : Set E3}
    (hred : IsCanonicalClosedWindowReduction X Y S' T'' I P' a b rows F)
    (j : ℤ) {G₀ G₁ : Set E3}
    (hstart : ∃ c : ConnectedComponents (X j).space,
      G₀ ∈ traceCircles (connectedComponentComplex (X j) c).space (T'' (2 * j)) ∧
      G₁ ∈ traceCircles (connectedComponentComplex (X j) c).space (T'' (2 * (j + 1)))) :
    ∃ d : ConnectedComponents (Y j).space,
      G₀ ∈ traceCircles (connectedComponentComplex (Y j) d).space (T'' (2 * j)) ∧
      G₁ ∈ traceCircles (connectedComponentComplex (Y j) d).space (T'' (2 * (j + 1))) := by
  have hpath := hred.steps
  clear hred
  induction hpath with
  | refl => exact hstart
  | tail hpath hlast ih =>
    obtain ⟨hU, -, k, -, _, -, hd, -⟩ := hlast
    obtain ⟨c, h₀, h₁⟩ := ih
    have hbd :=
      ((traceCircles_isPLSphere h₀).nonempty.mono
        (seam_subset_component_boundary hU j c j (Or.inl rfl) h₀)).ne_empty
    obtain ⟨d, hspace⟩ := hd.exists_component_of_boundary_nonempty j c hbd
    exact ⟨d, by simpa only [hspace] using h₀, by simpa only [hspace] using h₁⟩

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' : ℤ → Set E3}
  {Dimg Dbdimg W : Set E3}

theorem IsCanonicalSurface.not_returning_component_of_opposite_seams
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (j : ℤ) (c : ConnectedComponents (X j).space) {G₀ G₁ : Set E3}
    (h₀ : G₀ ∈ traceCircles (connectedComponentComplex (X j) c).space (T'' (2 * j)))
    (h₁ : G₁ ∈ traceCircles (connectedComponentComplex (X j) c).space (T'' (2 * (j + 1)))) :
    ¬ IsCanonicalReturningComponent X T'' j c := by
  let _ : Finite (X j).faces := (hX.finiteFaces j).to_subtype
  let _ : Finite (connectedComponentComplex (X j) c).faces :=
    (connectedComponentComplex_faces_finite (X j) c).to_subtype
  rintro ⟨k, J₀, J₁, hk, hC, -, hJ₀, hJ₁, -, -⟩
  have hbd : (boundaryComplex 2 (connectedComponentComplex (X j) c)).space ⊆ T'' (2 * k) := by
    rw [hC.boundaryComplex_space _]
    exact union_subset ((traceCircles_subset hJ₀).trans inter_subset_right)
      ((traceCircles_subset hJ₁).trans inter_subset_right)
  have hdis : Disjoint (T'' (2 * j)) (T'' (2 * (j + 1))) :=
    (htw.apart (2 * j) (2 * (j + 1)) (by rw [le_abs]; omega)).mono
      (htw.boundary_subset_outer _) (htw.boundary_subset_outer _)
  rcases hk with hk | hk
  · subst k
    obtain ⟨x, hx⟩ := (traceCircles_isPLSphere h₁).nonempty
    exact disjoint_left.mp hdis
      (hbd (seam_subset_component_boundary hX j c (j + 1) (Or.inr rfl) h₁ hx))
      (traceCircles_subset h₁ hx).2
  · subst k
    obtain ⟨x, hx⟩ := (traceCircles_isPLSphere h₀).nonempty
    exact disjoint_left.mp hdis (traceCircles_subset h₀ hx).2
      (hbd (seam_subset_component_boundary hX j c j (Or.inl rfl) h₀ hx))

theorem IsCanonicalReturningWindowReduction.exists_component_containing_opposite_seams
    {rows : Finset ℤ} {F : Set E3}
    (hred : IsCanonicalReturningWindowReduction X Y (fun j => φ '' S j) S'' T'' I P' a b rows F)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (j : ℤ) {G₀ G₁ : Set E3}
    (hstart : ∃ c : ConnectedComponents (X j).space,
      G₀ ∈ traceCircles (connectedComponentComplex (X j) c).space (T'' (2 * j)) ∧
      G₁ ∈ traceCircles (connectedComponentComplex (X j) c).space (T'' (2 * (j + 1)))) :
    ∃ d : ConnectedComponents (Y j).space,
      G₀ ∈ traceCircles (connectedComponentComplex (Y j) d).space (T'' (2 * j)) ∧
      G₁ ∈ traceCircles (connectedComponentComplex (Y j) d).space (T'' (2 * (j + 1))) := by
  have hpath := hred.steps
  clear hred
  induction hpath with
  | refl => exact hstart
  | tail hpath hlast ih =>
    obtain ⟨hU, -, k, -, c₀, hreturn, hd, -⟩ := hlast
    obtain ⟨c, h₀, h₁⟩ := ih
    by_cases hjk : j = k
    · subst k
      have hne : c ≠ c₀ := by
        intro hc
        exact hU.surface.not_returning_component_of_opposite_seams htw j c h₀ h₁
          (hc.symm ▸ hreturn)
      obtain ⟨e, he⟩ := hd.retained
      refine ⟨e ⟨c, hne⟩, ?_, ?_⟩
      · simpa only [he ⟨c, hne⟩] using h₀
      · simpa only [he ⟨c, hne⟩] using h₁
    · rw [hd.unchanged j hjk]
      exact ⟨c, h₀, h₁⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalComponentMarkRetention.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CollaredTraceCircleMembership.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem HasFiniteCollaredTrace.mem_traceCircles_of_isPLSphere {L T G : Set E3}
    (hL : HasFiniteCollaredTrace L T) (hG : IsPLSphere 1 G) (hsub : G ⊆ L ∩ T) :
    G ∈ traceCircles L T := by
  obtain ⟨x, hx⟩ := hG.nonempty
  have hGT : G ⊆ T := hsub.trans inter_subset_right
  have hself : G ∈ traceCircles G T := by
    refine ⟨x, ⟨hx, hGT hx⟩, ?_, hG⟩
    apply Subset.antisymm
    · exact hG.isConnected.isPreconnected.subset_connectedComponentIn hx
        (fun y hy => ⟨hy, hGT hy⟩)
    · exact (connectedComponentIn_subset _ _).trans inter_subset_left
  exact traceCircles_subset_of_inter_subset hL.traceCover
    (fun y hy => hsub hy.1) hself

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CollaredTraceCircleMembership.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CircleCappingMarkedComponents.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCircleCapping.exists_component_equiv_preserving_marks
    (K Q : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite Q.faces]
    {T B : Set E3} (hcap : IsCircleCapping K.space Q.space T B) :
    ∃ G ∈ traceCircles K.space T, boundsDiskIn G T ∧
      ∃ e : ConnectedComponents K.space ≃ ConnectedComponents Q.space,
        ∀ c, (B \ G) ∩ (connectedComponentComplex K c).space ⊆
          (connectedComponentComplex Q (e c)).space := by
  obtain ⟨D, r, f, hr, hDT, hmeet, hG, -, hf, hfix⟩ := hcap
  obtain ⟨c₀, e, -, hcomp, -, -⟩ :=
    IsPLHomeomorphOn.exists_component_eulerChar_of_disk_attachment K Q hr hmeet hf
  refine ⟨r '' stdSimplexBoundary 2, hG, ⟨D, r, hr, hDT, rfl⟩, e, ?_⟩
  intro c x hx
  have hfx : f x = x := hfix hx.1
  exact hfx ▸ (hcomp c).bijOn.mapsTo (Or.inl hx.2)

theorem IsPLHomeomorphOn.exists_component_equiv_preserving_marks
    (K Q : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    {f : E3 → E3} {B : Set E3} (hf : IsPLHomeomorphOn f K.space Q.space)
    (hfix : EqOn f id B) :
    ∃ e : ConnectedComponents K.space ≃ ConnectedComponents Q.space,
      ∀ c, B ∩ (connectedComponentComplex K c).space ⊆
        (connectedComponentComplex Q (e c)).space := by
  obtain ⟨e, he⟩ := hf.exists_component_equiv K Q
  refine ⟨e, fun c x hx => ?_⟩
  have hfx : f x = x := hfix hx.1
  exact hfx ▸ (he c).bijOn.mapsTo hx.2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CircleCappingMarkedComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceEssentialBoundaryTransport.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem capping_preserves_component_circles
    (K Q : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite Q.faces]
    {T₀ T₁ G₀ G₁ : Set E3} (htrace : HasFiniteCollaredTrace K.space T₀)
    (hdis : Disjoint T₀ T₁)
    (hcap : IsCircleCapping K.space Q.space T₀ (K.space ∩ (T₀ ∪ T₁)))
    (c : ConnectedComponents K.space)
    (h₀ : G₀ ∈ traceCircles (connectedComponentComplex K c).space T₀)
    (h₁ : G₁ ∈ traceCircles (connectedComponentComplex K c).space T₁)
    (hess : ¬ boundsDiskIn G₀ T₀) :
    ∃ d : ConnectedComponents Q.space, G₀ ∪ G₁ ⊆ (connectedComponentComplex Q d).space := by
  have hCK : (connectedComponentComplex K c).space ⊆ K.space :=
    (subset_iUnion (fun d => (connectedComponentComplex K d).space) c).trans
      (iUnion_connectedComponentComplex_space K).subset
  have h₀K : G₀ ∈ traceCircles K.space T₀ :=
    traceCircles_subset_of_inter_subset htrace.traceCover
      (fun _ hx => ⟨hCK hx.1, hx.2⟩) h₀
  obtain ⟨G, hG, hnull, e, he⟩ := hcap.exists_component_equiv_preserving_marks K Q
  have h₀G : Disjoint G₀ G := pairwiseDisjoint_traceCircles K.space T₀ h₀K hG
    (fun h => hess (h.symm ▸ hnull))
  have h₁G : Disjoint G₁ G := hdis.symm.mono
    ((traceCircles_subset h₁).trans inter_subset_right)
    ((traceCircles_subset hG).trans inter_subset_right)
  refine ⟨e c, fun x hx => he c ?_⟩
  rcases hx with hx | hx
  · have hx₀ := traceCircles_subset h₀ hx
    exact ⟨⟨⟨hCK hx₀.1, Or.inl hx₀.2⟩, disjoint_left.mp h₀G hx⟩, hx₀.1⟩
  · have hx₁ := traceCircles_subset h₁ hx
    exact ⟨⟨⟨hCK hx₁.1, Or.inr hx₁.2⟩, disjoint_left.mp h₁G hx⟩, hx₁.1⟩

private theorem homeomorph_preserves_component_circles
    (K Q : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    {T₀ T₁ G₀ G₁ : Set E3} {f : E3 → E3}
    (hf : IsPLHomeomorphOn f K.space Q.space)
    (hfix : EqOn f id (K.space ∩ (T₀ ∪ T₁))) (c : ConnectedComponents K.space)
    (h₀ : G₀ ∈ traceCircles (connectedComponentComplex K c).space T₀)
    (h₁ : G₁ ∈ traceCircles (connectedComponentComplex K c).space T₁) :
    ∃ d : ConnectedComponents Q.space, G₀ ∪ G₁ ⊆ (connectedComponentComplex Q d).space := by
  have hCK : (connectedComponentComplex K c).space ⊆ K.space :=
    (subset_iUnion (fun d => (connectedComponentComplex K d).space) c).trans
      (iUnion_connectedComponentComplex_space K).subset
  obtain ⟨e, he⟩ := hf.exists_component_equiv_preserving_marks K Q hfix
  refine ⟨e c, fun x hx => he c ?_⟩
  rcases hx with hx | hx
  · have hx₀ := traceCircles_subset h₀ hx
    exact ⟨⟨hCK hx₀.1, Or.inl hx₀.2⟩, hx₀.1⟩
  · have hx₁ := traceCircles_subset h₁ hx
    exact ⟨⟨hCK hx₁.1, Or.inr hx₁.2⟩, hx₁.1⟩

variable [DecidableEq E3] {φ : E3 → E3} {Pt : ℤ → E3}
  {Dp Dpint J A S T S'' T'' : ℤ → Set E3} {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalNullSplit.exists_component_containing_essential_seams
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {i : ℤ}
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (hY : IsCanonicalSurface Y (fun j => φ '' S j) T'' I P' a b)
    (hstep : IsCanonicalNullSplit (fun j => φ '' S j) T'' i X Y)
    (j : ℤ) (c : ConnectedComponents (X j).space) {G₀ G₁ : Set E3}
    (h₀ : G₀ ∈ traceCircles (connectedComponentComplex (X j) c).space (T'' (2 * j)))
    (h₁ : G₁ ∈ traceCircles (connectedComponentComplex (X j) c).space (T'' (2 * (j + 1))))
    (hess₀ : ¬ boundsDiskIn G₀ (T'' (2 * j + 1)))
    (hess₁ : ¬ boundsDiskIn G₁ (T'' (2 * j + 1))) :
    ∃ d : ConnectedComponents (Y j).space,
      G₀ ∈ traceCircles (connectedComponentComplex (Y j) d).space (T'' (2 * j)) ∧
      G₁ ∈ traceCircles (connectedComponentComplex (Y j) d).space (T'' (2 * (j + 1))) := by
  classical
  let _ (k : ℤ) : Finite (X k).faces := (hX.finiteFaces k).to_subtype
  let _ (k : ℤ) : Finite (Y k).faces := (hY.finiteFaces k).to_subtype
  have hess₀' : ¬ boundsDiskIn G₀ (T'' (2 * j)) :=
    fun h => hess₀ ((hX.lower_component_boundsDiskIn_iff htw h314 j c h₀).mp h)
  have hess₁' : ¬ boundsDiskIn G₁ (T'' (2 * (j + 1))) :=
    fun h => hess₁ ((hX.upper_component_boundsDiskIn_iff htw h314 j c h₁).mp h)
  have hdis (k : ℤ) : Disjoint (T'' (2 * k)) (T'' (2 * (k + 1))) :=
    (htw.apart (2 * k) (2 * (k + 1)) (by rw [le_abs]; omega)).mono
      (htw.boundary_subset_outer _) (htw.boundary_subset_outer _)
  have hcontain : ∃ d : ConnectedComponents (Y j).space,
      G₀ ∪ G₁ ⊆ (connectedComponentComplex (Y j) d).space := by
    by_cases hj : j = i - 1
    · subst j
      have h₁' : G₁ ∈ traceCircles (connectedComponentComplex (X (i - 1)) c).space
          (T'' (2 * i)) := by simpa only [sub_add_cancel] using h₁
      have hess₁'' : ¬ boundsDiskIn G₁ (T'' (2 * i)) := by
        simpa only [sub_add_cancel] using hess₁'
      have hdis' : Disjoint (T'' (2 * i)) (T'' (2 * (i - 1))) := by
        simpa only [sub_add_cancel] using (hdis (i - 1)).symm
      rcases hstep.capping with ⟨hcap, -, -, -⟩ | ⟨⟨f, hf, hfix⟩, -⟩
      · obtain ⟨d, hd⟩ := capping_preserves_component_circles (X (i - 1)) (Y (i - 1))
          (by simpa only [sub_add_cancel] using hX.upperTrace (i - 1)) hdis'
          (by simpa only [union_comm] using hcap) c h₁' h₀ hess₁''
        exact ⟨d, by simpa only [union_comm] using hd⟩
      · exact homeomorph_preserves_component_circles (X (i - 1)) (Y (i - 1))
          hf hfix c h₀ h₁'
    · by_cases hji : j = i
      · subst j
        rcases hstep.capping with ⟨-, f, hf, hfix⟩ | ⟨-, hcap⟩
        · exact homeomorph_preserves_component_circles (X i) (Y i) hf hfix c h₀ h₁
        · exact capping_preserves_component_circles (X i) (Y i) (hX.lowerTrace i)
            (hdis i) hcap c h₀ h₁ hess₀'
      · rw [hstep.unchanged j hj hji]
        exact ⟨c, union_subset ((traceCircles_subset h₀).trans inter_subset_left)
          ((traceCircles_subset h₁).trans inter_subset_left)⟩
  obtain ⟨d, hd⟩ := hcontain
  refine ⟨d, ?_, ?_⟩
  · apply ((hY.lowerTrace j).of_connected_component (Y j) d).mem_traceCircles_of_isPLSphere
      (traceCircles_isPLSphere h₀)
    exact fun x hx => ⟨hd (Or.inl hx), (traceCircles_subset h₀ hx).2⟩
  · apply ((hY.upperTrace j).of_connected_component (Y j) d).mem_traceCircles_of_isPLSphere
      (traceCircles_isPLSphere h₁)
    exact fun x hx => ⟨hd (Or.inr hx), (traceCircles_subset h₁ hx).2⟩

theorem IsCanonicalTower.exists_component_containing_essential_seams_of_null_splits
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} (window : Finset ℤ)
    (hpath : Relation.ReflTransGen (fun U V =>
      IsCanonicalSurface U (fun j => φ '' S j) T'' I P' a b ∧
      IsCanonicalSurface V (fun j => φ '' S j) T'' I P' a b ∧
      ∃ i ∈ window, IsCanonicalNullSplit (fun j => φ '' S j) T'' i U V) X Y)
    (j : ℤ) {G₀ G₁ : Set E3}
    (hstart : ∃ c : ConnectedComponents (X j).space,
      G₀ ∈ traceCircles (connectedComponentComplex (X j) c).space (T'' (2 * j)) ∧
      G₁ ∈ traceCircles (connectedComponentComplex (X j) c).space (T'' (2 * (j + 1))))
    (hess₀ : ¬ boundsDiskIn G₀ (T'' (2 * j + 1)))
    (hess₁ : ¬ boundsDiskIn G₁ (T'' (2 * j + 1))) :
    ∃ d : ConnectedComponents (Y j).space,
      G₀ ∈ traceCircles (connectedComponentComplex (Y j) d).space (T'' (2 * j)) ∧
      G₁ ∈ traceCircles (connectedComponentComplex (Y j) d).space (T'' (2 * (j + 1))) := by
  induction hpath with
  | refl => exact hstart
  | tail hpath hlast ih =>
    obtain ⟨hU, hV, i, -, hstep⟩ := hlast
    obtain ⟨c, h₀, h₁⟩ := ih
    exact hstep.exists_component_containing_essential_seams htw h314 hU hV j c
      h₀ h₁ hess₀ hess₁

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceEssentialBoundaryTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeWitnesses.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def HasCanonicalBridgeWitnesses
    (X : ℤ → Geometry.SimplicialComplex ℝ E3) (T : ℤ → Set E3) : Prop :=
  ∀ i, ∃ (c : ConnectedComponents (X i).space) (G₀ G₁ : Set E3),
    G₀ ∈ traceCircles (connectedComponentComplex (X i) c).space (T (2 * i)) ∧
    G₁ ∈ traceCircles (connectedComponentComplex (X i) c).space (T (2 * (i + 1))) ∧
    ¬ boundsDiskIn G₀ (T (2 * i + 1)) ∧ ¬ boundsDiskIn G₁ (T (2 * i + 1))

variable [DecidableEq E3] {X Y : ℤ → Geometry.SimplicialComplex ℝ E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I F : Set E3} {P' a b : E3} {rows : Finset ℤ}

theorem HasCanonicalBridgeWitnesses.of_null_splits
    (hX : HasCanonicalBridgeWitnesses X T'')
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (window : Finset ℤ)
    (hpath : Relation.ReflTransGen (fun U V =>
      IsCanonicalSurface U (fun j => φ '' S j) T'' I P' a b ∧
      IsCanonicalSurface V (fun j => φ '' S j) T'' I P' a b ∧
      ∃ i ∈ window, IsCanonicalNullSplit (fun j => φ '' S j) T'' i U V) X Y) :
    HasCanonicalBridgeWitnesses Y T'' := by
  intro i
  obtain ⟨c, G₀, G₁, h₀, h₁, he₀, he₁⟩ := hX i
  obtain ⟨d, hd₀, hd₁⟩ :=
    htw.exists_component_containing_essential_seams_of_null_splits h314 window hpath i
      ⟨c, h₀, h₁⟩ he₀ he₁
  exact ⟨d, G₀, G₁, hd₀, hd₁, he₀, he₁⟩

theorem HasCanonicalBridgeWitnesses.of_closed_reduction
    (hX : HasCanonicalBridgeWitnesses X T'')
    (hred : IsCanonicalClosedWindowReduction X Y (fun j => φ '' S j) T'' I P' a b rows F) :
    HasCanonicalBridgeWitnesses Y T'' := by
  intro i
  obtain ⟨c, G₀, G₁, h₀, h₁, he₀, he₁⟩ := hX i
  obtain ⟨d, hd₀, hd₁⟩ := hred.exists_component_containing_opposite_seams i ⟨c, h₀, h₁⟩
  exact ⟨d, G₀, G₁, hd₀, hd₁, he₀, he₁⟩

theorem HasCanonicalBridgeWitnesses.of_returning_reduction
    (hX : HasCanonicalBridgeWitnesses X T'')
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hred : IsCanonicalReturningWindowReduction X Y (fun j => φ '' S j) S'' T''
      I P' a b rows F) : HasCanonicalBridgeWitnesses Y T'' := by
  intro i
  obtain ⟨c, G₀, G₁, h₀, h₁, he₀, he₁⟩ := hX i
  obtain ⟨d, hd₀, hd₁⟩ := hred.exists_component_containing_opposite_seams htw i ⟨c, h₀, h₁⟩
  exact ⟨d, G₀, G₁, hd₀, hd₁, he₀, he₁⟩

theorem HasCanonicalBridgeWitnesses.of_bridge_reduction
    (hX : HasCanonicalBridgeWitnesses X T'')
    (hred : IsCanonicalBridgeWindowReduction X Y (fun j => φ '' S j) S'' T''
      I P' a b rows F) : HasCanonicalBridgeWitnesses Y T'' := by
  intro i
  by_cases hi : i ∈ rows
  · obtain ⟨c, -⟩ := Nat.card_eq_one_iff_exists.mp (hred.singleComponent i hi)
    obtain ⟨G₀, G₁, -, h₀, h₁, he₀, he₁⟩ := hred.bridgeComponents i hi c
    exact ⟨c, G₀, G₁, h₀, h₁, he₀, he₁⟩
  · rw [hred.unchanged i hi]
    exact hX i

omit [DecidableEq E3] in
theorem HasCanonicalBridgeWitnesses.nonempty_components
    (hX : HasCanonicalBridgeWitnesses X T'') (i : ℤ) :
    Nonempty (ConnectedComponents (X i).space) := by
  obtain ⟨c, -⟩ := hX i
  exact ⟨c⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeWitnesses.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeNormalization.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure IsCanonicalBridgeNormalization [DecidableEq E3]
    (X Y : ℤ → Geometry.SimplicialComplex ℝ E3) (S' S'' T : ℤ → Set E3)
    (I : Set E3) (P' a b : E3) (rows : Finset ℤ) (F : Set E3) : Prop where
  source : IsCanonicalSurface X S' T I P' a b
  target : IsCanonicalAnnularWindow Y S' S'' T I P' a b rows
  bridgeWitnesses : HasCanonicalBridgeWitnesses Y T
  bridgeComponents : ∀ i ∈ rows, ∀ c : ConnectedComponents (Y i).space,
    IsCanonicalBridgeComponent Y T i c
  singleComponent : ∀ i ∈ rows, Nat.card (ConnectedComponents (Y i).space) = 1
  stages : ∃ U V Z : ℤ → Geometry.SimplicialComplex ℝ E3,
    IsCanonicalWindowClassification X U S' S'' T I P' a b rows F ∧
    IsCanonicalClosedWindowReduction U V S' T I P' a b rows F ∧
    IsCanonicalReturningWindowReduction V Z S' S'' T I P' a b rows F ∧
    IsCanonicalBridgeWindowReduction Z Y S' S'' T I P' a b rows F
  unchanged : ∀ i, i ∉ towerWindowSeams rows → i + 1 ∉ towerWindowSeams rows → Y i = X i
  fixedSet : towerSurface T (fun i => (Y i).space) P' ∩ F =
    towerSurface T (fun i => (X i).space) P' ∩ F

theorem IsCanonicalSurface.disjoint_row_interior_of_space_subset [DecidableEq E3]
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {S' T : ℤ → Set E3}
    {I F : Set E3} {P' a b : E3}
    (hX : IsCanonicalSurface X S' T I P' a b)
    (hY : IsCanonicalSurface Y S' T I P' a b) (i : ℤ)
    (hsub : (Y i).space ⊆ (X i).space)
    (hF : Disjoint F ((X i).space \ (boundaryComplex 2 (X i)).space)) :
    Disjoint F ((Y i).space \ (boundaryComplex 2 (Y i)).space) := by
  apply hF.mono_right
  rintro x ⟨hx, hxB⟩
  refine ⟨hsub hx, ?_⟩
  intro hxB'
  exact hxB ((hY.boundary i).symm.subset ⟨hx, ((hX.boundary i).subset hxB').2⟩)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}

open Classical in
theorem IsCanonicalSurface.exists_window_bridge_normalization [DecidableEq E3]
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
    (hwitness : HasCanonicalBridgeWitnesses X T'') (rows : Finset ℤ) {F : Set E3}
    (hFO : ∀ i ∈ towerWindowSeams rows, Disjoint F (interior (φ '' S (2 * i))))
    (hF : ∀ i ∈ rows, Disjoint F ((X i).space \ (boundaryComplex 2 (X i)).space)) :
    ∃ Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalBridgeNormalization X Y (fun i => φ '' S i) S'' T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) rows F := by
  obtain ⟨U, hclass⟩ := hX.exists_window_component_classification ht hu hv huv he htw
    havoid h303 h286 h314 hmodel rows hFO
  have hUF := hclass.disjoint_row_interiors hFO hF
  have hUw := hwitness.of_null_splits htw h314 (towerWindowSeams rows) hclass.splits
  obtain ⟨V, hclosed, hV⟩ := hclass.exists_annular_window ht hu hv huv he htw havoid hUF
  have hVw := hUw.of_closed_reduction hclosed
  have hVF (i : ℤ) (hi : i ∈ rows) :=
    hclass.target.disjoint_row_interior_of_space_subset hclosed.target i
      (hclosed.pieceSubset i) (hUF i hi)
  obtain ⟨Z, hreturn⟩ := hV.exists_window_returning_reduction htw h314 isOpen_interior
    havoid hVF
  have hZw := hVw.of_returning_reduction htw hreturn
  have hZF (i : ℤ) (hi : i ∈ rows) :=
    hV.surface.disjoint_row_interior_of_space_subset hreturn.target.surface i
      (hreturn.pieceSubset i) (hVF i hi)
  obtain ⟨Y, hbridge⟩ := hreturn.target.exists_window_bridge_reduction htw h314 isOpen_interior
    havoid hreturn.bridge_components (fun i _ => hZw.nonempty_components i) hZF
  refine ⟨Y,
    { source := hX
      target := hbridge.target
      bridgeWitnesses := hZw.of_bridge_reduction hbridge
      bridgeComponents := hbridge.bridgeComponents
      singleComponent := hbridge.singleComponent
      stages := ⟨U, V, Z, hclass, hclosed, hreturn, hbridge⟩
      unchanged := ?_
      fixedSet := hbridge.fixedSet.trans
        (hreturn.fixedSet.trans (hclosed.fixedSet.trans hclass.fixedSet)) }⟩
  intro i hi hi₁
  have hir : i ∉ rows := fun hir => hi (Finset.mem_union_left _ hir)
  exact (hbridge.unchanged i hir).trans ((hreturn.unchanged i hir).trans
    ((hclosed.unchanged i hir).trans (hclass.unchanged i hi hi₁)))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeNormalization.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSingleBridgeRows.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCanonicalBridgeWindowReduction.exists_row_annulus [DecidableEq E3]
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3}
    {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
    {Dimg Dbdimg W I F : Set E3} {P' a b : E3} {rows : Finset ℤ}
    (h : IsCanonicalBridgeWindowReduction X Y (fun j => φ '' S j) S'' T'' I P' a b rows F)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (i : ℤ) (hi : i ∈ rows) :
    ∃ J₀ J₁ : Set E3, IsPLAnnulusWithEnds (Y i).space J₀ J₁ ∧ Disjoint J₀ J₁ ∧
      J₀ ∈ traceCircles (Y i).space (T'' (2 * i)) ∧
      J₁ ∈ traceCircles (Y i).space (T'' (2 * (i + 1))) ∧
      ¬ boundsDiskIn J₀ (T'' (2 * i)) ∧ ¬ boundsDiskIn J₁ (T'' (2 * (i + 1))) ∧
      (Y i).space ∩ T'' (2 * i) = J₀ ∧ (Y i).space ∩ T'' (2 * (i + 1)) = J₁ := by
  obtain ⟨c, hc⟩ := Nat.card_eq_one_iff_exists.mp (h.singleComponent i hi)
  have hspace : (connectedComponentComplex (Y i) c).space = (Y i).space := by
    apply Subset.antisymm
    · exact (subset_iUnion (fun q => (connectedComponentComplex (Y i) q).space) c).trans
        (iUnion_connectedComponentComplex_space (Y i)).subset
    · intro x hx
      obtain ⟨q, hq⟩ :=
        mem_iUnion.mp ((iUnion_connectedComponentComplex_space (Y i)).symm.subset hx)
      simpa only [hc q] using hq
  obtain ⟨J₀, J₁, hC, h₀, h₁, hess₀, hess₁⟩ := h.bridgeComponents i hi c
  have hdis : Disjoint J₀ J₁ :=
    (htw.apart (2 * i) (2 * (i + 1)) (by rw [le_abs]; omega)).mono
      (((traceCircles_subset h₀).trans inter_subset_right).trans (htw.boundary_subset_outer _))
      (((traceCircles_subset h₁).trans inter_subset_right).trans (htw.boundary_subset_outer _))
  have hlo : ¬ boundsDiskIn J₀ (T'' (2 * i)) :=
    fun hd => hess₀ ((h.target.surface.lower_component_boundsDiskIn_iff htw h314 i c h₀).mp hd)
  have hhi : ¬ boundsDiskIn J₁ (T'' (2 * (i + 1))) :=
    fun hd => hess₁ ((h.target.surface.upper_component_boundsDiskIn_iff htw h314 i c h₁).mp hd)
  have hmeet := h.target.surface.bridge_component_inter_even htw i c hC h₀ h₁
  exact ⟨J₀, J₁, hspace ▸ hC, hdis, hspace ▸ h₀, hspace ▸ h₁, hlo, hhi,
    hspace ▸ hmeet.1, hspace ▸ hmeet.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSingleBridgeRows.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalNullSplitLocality.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCanonicalNullSplit.unchanged_of_endpoint_nullTraceCount_eq_zero
    {S' T : ℤ → Set E3} {i j : ℤ}
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3}
    (hstep : IsCanonicalNullSplit S' T i X Y)
    (hlo : nullTraceCount ((X (j - 1)).space ∪ (X j).space) (T (2 * j)) = 0)
    (hhi : nullTraceCount ((X j).space ∪ (X (j + 1)).space) (T (2 * (j + 1))) = 0) :
    Y j = X j := by
  apply hstep.unchanged
  · intro hji
    have hi : i = j + 1 := by omega
    have hlt := hstep.countLt
    rw [hi, add_sub_cancel_right, hhi] at hlt
    exact Nat.not_lt_zero _ hlt
  · intro hji
    have hlt := hstep.countLt
    rw [← hji, hlo] at hlt
    exact Nat.not_lt_zero _ hlt

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalNullSplit.nullTraceCount_eq_of_ne
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {i k : ℤ}
    (hstep : IsCanonicalNullSplit (fun j => φ '' S j) T'' i X Y) (hki : k ≠ i) :
    nullTraceCount ((Y (k - 1)).space ∪ (Y k).space) (T'' (2 * k)) =
      nullTraceCount ((X (k - 1)).space ∪ (X k).space) (T'' (2 * k)) := by
  apply nullTraceCount_eq_of_inter_eq
  apply htw.inter_even_of_sdiff_eq hki
  rw [union_sdiff_distrib, union_sdiff_distrib, hstep.outside (k - 1), hstep.outside k]

theorem IsCanonicalNullSplit.nullTraceCount_le
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {i : ℤ}
    (hstep : IsCanonicalNullSplit (fun j => φ '' S j) T'' i X Y) (k : ℤ) :
    nullTraceCount ((Y (k - 1)).space ∪ (Y k).space) (T'' (2 * k)) ≤
      nullTraceCount ((X (k - 1)).space ∪ (X k).space) (T'' (2 * k)) := by
  by_cases hki : k = i
  · exact hki ▸ hstep.countLt.le
  · exact (hstep.nullTraceCount_eq_of_ne htw hki).le

variable [DecidableEq E3] {a b : E3}

theorem IsCanonicalTower.nullTraceCount_le_of_null_splits
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} (window : Finset ℤ)
    (hpath : Relation.ReflTransGen (fun U V =>
      IsCanonicalSurface U (fun j => φ '' S j) T'' I P' a b ∧
      IsCanonicalSurface V (fun j => φ '' S j) T'' I P' a b ∧
      ∃ i ∈ window, IsCanonicalNullSplit (fun j => φ '' S j) T'' i U V) X Y)
    (k : ℤ) :
    nullTraceCount ((Y (k - 1)).space ∪ (Y k).space) (T'' (2 * k)) ≤
      nullTraceCount ((X (k - 1)).space ∪ (X k).space) (T'' (2 * k)) := by
  induction hpath with
  | refl => exact le_refl _
  | tail hpath hlast ih =>
    obtain ⟨-, -, i, -, hstep⟩ := hlast
    exact (hstep.nullTraceCount_le htw k).trans ih

theorem IsCanonicalTower.unchanged_of_endpoint_nullTraceCount_eq_zero_of_null_splits
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} (window : Finset ℤ)
    (hpath : Relation.ReflTransGen (fun U V =>
      IsCanonicalSurface U (fun j => φ '' S j) T'' I P' a b ∧
      IsCanonicalSurface V (fun j => φ '' S j) T'' I P' a b ∧
      ∃ i ∈ window, IsCanonicalNullSplit (fun j => φ '' S j) T'' i U V) X Y)
    (j : ℤ)
    (hlo : nullTraceCount ((X (j - 1)).space ∪ (X j).space) (T'' (2 * j)) = 0)
    (hhi : nullTraceCount ((X j).space ∪ (X (j + 1)).space) (T'' (2 * (j + 1))) = 0) :
    Y j = X j := by
  induction hpath with
  | refl => rfl
  | tail hpath hlast ih =>
    obtain ⟨-, -, i, -, hstep⟩ := hlast
    have hlo' := htw.nullTraceCount_le_of_null_splits window hpath j
    have hhi' := htw.nullTraceCount_le_of_null_splits window hpath (j + 1)
    rw [hlo, Nat.le_zero] at hlo'
    rw [add_sub_cancel_right, hhi, Nat.le_zero] at hhi'
    exact (hstep.unchanged_of_endpoint_nullTraceCount_eq_zero hlo' hhi').trans ih

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalNullSplitLocality.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeNormalizationLocality.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E3] {X Y : ℤ → Geometry.SimplicialComplex ℝ E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I F : Set E3} {P' a b : E3} {rows : Finset ℤ}

theorem IsCanonicalBridgeNormalization.nullTraceCount_le
    (hn : IsCanonicalBridgeNormalization X Y (fun j => φ '' S j) S'' T'' I P' a b rows F)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (k : ℤ) :
    nullTraceCount ((Y (k - 1)).space ∪ (Y k).space) (T'' (2 * k)) ≤
      nullTraceCount ((X (k - 1)).space ∪ (X k).space) (T'' (2 * k)) := by
  obtain ⟨U, V, Z, hclass, hclosed, hreturn, hbridge⟩ := hn.stages
  have h₀ := htw.nullTraceCount_le_of_null_splits (towerWindowSeams rows) hclass.splits k
  have h₁ := hclosed.nullRankEq {k}
  have h₂ := hreturn.nullRankLE {k}
  have h₃ := hbridge.nullRankLE {k}
  simp only [windowNullRank, Finset.sum_singleton] at h₁ h₂ h₃
  exact h₃.trans (h₂.trans (h₁.le.trans h₀))

theorem IsCanonicalBridgeNormalization.unchanged_of_endpoint_nullTraceCount_eq_zero
    (hn : IsCanonicalBridgeNormalization X Y (fun j => φ '' S j) S'' T'' I P' a b rows F)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (i : ℤ) (hi : i ∉ rows)
    (hlo : nullTraceCount ((X (i - 1)).space ∪ (X i).space) (T'' (2 * i)) = 0)
    (hhi : nullTraceCount ((X i).space ∪ (X (i + 1)).space) (T'' (2 * (i + 1))) = 0) :
    Y i = X i := by
  obtain ⟨U, V, Z, hclass, hclosed, hreturn, hbridge⟩ := hn.stages
  exact (hbridge.unchanged i hi).trans ((hreturn.unchanged i hi).trans
    ((hclosed.unchanged i hi).trans
      (htw.unchanged_of_endpoint_nullTraceCount_eq_zero_of_null_splits
        (towerWindowSeams rows) hclass.splits i hlo hhi)))

theorem IsCanonicalBridgeNormalization.exists_row_annulus
    (hn : IsCanonicalBridgeNormalization X Y (fun j => φ '' S j) S'' T'' I P' a b rows F)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (i : ℤ) (hi : i ∈ rows) :
    ∃ J₀ J₁ : Set E3, IsPLAnnulusWithEnds (Y i).space J₀ J₁ ∧ Disjoint J₀ J₁ ∧
      J₀ ∈ traceCircles (Y i).space (T'' (2 * i)) ∧
      J₁ ∈ traceCircles (Y i).space (T'' (2 * (i + 1))) ∧
      ¬ boundsDiskIn J₀ (T'' (2 * i)) ∧ ¬ boundsDiskIn J₁ (T'' (2 * (i + 1))) ∧
      (Y i).space ∩ T'' (2 * i) = J₀ ∧ (Y i).space ∩ T'' (2 * (i + 1)) = J₁ := by
  obtain ⟨U, V, Z, -, -, -, hbridge⟩ := hn.stages
  exact hbridge.exists_row_annulus htw h314 i hi

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeNormalizationLocality.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeNormalizationSequence.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}

open Classical in
theorem IsCanonicalSurface.exists_bridge_normalization_sequence [DecidableEq E3]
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
    (hwitness : HasCanonicalBridgeWitnesses X T'') (rows : ℕ → Finset ℤ) :
    ∃ Y : ℕ → ℤ → Geometry.SimplicialComplex ℝ E3, Y 0 = X ∧
      ∀ n, IsCanonicalBridgeNormalization (Y n) (Y (n + 1)) (fun i => φ '' S i) S'' T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) (rows n) ∅ := by
  let valid (Z : ℤ → Geometry.SimplicialComplex ℝ E3) : Prop :=
    IsCanonicalSurface Z (fun i => φ '' S i) T''
      (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) ∧
      (∀ i, HasEssentialBoundaryPLEmbeddings (Z i) (T'' (2 * i + 1))) ∧
      HasCanonicalBridgeWitnesses Z T''
  have hnext (n : ℕ) (Z : {Z // valid Z}) :
      ∃ Y : ℤ → Geometry.SimplicialComplex ℝ E3,
        IsCanonicalBridgeNormalization Z.1 Y (fun i => φ '' S i) S'' T''
          (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) (rows n) ∅ :=
    Z.2.1.exists_window_bridge_normalization ht hu hv huv he htw havoid h303 h286 h314
      Z.2.2.1 Z.2.2.2 (rows n) (fun _ _ => empty_disjoint _) (fun _ _ => empty_disjoint _)
  let next (n : ℕ) (Z : {Z // valid Z}) : {Z // valid Z} :=
    ⟨(hnext n Z).choose, (hnext n Z).choose_spec.target.surface,
      (hnext n Z).choose_spec.target.embeddings, (hnext n Z).choose_spec.bridgeWitnesses⟩
  let seq : ℕ → {Z // valid Z} := fun n => Nat.rec ⟨X, hX, hmodel, hwitness⟩ next n
  refine ⟨fun n => (seq n).1, rfl, fun n => ?_⟩
  exact (hnext n (seq n)).choose_spec

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeNormalizationSequence.lean ======
