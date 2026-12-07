-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeComponentDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningComponentDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningWindowReduction.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeWindow.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeWindowReduction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CanonicalComponentDeletion
import Submission.DG.Topology.PiecewiseLinear.CanonicalBridgeAnnulusDeletion
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceClosedDeletion
import Submission.DG.Topology.PiecewiseLinear.CanonicalReturningAnnulusDeletion
import Submission.DG.Topology.PiecewiseLinear.PLAnnulusReversal

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeComponentDeletion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def IsCanonicalBridgeComponent
    (X : ℤ → Geometry.SimplicialComplex ℝ E3) (T : ℤ → Set E3) (i : ℤ)
    (c : ConnectedComponents (X i).space) : Prop :=
  ∃ J₀ J₁ : Set E3,
    IsPLAnnulusWithEnds (connectedComponentComplex (X i) c).space J₀ J₁ ∧
    J₀ ∈ traceCircles (connectedComponentComplex (X i) c).space (T (2 * i)) ∧
    J₁ ∈ traceCircles (connectedComponentComplex (X i) c).space (T (2 * (i + 1))) ∧
    ¬ boundsDiskIn J₀ (T (2 * i + 1)) ∧ ¬ boundsDiskIn J₁ (T (2 * i + 1))

theorem IsCanonicalBridgeComponent.of_component_space_eq
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {T : ℤ → Set E3} {i : ℤ}
    {c : ConnectedComponents (X i).space} {q : ConnectedComponents (Y i).space}
    (h : IsCanonicalBridgeComponent X T i c)
    (hspace : (connectedComponentComplex (Y i) q).space =
      (connectedComponentComplex (X i) c).space) :
    IsCanonicalBridgeComponent Y T i q := by
  simpa only [IsCanonicalBridgeComponent, hspace] using h

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

open Classical in
theorem IsCanonicalAnnularWindow.exists_bridge_component_deletion [inst : DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3} {rows : Finset ℤ}
    (hX : IsCanonicalAnnularWindow X (fun j => φ '' S j) S'' T'' I P' a b rows)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (hI : IsOpen I)
    (havoid : ∀ j : ℤ, Disjoint (φ '' S j) ({a, b} : Set E3))
    (i : ℤ) (c d : ConnectedComponents (X i).space) (hcd : c ≠ d)
    {J₀ J₁ K₀ K₁ : Set E3}
    (hC : IsPLAnnulusWithEnds (connectedComponentComplex (X i) c).space J₀ J₁)
    (hD : IsPLAnnulusWithEnds (connectedComponentComplex (X i) d).space K₀ K₁)
    (hJ₀ : J₀ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * i)))
    (hJ₁ : J₁ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * (i + 1))))
    (hK₀ : K₀ ∈ traceCircles (connectedComponentComplex (X i) d).space (T'' (2 * i)))
    (hK₁ : K₁ ∈ traceCircles (connectedComponentComplex (X i) d).space (T'' (2 * (i + 1))))
    (hJess₀ : ¬ boundsDiskIn J₀ (T'' (2 * i + 1)))
    (hJess₁ : ¬ boundsDiskIn J₁ (T'' (2 * i + 1)))
    (hKess₀ : ¬ boundsDiskIn K₀ (T'' (2 * i + 1)))
    (hKess₁ : ¬ boundsDiskIn K₁ (T'' (2 * i + 1)))
    {F : Set E3} (hF : Disjoint F ((connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁))) :
    ∃ Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalAnnularWindow Y (fun j => φ '' S j) S'' T'' I P' a b rows ∧
      IsCanonicalComponentDeletion i X Y c ∧
      towerSurface T'' (fun j => (Y j).space) P' =
        towerSurface T'' (fun j => (X j).space) P' \
          ((connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁)) ∧
      (connectedComponentComplex (X i) d).space ⊆ (Y i).space ∧
      (∃ q : ConnectedComponents (Y i).space,
        (connectedComponentComplex (Y i) q).space = (connectedComponentComplex (X i) d).space) ∧
      towerSurface T'' (fun j => (Y j).space) P' ∩ F =
        towerSurface T'' (fun j => (X j).space) P' ∩ F := by
  have hd : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst inst
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let _ : Finite (X i).faces := (hX.surface.finiteFaces i).to_subtype
  let _ : Finite (connectedComponentComplex (X i) c).faces :=
    (connectedComponentComplex_faces_finite (X i) c).to_subtype
  obtain ⟨R, hRfin, hR, hRo, hRspace, hRb, he, hcount⟩ :=
    (hX.surface.manifold i).exists_component_complement (X i) (hX.surface.orientable i) c
  let _ : Finite R.faces := hRfin.to_subtype
  let Y := Function.update X i R
  have hdel : IsCanonicalComponentDeletion i X Y c :=
    { unchanged := fun j hji => Function.update_of_ne hji R X
      space := by simpa only [Y, Function.update_self] using hRspace
      retained := by
        rw [show Y i = R from Function.update_self i R X]
        exact he
      componentCount := by
        rw [show Y i = R from Function.update_self i R X]
        exact hcount }
  have hbd : (boundaryComplex 2 (connectedComponentComplex (X i) c)).space = J₀ ∪ J₁ :=
    hC.boundaryComplex_space _
  have hsurface : towerSurface T'' (fun j => (Y j).space) P' =
      towerSurface T'' (fun j => (X j).space) P' \
        ((connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁)) := by
    simpa only [hbd] using hdel.towerSurface_eq_sdiff_interior hX.surface htw
  have hclosed : IsClosed (((↑) : I → E3) ⁻¹'
      towerSurface T'' (fun j => (Y j).space) P') := by
    apply htw.isClosed_towerSurface
    · intro j
      by_cases hji : j = i
      · subst j
        simpa only [Y, Function.update_self] using (isPolyhedron_space R).isClosed
      · let _ : Finite (X j).faces := (hX.surface.finiteFaces j).to_subtype
        simpa only [hdel.unchanged j hji] using (isPolyhedron_space (X j)).isClosed
    · exact fun j => (hdel.space_subset j).trans (hX.surface.carrier j)
  have hsep : IsSeparatorIn I (towerSurface T'' (fun j => (Y j).space) P') {a} {b} := by
    rw [hsurface]
    exact hX.surface.isSeparatorIn_after_delete_bridge_component htw h314 hI havoid
      i c d hcd hC hD hJ₀ hJ₁ hK₀ hK₁ hJess₀ hJess₁ hKess₀ hKess₁
      (hsurface ▸ hclosed)
  have hY : IsCanonicalSurface Y (fun j => φ '' S j) T'' I P' a b :=
    hX.surface.of_component_complement i c R hR hRo hRspace hRb hsep
  have hkeep : (connectedComponentComplex (X i) d).space ⊆ (Y i).space := by
    intro x hx
    apply hdel.space.symm.subset
    refine ⟨(iUnion_connectedComponentComplex_space (X i)).subset
      (mem_iUnion.mpr ⟨d, hx⟩), ?_⟩
    intro hxc
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space (X i) hcd) hxc hx
  have hfixed : towerSurface T'' (fun j => (Y j).space) P' ∩ F =
      towerSurface T'' (fun j => (X j).space) P' ∩ F := by
    apply hdel.towerSurface_inter_eq hX.surface htw
    simpa only [hbd] using hF
  have hretained : ∃ q : ConnectedComponents (Y i).space,
      (connectedComponentComplex (Y i) q).space = (connectedComponentComplex (X i) d).space := by
    obtain ⟨e, heq⟩ := hdel.retained
    exact ⟨e ⟨d, Ne.symm hcd⟩, heq ⟨d, Ne.symm hcd⟩⟩
  exact ⟨Y, hX.of_component_deletion hdel hY, hdel, hsurface, hkeep, hretained, hfixed⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeComponentDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningComponentDeletion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def IsReturningAnnulusDeletion (I H K C J₀ J₁ T B₀ B₁ X X' F : Set E3) : Prop :=
  IsPLAnnulusWithEnds C J₀ J₁ ∧ IsPLAnnulusWithEnds B₀ J₀ J₁ ∧
    IsPLAnnulusWithEnds B₁ J₀ J₁ ∧ T = B₀ ∪ B₁ ∧ B₀ ∩ B₁ = J₀ ∪ J₁ ∧
    C ∩ T = J₀ ∪ J₁ ∧ C ⊆ X ∧ T ⊆ X ∧
    X' = X \ (C \ (J₀ ∪ J₁)) ∧ IsSeparatorIn I X' H K ∧ X' ∩ F = X ∩ F

def IsCanonicalReturningComponent
    (X : ℤ → Geometry.SimplicialComplex ℝ E3) (T : ℤ → Set E3) (i : ℤ)
    (c : ConnectedComponents (X i).space) : Prop :=
  ∃ (k : ℤ) (J₀ J₁ : Set E3), (k = i ∨ k = i + 1) ∧
    IsPLAnnulusWithEnds (connectedComponentComplex (X i) c).space J₀ J₁ ∧
    Disjoint J₀ J₁ ∧
    J₀ ∈ traceCircles (connectedComponentComplex (X i) c).space (T (2 * k)) ∧
    J₁ ∈ traceCircles (connectedComponentComplex (X i) c).space (T (2 * k)) ∧
    ¬ boundsDiskIn J₀ (T (2 * i + 1)) ∧ ¬ boundsDiskIn J₁ (T (2 * i + 1))

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

open Classical in
theorem IsCanonicalAnnularWindow.exists_returning_component_deletion [d : DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3} {rows : Finset ℤ}
    (hX : IsCanonicalAnnularWindow X (fun j => φ '' S j) S'' T'' I P' a b rows)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (hI : IsOpen I)
    (havoid : ∀ j : ℤ, Disjoint (φ '' S j) ({a, b} : Set E3))
    (i : ℤ) (c : ConnectedComponents (X i).space) {J₀ J₁ : Set E3}
    (hC : IsPLAnnulusWithEnds (connectedComponentComplex (X i) c).space J₀ J₁)
    (hdis : Disjoint J₀ J₁) (k : ℤ) (hk : k = i ∨ k = i + 1)
    (h₀ : J₀ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * k)))
    (h₁ : J₁ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * k)))
    (hess₀ : ¬ boundsDiskIn J₀ (T'' (2 * i + 1)))
    (hess₁ : ¬ boundsDiskIn J₁ (T'' (2 * i + 1)))
    {F : Set E3} (hF : Disjoint F ((connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁))) :
    ∃ (Y : ℤ → Geometry.SimplicialComplex ℝ E3) (B₀ B₁ : Set E3),
      IsCanonicalAnnularWindow Y (fun j => φ '' S j) S'' T'' I P' a b rows ∧
      IsCanonicalComponentDeletion i X Y c ∧
      IsReturningAnnulusDeletion I {a} {b} (connectedComponentComplex (X i) c).space
        J₀ J₁ (T'' (2 * k)) B₀ B₁ (towerSurface T'' (fun j => (X j).space) P')
        (towerSurface T'' (fun j => (Y j).space) P') F := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let _ : Finite (X i).faces := (hX.surface.finiteFaces i).to_subtype
  let _ : Finite (connectedComponentComplex (X i) c).faces :=
    (connectedComponentComplex_faces_finite (X i) c).to_subtype
  obtain ⟨R, hRfin, hR, hRo, hRspace, hRb, he, hcount⟩ :=
    (hX.surface.manifold i).exists_component_complement (X i) (hX.surface.orientable i) c
  let _ : Finite R.faces := hRfin.to_subtype
  let Y := Function.update X i R
  have hdel : IsCanonicalComponentDeletion i X Y c :=
    { unchanged := fun j hji => Function.update_of_ne hji R X
      space := by simpa only [Y, Function.update_self] using hRspace
      retained := by
        rw [show Y i = R from Function.update_self i R X]
        exact he
      componentCount := by
        rw [show Y i = R from Function.update_self i R X]
        exact hcount }
  have hbd : (boundaryComplex 2 (connectedComponentComplex (X i) c)).space = J₀ ∪ J₁ :=
    hC.boundaryComplex_space _
  have hsurface : towerSurface T'' (fun j => (Y j).space) P' =
      towerSurface T'' (fun j => (X j).space) P' \
        ((connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁)) := by
    simpa only [hbd] using hdel.towerSurface_eq_sdiff_interior hX.surface htw
  have hclosed : IsClosed (((↑) : I → E3) ⁻¹'
      towerSurface T'' (fun j => (Y j).space) P') := by
    apply htw.isClosed_towerSurface
    · intro j
      by_cases hji : j = i
      · subst j
        simpa only [Y, Function.update_self] using (isPolyhedron_space R).isClosed
      · let _ : Finite (X j).faces := (hX.surface.finiteFaces j).to_subtype
        simpa only [hdel.unchanged j hji] using (isPolyhedron_space (X j)).isClosed
    · exact fun j => (hdel.space_subset j).trans (hX.surface.carrier j)
  have hsep : IsSeparatorIn I (towerSurface T'' (fun j => (Y j).space) P') {a} {b} := by
    rw [hsurface]
    exact hX.surface.isSeparatorIn_after_delete_returning_component htw h314 hI havoid
      i c hC hdis k hk h₀ h₁ hess₀ hess₁ (hsurface ▸ hclosed)
  have hY : IsCanonicalSurface Y (fun j => φ '' S j) T'' I P' a b :=
    hX.surface.of_component_complement i c R hR hRo hRspace hRb hsep
  obtain ⟨B₀, B₁, hB₀, hB₁, hT, hBB, hCT⟩ :=
    hX.surface.exists_annulus_pair_of_returning_component htw h314
      i c hC hdis k hk h₀ h₁ hess₀ hess₁
  have hCM : (connectedComponentComplex (X i) c).space ⊆
      towerSurface T'' (fun j => (X j).space) P' := by
    intro x hx
    exact Or.inl (mem_iUnion.mpr ⟨i, Or.inr ((iUnion_connectedComponentComplex_space
      (X i)).subset (mem_iUnion.mpr ⟨c, hx⟩))⟩)
  have hTM : T'' (2 * k) ⊆ towerSurface T'' (fun j => (X j).space) P' :=
    fun x hx => Or.inl (mem_iUnion.mpr ⟨k, Or.inl hx⟩)
  have hfixed : towerSurface T'' (fun j => (Y j).space) P' ∩ F =
      towerSurface T'' (fun j => (X j).space) P' ∩ F := by
    apply hdel.towerSurface_inter_eq hX.surface htw
    simpa only [hbd] using hF
  exact ⟨Y, B₀, B₁, hX.of_component_deletion hdel hY, hdel,
    hC, hB₀, hB₁, hT, hBB, hCT, hCM, hTM, hsurface, hsep, hfixed⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningComponentDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningWindowReduction.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure IsCanonicalReturningWindowReduction [DecidableEq E3]
    (X Y : ℤ → Geometry.SimplicialComplex ℝ E3) (S' S'' T : ℤ → Set E3)
    (I : Set E3) (P' a b : E3) (rows : Finset ℤ) (F : Set E3) : Prop where
  source : IsCanonicalAnnularWindow X S' S'' T I P' a b rows
  target : IsCanonicalAnnularWindow Y S' S'' T I P' a b rows
  returningFree : ∀ i ∈ rows, ∀ c : ConnectedComponents (Y i).space,
    ¬ IsCanonicalReturningComponent Y T i c
  steps : Relation.ReflTransGen (fun U V =>
    IsCanonicalAnnularWindow U S' S'' T I P' a b rows ∧
    IsCanonicalAnnularWindow V S' S'' T I P' a b rows ∧
      ∃ i ∈ rows, ∃ c : ConnectedComponents (U i).space,
        IsCanonicalReturningComponent U T i c ∧ IsCanonicalComponentDeletion i U V c ∧
        ∃ (k : ℤ) (J₀ J₁ B₀ B₁ : Set E3), (k = i ∨ k = i + 1) ∧
          IsReturningAnnulusDeletion I {a} {b} (connectedComponentComplex (U i) c).space
            J₀ J₁ (T (2 * k)) B₀ B₁ (towerSurface T (fun j => (U j).space) P')
            (towerSurface T (fun j => (V j).space) P') F) X Y
  pieceSubset : ∀ i, (Y i).space ⊆ (X i).space
  unchanged : ∀ i, i ∉ rows → Y i = X i
  boundarySubset : ∀ i,
    (boundaryComplex 2 (Y i)).space ⊆ (boundaryComplex 2 (X i)).space
  traceSubset : ∀ k, traceCircles ((Y (k - 1)).space ∪ (Y k).space) (T (2 * k)) ⊆
    traceCircles ((X (k - 1)).space ∪ (X k).space) (T (2 * k))
  nullRankLE : ∀ window, windowNullRank Y T window ≤ windowNullRank X T window
  componentEmbedding : ∀ i,
    ∃ e : ConnectedComponents (Y i).space ↪ ConnectedComponents (X i).space,
      ∀ c, (connectedComponentComplex (Y i) c).space =
        (connectedComponentComplex (X i) (e c)).space
  fixedSet : towerSurface T (fun i => (Y i).space) P' ∩ F =
    towerSurface T (fun i => (X i).space) P' ∩ F
  rankLE : windowComponentRank Y rows ≤ windowComponentRank X rows

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

open Classical in
theorem IsCanonicalAnnularWindow.exists_window_returning_reduction [d : DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3} {rows : Finset ℤ}
    (hX : IsCanonicalAnnularWindow X (fun j => φ '' S j) S'' T'' I P' a b rows)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (hI : IsOpen I)
    (havoid : ∀ j : ℤ, Disjoint (φ '' S j) ({a, b} : Set E3))
    {F : Set E3}
    (hF : ∀ i ∈ rows, Disjoint F ((X i).space \ (boundaryComplex 2 (X i)).space)) :
    ∃ Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalReturningWindowReduction X Y (fun j => φ '' S j) S'' T'' I P' a b rows F := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  induction hn : windowComponentRank X rows using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases hdone : ∀ i ∈ rows, ∀ c : ConnectedComponents (X i).space,
        ¬ IsCanonicalReturningComponent X T'' i c
    · exact ⟨X,
        { source := hX
          target := hX
          returningFree := hdone
          steps := Relation.ReflTransGen.refl
          pieceSubset := fun _ => Subset.rfl
          unchanged := fun _ _ => rfl
          boundarySubset := fun _ => Subset.rfl
          traceSubset := fun _ => Subset.rfl
          nullRankLE := fun _ => le_rfl
          componentEmbedding := fun _ => ⟨Function.Embedding.refl _, fun _ => rfl⟩
          fixedSet := rfl
          rankLE := le_rfl }⟩
    · push Not at hdone
      obtain ⟨i, hi, c, hreturn⟩ := hdone
      obtain ⟨k, J₀, J₁, hk, hC, hdis, h₀, h₁, hess₀, hess₁⟩ := hreturn
      let _ : Finite (X i).faces := (hX.surface.finiteFaces i).to_subtype
      let _ : Finite (connectedComponentComplex (X i) c).faces :=
        (connectedComponentComplex_faces_finite (X i) c).to_subtype
      have hCb := hC.boundaryComplex_space (connectedComponentComplex (X i) c)
      have hsub : (connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁) ⊆
          (X i).space \ (boundaryComplex 2 (X i)).space := by
        rintro x ⟨hxC, hxJ⟩
        refine ⟨(iUnion_connectedComponentComplex_space (X i)).subset
          (mem_iUnion.mpr ⟨c, hxC⟩), ?_⟩
        intro hxB
        exact hxJ (hCb.subset ((boundaryComplex_space_connectedComponentComplex
          2 (X i) c).symm.subset ⟨hxB, hxC⟩))
      obtain ⟨X₁, B₀, B₁, hX₁, hstep, hdel⟩ :=
        hX.exists_returning_component_deletion htw h314 hI havoid i c hC hdis k hk
          h₀ h₁ hess₀ hess₁ ((hF i hi).mono_right hsub)
      have hboundary (j : ℤ) : (boundaryComplex 2 (X₁ j)).space ⊆
          (boundaryComplex 2 (X j)).space := by
        rw [hX₁.surface.boundary j, hX.surface.boundary j]
        exact inter_subset_inter_left _ (hstep.space_subset j)
      have hF₁ : ∀ j ∈ rows, Disjoint F ((X₁ j).space \ (boundaryComplex 2 (X₁ j)).space) := by
        intro j hj
        apply (hF j hj).mono_right
        rintro x ⟨hx, hxB⟩
        refine ⟨hstep.space_subset j hx, ?_⟩
        intro hxB'
        exact hxB ((hX₁.surface.boundary j).symm.subset
          ⟨hx, ((hX.surface.boundary j).subset hxB').2⟩)
      have hlt : windowComponentRank X₁ rows < n := hn ▸ hstep.windowComponentRank_lt hi
      obtain ⟨Y, hred⟩ := ih (windowComponentRank X₁ rows) hlt hX₁ hF₁ rfl
      have hfixed : towerSurface T'' (fun j => (X₁ j).space) P' ∩ F =
          towerSurface T'' (fun j => (X j).space) P' ∩ F := hdel.2.2.2.2.2.2.2.2.2.2
      refine ⟨Y,
        { source := hX
          target := hred.target
          returningFree := hred.returningFree
          steps := ?_
          pieceSubset := fun j => (hred.pieceSubset j).trans (hstep.space_subset j)
          unchanged := ?_
          boundarySubset := fun j => (hred.boundarySubset j).trans (hboundary j)
          traceSubset := fun j => (hred.traceSubset j).trans
            (hstep.adjacent_trace_subset hX.surface j)
          nullRankLE := fun window => (hred.nullRankLE window).trans
            (hstep.windowNullRank_le hX.surface window)
          componentEmbedding := ?_
          fixedSet := hred.fixedSet.trans hfixed
          rankLE := hred.rankLE.trans (hstep.windowComponentRank_lt hi).le }⟩
      · apply Relation.ReflTransGen.trans ?_ hred.steps
        exact Relation.ReflTransGen.single ⟨hX, hX₁, i, hi, c,
          ⟨k, J₀, J₁, hk, hC, hdis, h₀, h₁, hess₀, hess₁⟩,
          hstep, k, J₀, J₁, B₀, B₁, hk, hdel⟩
      · intro j hj
        exact (hred.unchanged j hj).trans (hstep.unchanged j (fun hji => hj (hji.symm ▸ hi)))
      · intro j
        obtain ⟨e₁, he₁⟩ := hstep.exists_component_embedding j
        obtain ⟨e₂, he₂⟩ := hred.componentEmbedding j
        exact ⟨e₂.trans e₁, fun c => (he₂ c).trans (he₁ (e₂ c))⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningWindowReduction.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeWindow.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCanonicalAnnularWindow.bridge_component_of_not_returning [DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3} {S' S'' T : ℤ → Set E3}
    {I : Set E3} {P' a b : E3} {rows : Finset ℤ}
    (hX : IsCanonicalAnnularWindow X S' S'' T I P' a b rows)
    (i : ℤ) (hi : i ∈ rows) (c : ConnectedComponents (X i).space)
    (hno : ¬ IsCanonicalReturningComponent X T i c) :
    IsCanonicalBridgeComponent X T i c := by
  obtain ⟨J₀, J₁, hC, hdis, h₀, h₁, hess₀, hess₁⟩ := hX.components i hi c
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
  · exact (hno ⟨i, J₀, J₁, Or.inl rfl, hC, hdis, h₀, h₁, hess₀, hess₁⟩).elim
  · exact ⟨J₀, J₁, hC, h₀, h₁, hess₀, hess₁⟩
  · exact ⟨J₁, J₀, hC.symm, h₁, h₀, hess₁, hess₀⟩
  · exact (hno ⟨i + 1, J₀, J₁, Or.inr rfl, hC, hdis, h₀, h₁, hess₀, hess₁⟩).elim

theorem IsCanonicalReturningWindowReduction.bridge_components [DecidableEq E3]
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {S' S'' T : ℤ → Set E3}
    {I F : Set E3} {P' a b : E3} {rows : Finset ℤ}
    (h : IsCanonicalReturningWindowReduction X Y S' S'' T I P' a b rows F)
    (i : ℤ) (hi : i ∈ rows) (c : ConnectedComponents (Y i).space) :
    IsCanonicalBridgeComponent Y T i c :=
  h.target.bridge_component_of_not_returning i hi c (h.returningFree i hi c)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeWindow.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeWindowReduction.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure IsCanonicalBridgeWindowReduction [DecidableEq E3]
    (X Y : ℤ → Geometry.SimplicialComplex ℝ E3) (S' S'' T : ℤ → Set E3)
    (I : Set E3) (P' a b : E3) (rows : Finset ℤ) (F : Set E3) : Prop where
  source : IsCanonicalAnnularWindow X S' S'' T I P' a b rows
  target : IsCanonicalAnnularWindow Y S' S'' T I P' a b rows
  bridgeComponents : ∀ i ∈ rows, ∀ c : ConnectedComponents (Y i).space,
    IsCanonicalBridgeComponent Y T i c
  singleComponent : ∀ i ∈ rows, Nat.card (ConnectedComponents (Y i).space) = 1
  steps : Relation.ReflTransGen (fun U V =>
    IsCanonicalAnnularWindow U S' S'' T I P' a b rows ∧
    IsCanonicalAnnularWindow V S' S'' T I P' a b rows ∧
      ∃ i ∈ rows, ∃ c d : ConnectedComponents (U i).space,
        c ≠ d ∧ IsCanonicalBridgeComponent U T i c ∧ IsCanonicalBridgeComponent U T i d ∧
        IsCanonicalComponentDeletion i U V c ∧
        (connectedComponentComplex (U i) d).space ⊆ (V i).space ∧
        towerSurface T (fun j => (V j).space) P' ∩ F =
          towerSurface T (fun j => (U j).space) P' ∩ F) X Y
  pieceSubset : ∀ i, (Y i).space ⊆ (X i).space
  unchanged : ∀ i, i ∉ rows → Y i = X i
  boundarySubset : ∀ i,
    (boundaryComplex 2 (Y i)).space ⊆ (boundaryComplex 2 (X i)).space
  traceSubset : ∀ k, traceCircles ((Y (k - 1)).space ∪ (Y k).space) (T (2 * k)) ⊆
    traceCircles ((X (k - 1)).space ∪ (X k).space) (T (2 * k))
  nullRankLE : ∀ window, windowNullRank Y T window ≤ windowNullRank X T window
  componentEmbedding : ∀ i,
    ∃ e : ConnectedComponents (Y i).space ↪ ConnectedComponents (X i).space,
      ∀ c, (connectedComponentComplex (Y i) c).space =
        (connectedComponentComplex (X i) (e c)).space
  fixedSet : towerSurface T (fun i => (Y i).space) P' ∩ F =
    towerSurface T (fun i => (X i).space) P' ∩ F
  rankLE : windowComponentRank Y rows ≤ windowComponentRank X rows

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

open Classical in
theorem IsCanonicalAnnularWindow.exists_window_bridge_reduction [d : DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3} {rows : Finset ℤ}
    (hX : IsCanonicalAnnularWindow X (fun j => φ '' S j) S'' T'' I P' a b rows)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (hI : IsOpen I)
    (havoid : ∀ j : ℤ, Disjoint (φ '' S j) ({a, b} : Set E3))
    (hbridge : ∀ i ∈ rows, ∀ c : ConnectedComponents (X i).space,
      IsCanonicalBridgeComponent X T'' i c)
    (hne : ∀ i ∈ rows, Nonempty (ConnectedComponents (X i).space))
    {F : Set E3}
    (hF : ∀ i ∈ rows, Disjoint F ((X i).space \ (boundaryComplex 2 (X i)).space)) :
    ∃ Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalBridgeWindowReduction X Y (fun j => φ '' S j) S'' T'' I P' a b rows F := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  induction hn : windowComponentRank X rows using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases hdone : ∀ i ∈ rows, Nat.card (ConnectedComponents (X i).space) = 1
    · exact ⟨X,
        { source := hX
          target := hX
          bridgeComponents := hbridge
          singleComponent := hdone
          steps := Relation.ReflTransGen.refl
          pieceSubset := fun _ => Subset.rfl
          unchanged := fun _ _ => rfl
          boundarySubset := fun _ => Subset.rfl
          traceSubset := fun _ => Subset.rfl
          nullRankLE := fun _ => le_rfl
          componentEmbedding := fun _ => ⟨Function.Embedding.refl _, fun _ => rfl⟩
          fixedSet := rfl
          rankLE := le_rfl }⟩
    · push Not at hdone
      obtain ⟨i, hi, hnot⟩ := hdone
      obtain ⟨keep⟩ := hne i hi
      have hnotall : ¬ ∀ c : ConnectedComponents (X i).space, c = keep :=
        fun hc => hnot (Nat.card_eq_one_iff_exists.mpr ⟨keep, hc⟩)
      push Not at hnotall
      obtain ⟨c, hck⟩ := hnotall
      obtain ⟨J₀, J₁, hC, hJ₀, hJ₁, hJess₀, hJess₁⟩ := hbridge i hi c
      obtain ⟨K₀, K₁, hK, hK₀, hK₁, hKess₀, hKess₁⟩ := hbridge i hi keep
      let _ : Finite (X i).faces := (hX.surface.finiteFaces i).to_subtype
      let _ : Finite (connectedComponentComplex (X i) c).faces :=
        (connectedComponentComplex_faces_finite (X i) c).to_subtype
      have hCb := hC.boundaryComplex_space (connectedComponentComplex (X i) c)
      have hsub : (connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁) ⊆
          (X i).space \ (boundaryComplex 2 (X i)).space := by
        rintro x ⟨hxC, hxJ⟩
        refine ⟨(iUnion_connectedComponentComplex_space (X i)).subset
          (mem_iUnion.mpr ⟨c, hxC⟩), ?_⟩
        intro hxB
        exact hxJ (hCb.subset ((boundaryComplex_space_connectedComponentComplex
          2 (X i) c).symm.subset ⟨hxB, hxC⟩))
      obtain ⟨X₁, hX₁, hstep, -, hkeep, hretained, hfixed⟩ :=
        hX.exists_bridge_component_deletion htw h314 hI havoid i c keep hck hC hK
          hJ₀ hJ₁ hK₀ hK₁ hJess₀ hJess₁ hKess₀ hKess₁ ((hF i hi).mono_right hsub)
      have hbridge₁ : ∀ j ∈ rows, ∀ q : ConnectedComponents (X₁ j).space,
          IsCanonicalBridgeComponent X₁ T'' j q := by
        intro j hj q
        obtain ⟨e, he⟩ := hstep.exists_component_embedding j
        exact (hbridge j hj (e q)).of_component_space_eq (he q)
      have hne₁ : ∀ j ∈ rows, Nonempty (ConnectedComponents (X₁ j).space) := by
        intro j hj
        by_cases hji : j = i
        · subst j
          obtain ⟨q, -⟩ := hretained
          exact ⟨q⟩
        · rw [hstep.unchanged j hji]
          exact hne j hj
      have hboundary (j : ℤ) : (boundaryComplex 2 (X₁ j)).space ⊆
          (boundaryComplex 2 (X j)).space := by
        rw [hX₁.surface.boundary j, hX.surface.boundary j]
        exact inter_subset_inter_left _ (hstep.space_subset j)
      have hF₁ : ∀ j ∈ rows, Disjoint F ((X₁ j).space \ (boundaryComplex 2 (X₁ j)).space) := by
        intro j hj
        apply (hF j hj).mono_right
        rintro x ⟨hx, hxB⟩
        refine ⟨hstep.space_subset j hx, ?_⟩
        intro hxB'
        exact hxB ((hX₁.surface.boundary j).symm.subset
          ⟨hx, ((hX.surface.boundary j).subset hxB').2⟩)
      have hlt : windowComponentRank X₁ rows < n := hn ▸ hstep.windowComponentRank_lt hi
      obtain ⟨Y, hred⟩ := ih (windowComponentRank X₁ rows) hlt
        (hbridge := hbridge₁) (hne := hne₁) (hX := hX₁) (hF := hF₁) rfl
      refine ⟨Y,
        { source := hX
          target := hred.target
          bridgeComponents := hred.bridgeComponents
          singleComponent := hred.singleComponent
          steps := ?_
          pieceSubset := fun j => (hred.pieceSubset j).trans (hstep.space_subset j)
          unchanged := ?_
          boundarySubset := fun j => (hred.boundarySubset j).trans (hboundary j)
          traceSubset := fun j => (hred.traceSubset j).trans
            (hstep.adjacent_trace_subset hX.surface j)
          nullRankLE := fun window => (hred.nullRankLE window).trans
            (hstep.windowNullRank_le hX.surface window)
          componentEmbedding := ?_
          fixedSet := hred.fixedSet.trans hfixed
          rankLE := hred.rankLE.trans (hstep.windowComponentRank_lt hi).le }⟩
      · apply Relation.ReflTransGen.trans ?_ hred.steps
        exact Relation.ReflTransGen.single ⟨hX, hX₁, i, hi, c, keep, hck,
          ⟨J₀, J₁, hC, hJ₀, hJ₁, hJess₀, hJess₁⟩,
          ⟨K₀, K₁, hK, hK₀, hK₁, hKess₀, hKess₁⟩, hstep, hkeep, hfixed⟩
      · intro j hj
        exact (hred.unchanged j hj).trans (hstep.unchanged j (fun hji => hj (hji.symm ▸ hi)))
      · intro j
        obtain ⟨e₁, he₁⟩ := hstep.exists_component_embedding j
        obtain ⟨e₂, he₂⟩ := hred.componentEmbedding j
        exact ⟨e₂.trans e₁, fun c => (he₂ c).trans (he₁ (e₂ c))⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeWindowReduction.lean ======
