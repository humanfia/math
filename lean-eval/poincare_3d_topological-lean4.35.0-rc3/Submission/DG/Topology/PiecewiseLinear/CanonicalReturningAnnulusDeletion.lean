-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PLAnnulusBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/TorusCirclePair.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningAnnulusDeletion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PLAnnulusEnds
import Submission.DG.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
import Submission.DG.Topology.PiecewiseLinear.CircleArcs
import Submission.DG.Topology.PiecewiseLinear.CanonicalTowerSeams
import Submission.DG.Topology.PiecewiseLinear.AnnulusPatchDeletion
import Submission.DG.Topology.PiecewiseLinear.CanonicalComponentSeamDisks
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceClosedTraces
import Submission.DG.Topology.PiecewiseLinear.CanonicalTowerCarrierTorus

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLAnnulusBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLAnnulusWithEnds.boundaryComplex_space [d : DecidableEq E3]
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] {J₀ J₁ : Set E3}
    (h : IsPLAnnulusWithEnds K.space J₀ J₁) :
    (boundaryComplex 2 K).space = J₀ ∪ J₁ := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  obtain ⟨L, hLfin, hL, -, hLK, hLb⟩ := h.exists_complex
  let _ : Finite L.faces := hLfin.to_subtype
  have hid : IsPLHomeomorphOn (id : E3 → E3) L.space K.space := by
    rw [hLK]
    exact (isPolyhedron_space K).isPLHomeomorphOn_id
  simpa only [image_id, hLb] using
    boundaryComplex_space_of_isPLHomeomorphOn L K hL hid

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLAnnulusBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TorusCirclePair.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCombinatorialSolidTorus.exists_annulus_pair_of_essential_circles
    {S J₀ J₁ : Set E3} (hS : IsCombinatorialSolidTorus S)
    (h₀ : IsPLSphere 1 J₀) (h₁ : IsPLSphere 1 J₁)
    (h₀S : J₀ ⊆ frontier S) (h₁S : J₁ ⊆ frontier S) (hdis : Disjoint J₀ J₁)
    (hess₀ : ¬ boundsDiskIn J₀ (frontier S)) (hess₁ : ¬ boundsDiskIn J₁ (frontier S)) :
    ∃ A B : Set E3, IsPLAnnulusWithEnds A J₀ J₁ ∧ IsPLAnnulusWithEnds B J₀ J₁ ∧
      A ∪ B = frontier S ∧ A ∩ B = J₀ ∪ J₁ := by
  let G : Fin 2 → Set E3 := ![J₀, J₁]
  have hG : ∀ i, IsPLSphere 1 (G i) := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  have hGS : ∀ i, G i ⊆ frontier S := by
    intro i
    fin_cases i
    · exact h₀S
    · exact h₁S
  have hGdis : Pairwise fun i j => Disjoint (G i) (G j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim
  have hGess : ∀ i, ¬ boundsDiskIn (G i) (frontier S) := by
    intro i
    fin_cases i
    · exact hess₀
    · exact hess₁
  obtain ⟨J, Q, f, q, hJ, hQ, hf, hq, hqinj, hlabel⟩ :=
    exists_product_coordinates_for_disjoint_essential_polygons hS G (by norm_num)
      hG hGS hGdis hGess
  have hlabel₀ : J₀ = f '' (J ×ˢ {q 0}) := hlabel 0
  have hlabel₁ : J₁ = f '' (J ×ˢ {q 1}) := hlabel 1
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ₀, hγ₁, hδ₀, hδ₁, hcover, hmeet⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hQ (hq 0) (hq 1)
      (fun heq => (by decide : (0 : Fin 2) ≠ 1) (hqinj heq))
  have hAQ : A ⊆ Q := subset_union_left.trans hcover.subset
  have hBQ : B ⊆ Q := subset_union_right.trans hcover.subset
  have hann (A : Set E3) (γ : ℝ → E3) (hγ : IsPLHomeomorphOn γ (Icc 0 1) A)
      (hγ₀ : γ 0 = q 0) (hγ₁ : γ 1 = q 1) (hAQ : A ⊆ Q) :
      IsPLAnnulusWithEnds (f '' (J ×ˢ A)) J₀ J₁ := by
    have hApoly : IsPolyhedron A :=
      ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hγ).isPolyhedron
    have hρ : IsPLHomeomorphOn (f ∘ Prod.map id γ) (J ×ˢ Icc 0 1) (f '' (J ×ˢ A)) :=
      (hJ.isPolyhedron.isPLHomeomorphOn_id.prodMap hγ).trans
        (hf.restrict (hJ.isPolyhedron.prod hApoly) (prod_mono Subset.rfl hAQ))
    refine ⟨J, f ∘ Prod.map id γ, hJ, hρ, ?_, ?_⟩
    · rw [image_comp, prodMap_image_prod, image_id, image_singleton, hγ₀, hlabel₀]
    · rw [image_comp, prodMap_image_prod, image_id, image_singleton, hγ₁, hlabel₁]
  refine ⟨f '' (J ×ˢ A), f '' (J ×ˢ B), hann A γ hγ hγ₀ hγ₁ hAQ,
    hann B δ hδ hδ₀ hδ₁ hBQ, ?_, ?_⟩
  · rw [← image_union, ← prod_union, hcover, hf.image_eq]
  · have himage : f '' (J ×ˢ A) ∩ f '' (J ×ˢ B) = f '' (J ×ˢ (A ∩ B)) := by
      ext x
      constructor
      · rintro ⟨⟨p, hp, hpx⟩, ⟨q, hqB, hqx⟩⟩
        have hpq := hf.bijOn.injOn ⟨hp.1, hAQ hp.2⟩ ⟨hqB.1, hBQ hqB.2⟩
          (hpx.trans hqx.symm)
        exact ⟨p, ⟨hp.1, hp.2, hpq ▸ hqB.2⟩, hpx⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, ⟨hp.1, hp.2.1⟩, rfl⟩, ⟨p, ⟨hp.1, hp.2.2⟩, rfl⟩⟩
    rw [himage, hmeet, ← singleton_union, prod_union, image_union, ← hlabel₀, ← hlabel₁]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TorusCirclePair.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningAnnulusDeletion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E3] {X : ℤ → Geometry.SimplicialComplex ℝ E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalSurface.exists_annulus_pair_of_returning_component
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314)
    (i : ℤ) (c : ConnectedComponents (X i).space) {J₀ J₁ : Set E3}
    (hC : IsPLAnnulusWithEnds (connectedComponentComplex (X i) c).space J₀ J₁)
    (hdis : Disjoint J₀ J₁) (k : ℤ) (hk : k = i ∨ k = i + 1)
    (h₀ : J₀ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * k)))
    (h₁ : J₁ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * k)))
    (hess₀ : ¬ boundsDiskIn J₀ (T'' (2 * i + 1)))
    (hess₁ : ¬ boundsDiskIn J₁ (T'' (2 * i + 1))) :
    ∃ B₀ B₁ : Set E3, IsPLAnnulusWithEnds B₀ J₀ J₁ ∧
      IsPLAnnulusWithEnds B₁ J₀ J₁ ∧ T'' (2 * k) = B₀ ∪ B₁ ∧
      B₀ ∩ B₁ = J₀ ∪ J₁ ∧
      (connectedComponentComplex (X i) c).space ∩ T'' (2 * k) = J₀ ∪ J₁ := by
  let _ : Finite (X i).faces := (hX.finiteFaces i).to_subtype
  let L := connectedComponentComplex (X i) c
  let _ : Finite L.faces := (connectedComponentComplex_faces_finite (X i) c).to_subtype
  have hLX : L.space ⊆ (X i).space :=
    (subset_iUnion (fun d => (connectedComponentComplex (X i) d).space) c).trans
      (iUnion_connectedComponentComplex_space (X i)).subset
  have hLb : (boundaryComplex 2 L).space = J₀ ∪ J₁ := hC.boundaryComplex_space L
  have hess {G : Set E3}
      (hG : G ∈ traceCircles L.space (T'' (2 * k)))
      (hGe : ¬ boundsDiskIn G (T'' (2 * i + 1))) :
      ¬ boundsDiskIn G (T'' (2 * k)) := by
    intro hd
    rcases hk with hk | hk
    · subst k
      exact hGe ((hX.lower_component_boundsDiskIn_iff htw h314 i c hG).mp hd)
    · subst k
      exact hGe ((hX.upper_component_boundsDiskIn_iff htw h314 i c hG).mp hd)
  have hsolid : IsCombinatorialSolidTorus (S'' (2 * k)) := by
    simpa using (htw.config (2 * k)).isPolyhedralSolidTorus 0
  have h₀S : J₀ ⊆ frontier (S'' (2 * k)) :=
    fun _ hx => (htw.boundary_eq _).subset (traceCircles_subset h₀ hx).2
  have h₁S : J₁ ⊆ frontier (S'' (2 * k)) :=
    fun _ hx => (htw.boundary_eq _).subset (traceCircles_subset h₁ hx).2
  obtain ⟨B, B', hB, hB', hBB', hmeet⟩ :=
    hsolid.exists_annulus_pair_of_essential_circles (traceCircles_isPLSphere h₀)
      (traceCircles_isPLSphere h₁) h₀S h₁S hdis
      (by simpa only [← htw.boundary_eq] using hess h₀ hess₀)
      (by simpa only [← htw.boundary_eq] using hess h₁ hess₁)
  refine ⟨B, B', hB, hB', (htw.boundary_eq _).trans hBB'.symm, hmeet, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨hxL, hxT⟩
    apply hLb.subset
    exact (boundaryComplex_space_connectedComponentComplex 2 (X i) c).symm.subset
      ⟨hX.inter_even_subset_boundary htw i k ⟨hLX hxL, hxT⟩, hxL⟩
  · intro x hx
    rcases hx with hx | hx
    · exact traceCircles_subset h₀ hx
    · exact traceCircles_subset h₁ hx

theorem IsCanonicalSurface.isSeparatorIn_after_delete_returning_component
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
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
    (hR : IsClosed (((↑) : I → E3) ⁻¹'
      (towerSurface T'' (fun j => (X j).space) P' \
        ((connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁))))) :
    IsSeparatorIn I
      (towerSurface T'' (fun j => (X j).space) P' \
        ((connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁))) {a} {b} := by
  let L := connectedComponentComplex (X i) c
  have hLX : L.space ⊆ (X i).space :=
    (subset_iUnion (fun d => (connectedComponentComplex (X i) d).space) c).trans
      (iUnion_connectedComponentComplex_space (X i)).subset
  obtain ⟨B, B', hB, -, hBB', hmeet, hCT⟩ :=
    hX.exists_annulus_pair_of_returning_component htw h314 i c hC hdis k hk h₀ h₁
      hess₀ hess₁
  have hBT : B ⊆ T'' (2 * k) := subset_union_left.trans hBB'.symm.subset
  have hCB : L.space ∩ B = J₀ ∪ J₁ := by
    apply Subset.antisymm
    · rintro x ⟨hxL, hxB⟩
      exact hCT.subset ⟨hxL, hBT hxB⟩
    · intro x hx
      exact ⟨(hCT.symm.subset hx).1, (hmeet.symm.subset hx).1⟩
  let V := (φ '' S (2 * i) ∪ φ '' S (2 * i + 1)) ∪ φ '' S (2 * (i + 1))
  have hV : IsTopologicalSolidTorus V := by
    simpa only [V, show 2 * (i + 1) = 2 * i + 2 by omega] using
      htw.outer_triple_isTopologicalSolidTorus (2 * i)
  have hVI : V ⊆ I :=
    union_subset (union_subset (htw.subsetInterior _) (htw.subsetInterior _))
      (htw.subsetInterior _)
  have hTV : T'' (2 * k) ⊆ interior V := by
    have hinner : S'' (2 * k) ⊆ interior (φ '' S (2 * k)) := by
      simpa using (htw.config (2 * k)).innerSubset 0
    have houter : φ '' S (2 * k) ⊆ V := by
      rcases hk with rfl | rfl
      · exact subset_union_left.trans subset_union_left
      · exact subset_union_right
    exact (htw.boundary_subset_solid _).trans (hinner.trans (interior_mono houter))
  have hCM : L.space ⊆ towerSurface T'' (fun j => (X j).space) P' := by
    intro x hx
    exact Or.inl (mem_iUnion.mpr ⟨i, Or.inr (hLX hx)⟩)
  have hBM : B ⊆ towerSurface T'' (fun j => (X j).space) P' := by
    intro x hx
    exact Or.inl (mem_iUnion.mpr ⟨k, Or.inl (hBT hx)⟩)
  have hVavoid : Disjoint V ({a, b} : Set E3) :=
    ((havoid (2 * i)).union_left (havoid (2 * i + 1))).union_left
      (havoid (2 * (i + 1)))
  refine ⟨hR, hC.separates_after_delete_interior hB hCB hI hV hVI
    (union_subset (hLX.trans (hX.interiorCarrier i)) (hBT.trans hTV)) hCM hBM hR
    (fun hx => disjoint_left.mp hVavoid hx (Or.inl rfl))
    (fun hx => disjoint_left.mp hVavoid hx (Or.inr rfl)) hX.separator.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningAnnulusDeletion.lean ======
