-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/PositiveProductFrontier.lean, DifferentialGeometry/Topology/Manifold/PositiveCylinderAnnulus.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff
import Submission.DG.Topology.SphereSeparation.ComplementPair
import Submission.DG.Topology.Manifold.CylinderAnnulus
import Submission.DG.Topology.Embedding.Factor
import Submission.DG.Topology.Manifold.SmoothEmbeddingFromOpen

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/PositiveProductFrontier.lean ======
section


set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Topology.SphereSeparation

theorem closure_image_subtype_val_positive_product
    {A : Type*} [TopologicalSpace A]
    (B : Set (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ))) (a : ℝ) (ha : 0 < a)
    (hlow : ∀ q : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)), q.val.2 < a → q ∈ B) :
    closure ((Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' B) =
      (Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' closure B ∪
        range (fun q : A => (q,(0 : ℝ))) := by
  have hnonneg : closure ((Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' B) ⊆
      univ ×ˢ Ici (0 : ℝ) := by
    apply closure_minimal
    · rintro q ⟨z,_,rfl⟩
      exact ⟨mem_univ _,(show 0 < z.val.2 from z.property.2).le⟩
    · exact isClosed_univ.prod isClosed_Ici
  have hbase : range (fun q : A => (q,(0 : ℝ))) ⊆
      closure ((Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' B) := by
    rintro _ ⟨q,rfl⟩
    have hmap : (fun t : ℝ => (q,t)) '' Ioo 0 a ⊆
        (Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' B := by
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨⟨(q,t),mem_univ _,ht.1⟩,hlow _ ht.2,rfl⟩
    have hz : (0 : ℝ) ∈ closure (Ioo 0 a) := by rw [closure_Ioo ha.ne]; exact ⟨le_rfl,ha.le⟩
    exact closure_mono hmap (image_closure_subset_closure_image
      (continuous_const.prodMk continuous_id) ⟨0,hz,rfl⟩)
  apply Subset.antisymm
  · intro q hq
    rcases (show 0 ≤ q.2 from (hnonneg hq).2).eq_or_lt with hz | hz
    · exact Or.inr ⟨q.1,Prod.ext rfl hz⟩
    · left
      refine ⟨⟨q,mem_univ _,hz⟩,?_,rfl⟩
      rw [_root_.Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      exact hq
  · exact union_subset (image_closure_subset_closure_image continuous_subtype_val) hbase


theorem frontier_image_subtype_val_positive_product
    {A : Type*} [TopologicalSpace A]
    {S : Set (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ))}
    (p : DifferentialGeometry.Topology.SphereSeparation.ComplementPair S)
    (hfront : frontier p.left = S) (a : ℝ) (ha : 0 < a)
    (hlow : ∀ q : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)), q.val.2 < a → q ∈ p.left) :
    frontier ((Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' p.left) =
      (Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' S ∪
        range (fun q : A => (q,(0 : ℝ))) := by
  have hopen : IsOpen ((Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' p.left) :=
    (isOpen_univ.prod isOpen_Ioi).isOpenEmbedding_subtypeVal.isOpenMap _ p.isOpen_left
  rw [hopen.frontier_eq,closure_image_subtype_val_positive_product p.left a ha hlow,
    union_sdiff_distrib]
  have hdiff : (Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' closure p.left \
      (Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' p.left =
        (Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' S := by
    rw [← image_sdiff Subtype.val_injective,← p.isOpen_left.frontier_eq,hfront]
  rw [hdiff]
  have hbase : range (fun q : A => (q,(0 : ℝ))) \
      (Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → (A × ℝ)) '' p.left =
        range (fun q : A => (q,(0 : ℝ))) := by
    apply sdiff_eq_left.mpr
    rw [disjoint_left]
    rintro q ⟨y,rfl⟩ ⟨z,_,hz⟩
    have h := congrArg Prod.snd hz
    have hzpos : 0 < z.val.2 := z.property.2
    change z.val.2 = 0 at h
    exact (ne_of_gt hzpos) h
  rw [hbase]


theorem interior_closure_image_subtype_val_positive_product
    {A : Type*} [TopologicalSpace A]
    {B : Set (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ))} (hB : interior (closure B) = B) :
    interior (closure ((Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → A × ℝ) '' B)) =
      (Subtype.val : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → A × ℝ) '' B := by
  let f : (univ ×ˢ Ioi (0 : ℝ) : Set (A × ℝ)) → A × ℝ := Subtype.val
  have hf : _root_.Topology.IsOpenEmbedding f := (isOpen_univ.prod isOpen_Ioi).isOpenEmbedding_subtypeVal
  have hnonneg : closure (f '' B) ⊆ univ ×ˢ Ici (0 : ℝ) := by
    apply closure_minimal
    · rintro q ⟨z,_,rfl⟩
      exact ⟨mem_univ _,(show 0 < z.val.2 from z.property.2).le⟩
    · exact isClosed_univ.prod isClosed_Ici
  have hpos : interior (closure (f '' B)) ⊆ univ ×ˢ Ioi (0 : ℝ) := by
    have h := interior_mono hnonneg
    simpa only [interior_prod_eq,interior_univ,interior_Ici] using h
  have hpre : f ⁻¹' interior (closure (f '' B)) = B := by
    rw [hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous,
      ← hf.isEmbedding.closure_eq_preimage_closure_image,hB]
  apply Subset.antisymm
  · intro q hq
    refine ⟨⟨q,hpos hq⟩,?_,rfl⟩
    exact hpre ▸ hq
  · rintro q ⟨z,hz,rfl⟩
    change z ∈ f ⁻¹' interior (closure (f '' B))
    rw [hpre]
    exact hz

end DifferentialGeometry.Topology.SphereSeparation
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/PositiveProductFrontier.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/PositiveCylinderAnnulus.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev Pos : TopologicalSpace.Opens SphereCylinder :=
  ⟨univ ×ˢ Ioi (0 : ℝ),isOpen_univ.prod isOpen_Ioi⟩

theorem exists_smooth_positive_cylinder_lower_annulus
    (σ : S2 → Pos) (hσ : IsSmoothEmbedding (𝓡 2) SphereCylinderModel ∞ σ)
    (p : SphereSeparation.ComplementPair (range σ))
    (hleft : range σ ⊆ closure p.left) (hright : range σ ⊆ closure p.right)
    (hK : IsCompact (closure ((Subtype.val : Pos → SphereCylinder) '' p.left)))
    (a : ℝ) (ha : 0 < a) (hlow : ∀ q : Pos, q.val.2 < a → q ∈ p.left) :
    ∃ (e : PartialEquiv (S2 × unitInterval) SphereCylinder)
      (η : Diffeomorph (𝓡 2) (𝓡 2) S2 S2 ∞),
      e.source = univ ∧ e.target = closure ((Subtype.val : Pos → SphereCylinder) '' p.left) ∧
      ContMDiff ((𝓡 2).prod (𝓡∂ 1)) SphereCylinderModel ∞ e ∧
      ContMDiffOn SphereCylinderModel ((𝓡 2).prod (𝓡∂ 1)) ∞ e.symm e.target ∧
      (∀ q : S2, e (q,0) = (q,0)) ∧ ∀ q : S2, e (η q,1) = (σ q).val := by
  let B := (Subtype.val : Pos → SphereCylinder) '' p.left
  have hi : interior (closure B) = B :=
    SphereSeparation.interior_closure_image_subtype_val_positive_product
      (p.interior_closure_left_eq hleft hright)
  have hBo : IsOpen B := Pos.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ p.isOpen_left
  have hreg : closure (interior (closure B)) = closure B := by rw [hi]
  have hconn : IsPreconnected (interior (closure B)) := by
    rw [hi]
    exact p.isConnected_left.isPreconnected.image Subtype.val continuous_subtype_val.continuousOn
  have hf : frontier (closure B) = range (fun q : S2 => (σ q).val) ∪
      range (fun q : S2 => (q,(0 : ℝ))) := by
    rw [frontier,closure_closure,hi,← hBo.frontier_eq]
    change frontier ((Subtype.val : Pos → SphereCylinder) '' p.left) = _
    have h := SphereSeparation.frontier_image_subtype_val_positive_product p
      (p.frontier_left_eq hleft) a ha hlow
    rw [← range_comp] at h
    convert h using 1; rfl
  have hs : IsSmoothEmbedding (𝓡 2) SphereCylinderModel ∞ (fun q : S2 => (σ q).val) :=
    isSmoothEmbedding_fromOpen (𝓡 2) SphereCylinderModel Pos σ hσ
  have hz : IsSmoothEmbedding (𝓡 2) SphereCylinderModel ∞ (fun q : S2 => (q,(0 : ℝ))) := by
    have hid : IsSmoothEmbedding (𝓡 2) (𝓡 2) ∞
        (Prod.fst ∘ fun q : S2 => (q,(0 : ℝ))) := IsSmoothEmbedding.id
    exact hid.of_comp (J := SphereCylinderModel) (by simp)
      (contMDiff_id.prodMk contMDiff_const) contMDiff_fst
  have hd : Disjoint (range (fun q : S2 => (σ q).val))
      (range (fun q : S2 => (q,(0 : ℝ)))) := by
    rw [disjoint_left]
    rintro q ⟨x,hx⟩ ⟨y,hy⟩
    have h := congrArg Prod.snd (hx.trans hy.symm)
    exact (ne_of_gt (σ x).property.2) h
  obtain ⟨e,η,hes,het,he,hei,h₀,h₁⟩ := exists_smooth_cylinder_annulus_parametrization
    hK hreg hconn _ _ hz hs (hf.trans (union_comm _ _)) hd.symm
  exact ⟨e,η,hes,het,he,het.symm ▸ hei,h₀,h₁⟩

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/PositiveCylinderAnnulus.lean ======
