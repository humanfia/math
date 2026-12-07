-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/PositiveProductTruncation.lean, DifferentialGeometry/Topology/Manifold/TruncatedCylinderAnnulus.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Submission.DG.Topology.Manifold.PositiveCylinderAnnulus

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/PositiveProductTruncation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Topology.SphereSeparation

variable {X : Type*} [TopologicalSpace X]

theorem isPreconnected_inter_positive_product_tail [PreconnectedSpace X] [Nonempty X]
    {B : Set (X × ℝ)} (hB : IsPreconnected B) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hband : univ ×ˢ Ioo (0 : ℝ) b ⊆ B) :
    IsPreconnected (B ∩ (univ ×ˢ Ioi a)) := by
  let c := (a + b) / 2
  have hac : a < c := by dsimp only [c]; linarith
  have hcb : c < b := by dsimp only [c]; linarith
  let f : X × ℝ → X × ℝ := fun q => (q.1,max c q.2)
  have hf : Continuous f := continuous_fst.prodMk (continuous_const.max continuous_snd)
  have heq : B ∩ (univ ×ˢ Ioi a) = f '' B ∪ (univ ×ˢ Ioc a c) := by
    ext q
    constructor
    · rintro ⟨hq,hqa⟩
      by_cases hcq : c ≤ q.2
      · exact Or.inl ⟨q,hq,Prod.ext rfl (max_eq_right hcq)⟩
      · exact Or.inr ⟨mem_univ _,hqa.2,(le_of_not_ge hcq)⟩
    · rintro (⟨z,hz,rfl⟩ | hq)
      · refine ⟨?_,mem_univ _,lt_of_lt_of_le hac (le_max_left _ _)⟩
        by_cases hcz : c ≤ z.2
        · simpa only [f,max_eq_right hcz,Prod.mk.eta] using hz
        · exact hband ⟨mem_univ _,by change 0 < max c z.2; rw [max_eq_left (le_of_not_ge hcz)]; exact ha.trans hac,
            by change max c z.2 < b; rw [max_eq_left (le_of_not_ge hcz)]; exact hcb⟩
      · exact ⟨hband ⟨mem_univ _,ha.trans hq.2.1,hq.2.2.trans_lt hcb⟩,mem_univ _,hq.2.1⟩
  rw [heq]
  apply IsPreconnected.union' _ (hB.image f hf.continuousOn)
    (isPreconnected_univ.prod isPreconnected_Ioc)
  let x : X := Classical.arbitrary X
  refine ⟨(x,c),?_,mem_univ _,hac,le_rfl⟩
  exact ⟨(x,c),hband ⟨mem_univ _,ha.trans hac,hcb⟩,Prod.ext rfl (max_self _)⟩

theorem closure_inter_positive_product_tail
    {B : Set (X × ℝ)} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hband : univ ×ˢ Ioo (0 : ℝ) b ⊆ B) :
    closure (B ∩ (univ ×ˢ Ioi a)) = closure B ∩ (univ ×ˢ Ici a) := by
  apply Subset.antisymm
  · apply closure_minimal
    · exact fun q hq => ⟨subset_closure hq.1,mem_univ _,(show a < q.2 from hq.2.2).le⟩
    · exact isClosed_closure.inter (isClosed_univ.prod isClosed_Ici)
  · intro q hq
    rcases (show a ≤ q.2 from hq.2.2).eq_or_lt with hqa | hqa
    · have hline : (fun t : ℝ => (q.1,t)) '' Ioo a b ⊆ B ∩ (univ ×ˢ Ioi a) := by
        rintro _ ⟨t,ht,rfl⟩
        exact ⟨hband ⟨mem_univ _,ha.trans ht.1,ht.2⟩,mem_univ _,ht.1⟩
      have hacl : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨le_rfl,hab.le⟩
      have hmem : (q.1,a) ∈ closure ((fun t : ℝ => (q.1,t)) '' Ioo a b) :=
        image_closure_subset_closure_image (continuous_const.prodMk continuous_id) ⟨a,hacl,rfl⟩
      have hqeq : (q.1,a) = q := Prod.ext rfl hqa
      exact hqeq ▸ closure_mono hline hmem
    · have h := (isOpen_univ.prod (isOpen_Ioi (a := a))).inter_closure
        ⟨⟨mem_univ q.1,hqa⟩,hq.1⟩
      simpa only [inter_comm] using h

end DifferentialGeometry.Topology.SphereSeparation
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/PositiveProductTruncation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/TruncatedCylinderAnnulus.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev Pos : TopologicalSpace.Opens SphereCylinder :=
  ⟨univ ×ˢ Ioi (0 : ℝ),isOpen_univ.prod isOpen_Ioi⟩

theorem exists_smooth_truncated_positive_cylinder_lower_annulus
    (σ : S2 → Pos) (hσ : IsSmoothEmbedding (𝓡 2) SphereCylinderModel ∞ σ)
    (p : SphereSeparation.ComplementPair (range σ))
    (hleft : range σ ⊆ closure p.left) (hright : range σ ⊆ closure p.right)
    (hK : IsCompact (closure ((Subtype.val : Pos → SphereCylinder) '' p.left)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hlow : ∀ q : Pos, q.val.2 < b → q ∈ p.left)
    (hdepth : ∀ q : S2, b < (σ q).val.2) :
    ∃ (e : PartialEquiv (S2 × unitInterval) SphereCylinder)
      (η : Diffeomorph (𝓡 2) (𝓡 2) S2 S2 ∞),
      e.source = univ ∧
      e.target = closure ((Subtype.val : Pos → SphereCylinder) '' p.left) ∩ (univ ×ˢ Ici a) ∧
      ContMDiff ((𝓡 2).prod (𝓡∂ 1)) SphereCylinderModel ∞ e ∧
      ContMDiffOn SphereCylinderModel ((𝓡 2).prod (𝓡∂ 1)) ∞ e.symm e.target ∧
      (∀ q : S2, e (q,0) = (q,a)) ∧ ∀ q : S2, e (η q,1) = (σ q).val := by
  let : ConnectedSpace S2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
  let B := (Subtype.val : Pos → SphereCylinder) '' p.left
  let K := closure B ∩ (univ ×ˢ Ici a)
  have hBo : IsOpen B := Pos.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ p.isOpen_left
  have hiB : interior (closure B) = B :=
    SphereSeparation.interior_closure_image_subtype_val_positive_product
      (p.interior_closure_left_eq hleft hright)
  have hband : univ ×ˢ Ioo (0 : ℝ) b ⊆ B := by
    intro q hq
    exact ⟨⟨q,mem_univ _,hq.2.1⟩,hlow _ hq.2.2,rfl⟩
  have hKi : interior K = B ∩ (univ ×ˢ Ioi a) := by
    rw [show K = closure B ∩ (univ ×ˢ Ici a) from rfl,interior_inter,hiB,
      interior_prod_eq,interior_univ,interior_Ici]
  have hKr : closure (interior K) = K := by
    rw [hKi]
    exact SphereSeparation.closure_inter_positive_product_tail ha hab hband
  have hKconn : IsPreconnected (interior K) := by
    rw [hKi]
    exact SphereSeparation.isPreconnected_inter_positive_product_tail
      (p.isConnected_left.isPreconnected.image Subtype.val continuous_subtype_val.continuousOn) ha hab hband
  have hKc : IsCompact K := hK.inter_right (isClosed_univ.prod isClosed_Ici)
  have hfB : frontier B = range (fun q : S2 => (σ q).val) ∪
      range (fun q : S2 => (q,(0 : ℝ))) := by
    have h := SphereSeparation.frontier_image_subtype_val_positive_product p
      (p.frontier_left_eq hleft) b (ha.trans hab) hlow
    rw [← range_comp] at h
    convert h using 1; rfl
  have hfK : frontier K = range (fun q : S2 => (σ q).val) ∪
      range (fun q : S2 => (q,a)) := by
    rw [frontier,hKc.isClosed.closure_eq,hKi]
    ext q
    constructor
    · rintro ⟨⟨hqB,hqa⟩,hqn⟩
      rcases (show a ≤ q.2 from hqa.2).eq_or_lt with hqa | hqa
      · exact Or.inr ⟨q.1,Prod.ext rfl hqa⟩
      · have hqnot : q ∉ B := fun hq => hqn ⟨hq,mem_univ _,hqa⟩
        have hfq : q ∈ frontier B := by rw [hBo.frontier_eq]; exact ⟨hqB,hqnot⟩
        rw [hfB] at hfq
        rcases hfq with hS | ⟨x,hx⟩
        · exact Or.inl hS
        · have h := congrArg Prod.snd hx
          exfalso
          change 0 = q.2 at h
          linarith
    · rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
      · have hσcl : (σ x).val ∈ closure B :=
          image_closure_subset_closure_image continuous_subtype_val ⟨σ x,hleft (mem_range_self x),rfl⟩
        refine ⟨⟨hσcl,mem_univ _,(hab.trans (hdepth x)).le⟩,?_⟩
        rintro ⟨⟨z,hz,hzx⟩,_⟩
        exact p.left_disjoint_sphere.le_bot ⟨(Subtype.val_injective hzx) ▸ hz,mem_range_self x⟩
      · refine ⟨⟨subset_closure (hband ⟨mem_univ _,ha,hab⟩),mem_univ _,show a ≤ a from le_rfl⟩,?_⟩
        exact fun h => (lt_irrefl a) h.2.2
  have hs : IsSmoothEmbedding (𝓡 2) SphereCylinderModel ∞ (fun q : S2 => (σ q).val) :=
    isSmoothEmbedding_fromOpen (𝓡 2) SphereCylinderModel Pos σ hσ
  have hz : IsSmoothEmbedding (𝓡 2) SphereCylinderModel ∞ (fun q : S2 => (q,a)) := by
    have hid : IsSmoothEmbedding (𝓡 2) (𝓡 2) ∞
        (Prod.fst ∘ fun q : S2 => (q,a)) := IsSmoothEmbedding.id
    exact hid.of_comp (J := SphereCylinderModel) (by simp)
      (contMDiff_id.prodMk contMDiff_const) contMDiff_fst
  have hd : Disjoint (range (fun q : S2 => (σ q).val)) (range (fun q : S2 => (q,a))) := by
    rw [disjoint_left]
    rintro q ⟨x,hx⟩ ⟨y,hy⟩
    have h := congrArg Prod.snd (hx.trans hy.symm)
    change (σ x).val.2 = a at h
    linarith [hdepth x]
  obtain ⟨e,η,hes,het,he,hei,h₀,h₁⟩ := exists_smooth_cylinder_annulus_parametrization
    hKc hKr hKconn _ _ hz hs (hfK.trans (union_comm _ _)) hd.symm
  exact ⟨e,η,hes,het,he,het.symm ▸ hei,h₀,h₁⟩

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/TruncatedCylinderAnnulus.lean ======
