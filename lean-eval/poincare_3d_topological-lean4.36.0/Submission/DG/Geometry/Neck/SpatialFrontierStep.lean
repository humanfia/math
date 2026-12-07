-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/GraphBandComplement.lean, DifferentialGeometry/Geometry/Neck/SpatialReturnAnnulus.lean, DifferentialGeometry/Geometry/Neck/SpatialFrontierStep.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.GraphBandComplement
import Submission.DG.Topology.Manifold.GraphBand
import Submission.DG.Geometry.Neck.SpatialLevelGraph
import Submission.DG.Topology.GraphBand
import Submission.DG.Topology.OpenPartialHomeomorph.CollarAdvance

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/GraphBandComplement.lean ======
section


set_option autoImplicit false
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

variable {E F H G X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G}
  [TopologicalSpace X] [ChartedSpace H X] [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace G Y] [T2Space Y]
  {n : ℕ∞ω}

theorem exists_graphBand_partialDiffeomorph_inter_closed_of_frontier_eq
    (T : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (X × ℝ) Y n)
    (a b : X → ℝ) (ha : ContMDiff I 𝓘(ℝ) n a) (hb : ContMDiff I 𝓘(ℝ) n b)
    (hab : ∀ q, a q < b q)
    (hsource : {z : X × ℝ | a z.1 ≤ z.2 ∧ z.2 ≤ b z.1} ⊆ T.source)
    {W : Set Y} (hW : IsClosed W)
    (hfront : frontier W =
      range (fun q => T (q, a q)) ∪ range (fun q => T (q, b q)))
    (hout : (T '' {z : X × ℝ | a z.1 < z.2 ∧ z.2 < b z.1} \ W).Nonempty) :
    ∃ A : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (X × ℝ) Y n,
      (univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source) ∧
      (∀ z, A z = T (z.1, a z.1 + (b z.1 - a z.1) * z.2)) ∧
      (∀ q, A (q, 0) = T (q, a q)) ∧
      (∀ q, A (q, 1) = T (q, b q)) ∧
      IsCompact (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
      frontier (A '' (univ ×ˢ Icc (0 : ℝ) 1)) = frontier W ∧
      (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩ W = frontier W := by
  have hband : {z : X × ℝ | z.2 ∈ uIcc (a z.1) (b z.1)} ⊆ T.source := by
    intro z hz
    change z.2 ∈ uIcc (a z.1) (b z.1) at hz
    rw [uIcc_of_le (hab z.1).le] at hz
    exact hsource hz
  obtain ⟨A, hA, hformula, hrange, hcompact, hfrontA⟩ :=
    exists_graphBand_partialDiffeomorph T a b ha hb (fun q => (hab q).ne) hband
  have hset : {z : X × ℝ | z.2 ∈ uIcc (a z.1) (b z.1)} =
      {z : X × ℝ | a z.1 ≤ z.2 ∧ z.2 ≤ b z.1} := by
    ext z
    change z.2 ∈ uIcc (a z.1) (b z.1) ↔ a z.1 ≤ z.2 ∧ z.2 ≤ b z.1
    rw [uIcc_of_le (hab z.1).le, mem_Icc]
  have hinter := (graphBand_image_inter_closed_of_frontier_eq T.toOpenPartialHomeomorph
    a b ha.continuous hb.continuous hab hsource hW hfront hout).2
  refine ⟨A, hA, hformula, ?_, ?_, hcompact, hfrontA.trans hfront.symm, ?_⟩
  · intro q
    rw [hformula]
    simp
  · intro q
    rw [hformula]
    simp
  · rw [hrange, hset]
    exact hinter.trans hfront.symm

theorem exists_graphBand_partialDiffeomorph_cover_of_frontier_eq
    [PreconnectedSpace Y]
    (T : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (X × ℝ) Y n)
    (a b : X → ℝ) (ha : ContMDiff I 𝓘(ℝ) n a) (hb : ContMDiff I 𝓘(ℝ) n b)
    (hab : ∀ q, a q < b q)
    (hsource : {z : X × ℝ | a z.1 ≤ z.2 ∧ z.2 ≤ b z.1} ⊆ T.source)
    {W : Set Y} (hregular : closure (interior W) = W)
    (hfront : frontier W =
      range (fun q => T (q, a q)) ∪ range (fun q => T (q, b q)))
    (hout : (T '' {z : X × ℝ | a z.1 < z.2 ∧ z.2 < b z.1} \ W).Nonempty) :
    ∃ A : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (X × ℝ) Y n,
      (univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source) ∧
      (∀ z, A z = T (z.1, a z.1 + (b z.1 - a z.1) * z.2)) ∧
      (∀ q, A (q, 0) = T (q, a q)) ∧
      (∀ q, A (q, 1) = T (q, b q)) ∧
      IsCompact (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
      frontier (A '' (univ ×ˢ Icc (0 : ℝ) 1)) = frontier W ∧
      (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩ W = frontier W ∧
      W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) = univ := by
  have hW : IsClosed W := hregular ▸ isClosed_closure
  obtain ⟨A, hA, hformula, hzero, hone, hcompact, hfrontA, hinter⟩ :=
    exists_graphBand_partialDiffeomorph_inter_closed_of_frontier_eq
      T a b ha hb hab hsource hW hfront hout
  have hface : frontier W = range (fun q => A (q, 0)) ∪ range (fun q => A (q, 1)) := by
    simp only [hzero, hone, hfront]
  have hne : (W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)).Nonempty := by
    obtain ⟨y, ⟨⟨q, t⟩, ht, _⟩, _⟩ := hout
    exact ⟨A (q, 0), Or.inr ⟨(q, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩⟩
  exact ⟨A, hA, hformula, hzero, hone, hcompact, hfrontA, hinter,
    union_cylinder_image_eq_univ_of_frontier_eq A.toOpenPartialHomeomorph hA
      hregular hface hinter hne⟩

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Manifold/GraphBandComplement.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialReturnAnnulus.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem exists_spatial_neck_return_annulus_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M]
          (g : SmoothRiemannianMetric I3 M) (p p' : M)
          (nk : SpatialNeck g eps p) (nk' : SpatialNeck g eps p')
          (f : Sphere 2 → ℝ), ContMDiff I2 𝓘(ℝ) ∞ f →
          (∀ q, |f q| < 1 / 10) → f nk.center = 0 →
          ∀ (W : Set M) (a : ℝ), |a| ≤ 4 → closure (interior W) = W →
          frontier W = range (fun q => nk.map (q, f q)) ∪
            range (fun q => nk'.map (q, a)) →
          Disjoint (range (fun q => nk.map (q, f q)))
            (range (fun q => nk'.map (q, a))) →
          (∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → nk.map (nk.center, t) ∉ W) →
          ∀ (v u : Sphere 2) (b : ℝ), f v < b → b ≤ 3 →
          nk.map (v, b) = nk'.map (u, a) →
          ∃ (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (h : Sphere 2 → ℝ)
            (A : PartialDiffeomorph IC I3 Cylinder M ∞),
            ContMDiff I2 𝓘(ℝ) ∞ h ∧ (∀ q, f q < h q) ∧
            (∀ q, |h q - b| < 1 / 10) ∧ h v = b ∧
            (univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source) ∧
            (∀ q t, A (q, t) = nk.map (q, f q + (h q - f q) * t)) ∧
            (∀ q, A (q, 0) = nk.map (q, f q)) ∧
            (∀ q, A (q, 1) = nk'.map (η q, a)) ∧
            IsCompact (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
            frontier (A '' (univ ×ˢ Icc (0 : ℝ) 1)) = frontier W ∧
            (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩ W = frontier W ∧
            W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) = univ := by
  obtain ⟨eta, heta, hgraph⟩ := exists_spatial_neck_level_graph_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ g p p' nk nk' f hf hfsmall hfzero
    W a ha hregular hfront hdis hout v u b hfb hb hmeet
  have hbabs : |b| ≤ 4 := by
    rw [abs_le]
    exact ⟨by linarith [(abs_lt.mp (hfsmall v)).1], by linarith⟩
  obtain ⟨η, h, hh, hhsmall, hhv, hmem, heq⟩ :=
    hgraph eps heps M g p' p nk' nk u v a b ha hbabs hmeet.symm
  have hgraph_range : range (fun q => nk.map (q, h q)) =
      range (fun q => nk'.map (q, a)) := by
    ext x
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨η q, (heq q).symm.trans hq⟩
    · rintro ⟨q, hq⟩
      obtain ⟨r, hr⟩ := η.surjective q
      refine ⟨r, (heq r).trans ?_⟩
      exact (congrArg (fun z => nk'.map (z, a)) (show η r = q from hr)).trans hq
  have hdis' : Disjoint (range fun q => nk.map (q, f q))
      (range fun q => nk.map (q, h q)) := hgraph_range.symm ▸ hdis
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have havoid : ∀ q, f q ≠ h q := by
    intro q hq
    exact Set.disjoint_left.mp hdis' ⟨q, rfl⟩
      ⟨q, congrArg nk.map (Prod.ext rfl hq.symm)⟩
  obtain ⟨_, _, horder, _⟩ := DifferentialGeometry.Topology.exists_least_graph_above
    (Set.finite_singleton ()) f (fun _ : Unit => h) hf.continuous
    (fun _ _ => hh.continuous)
    (by intro i hi j hj hij; exact (hij (Subsingleton.elim _ _)).elim)
    (fun _ _ => havoid) ⟨(), rfl, v, hhv.symm ▸ hfb⟩
  have hlen : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk.eps_pos).mpr (nk.eps_small.trans (by norm_num))
  have hfmem (q : Sphere 2) : (q, f q) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨mem_univ _, by constructor <;> linarith [(abs_lt.mp (hfsmall q)).1,
      (abs_lt.mp (hfsmall q)).2]⟩
  have hsource : {z : Cylinder | f z.1 ≤ z.2 ∧ z.2 ≤ h z.1} ⊆ nk.map.source := by
    intro z hz
    exact nk.domain ⟨mem_univ _, (hfmem z.1).2.1.trans_le hz.1,
      hz.2.trans_lt (hmem z.1).2.2⟩
  have hfront' : frontier W = range (fun q => nk.map (q, f q)) ∪
      range (fun q => nk.map (q, h q)) := by rw [hgraph_range]; exact hfront
  have houtside : (nk.map '' {z : Cylinder | f z.1 < z.2 ∧ z.2 < h z.1} \ W).Nonempty := by
    obtain ⟨δ, hδ, houtside⟩ := hout
    have hhpos : 0 < h nk.center := hfzero ▸ horder nk.center
    let t := min δ (h nk.center) / 2
    have htpos : 0 < t := by dsimp only [t]; positivity
    have htδ : t < δ := by dsimp only [t]; linarith [min_le_left δ (h nk.center)]
    have hth : t < h nk.center := by dsimp only [t]; linarith [min_le_right δ (h nk.center)]
    exact ⟨nk.map (nk.center, t), ⟨(nk.center, t), ⟨hfzero ▸ htpos, hth⟩, rfl⟩,
      houtside t htpos htδ⟩
  obtain ⟨A, hA, hformula, hzero, hone, hcompact, hfrontA, hinter, hcover⟩ :=
    DifferentialGeometry.Topology.exists_graphBand_partialDiffeomorph_cover_of_frontier_eq
      nk.map f h hf hh horder hsource hregular hfront' houtside
  exact ⟨η, h, A, hh, horder, hhsmall, hhv, hA,
    fun q t => hformula (q, t), hzero, fun q => (hone q).trans (heq q),
    hcompact, hfrontA, hinter, hcover⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialReturnAnnulus.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialFrontierStep.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem exists_spatial_neck_advance_or_return_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M]
          (g : SmoothRiemannianMetric I3 M) (p p' : M)
          (nk : SpatialNeck g eps p) (nk' : SpatialNeck g eps p')
          (f : Sphere 2 → ℝ), ContMDiff I2 𝓘(ℝ) ∞ f →
          (∀ q, |f q| < 1 / 10) → f nk.center = 0 →
          ∀ (W : Set M) (a : ℝ), |a| ≤ 4 → closure (interior W) = W →
          frontier W = range (fun q => nk.map (q, f q)) ∪
            range (fun q => nk'.map (q, a)) →
          Disjoint (range (fun q => nk.map (q, f q)))
            (range (fun q => nk'.map (q, a))) →
          (∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → nk.map (nk.center, t) ∉ W) →
          (∃ A : PartialDiffeomorph IC I3 Cylinder M ∞,
            (univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source) ∧
            (∀ q t, A (q, t) = nk.map (q, f q + (3 - f q) * t)) ∧
            (∀ q, A (q, 0) = nk.map (q, f q)) ∧
            (∀ q, A (q, 1) = nk.map (q, 3)) ∧
            IsCompact (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
            (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩ W = range (fun q => nk.map (q, f q)) ∧
            closure (interior (W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1))) =
              W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
            frontier (W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)) =
              range (fun q => nk'.map (q, a)) ∪ range (fun q => nk.map (q, 3)) ∧
            nk.map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆
              (A '' (univ ×ˢ Icc (0 : ℝ) 1)) \ W) ∨
          (∃ (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2)
            (A : PartialDiffeomorph IC I3 Cylinder M ∞),
            (univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source) ∧
            (∀ q, A (q, 0) = nk.map (q, f q)) ∧
            (∀ q, A (q, 1) = nk'.map (η q, a)) ∧
            IsCompact (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
            (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩ W = frontier W ∧
            W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) = univ) := by
  obtain ⟨eta, heta, hreturn⟩ := exists_spatial_neck_return_annulus_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ g p p' nk nk' f hf hfsmall hfzero
    W a ha hregular hfront hdis hout
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  let S := range (fun q : Sphere 2 => nk'.map (q, a))
  let B := nk.map '' {z : Cylinder | f z.1 ≤ z.2 ∧ z.2 ≤ 3}
  by_cases hmeet : (B ∩ S).Nonempty
  · right
    obtain ⟨y, ⟨⟨v, b⟩, hb, rfl⟩, u, hu⟩ := hmeet
    have hfb : f v < b := by
      rcases eq_or_lt_of_le hb.1 with he | he
      · have hpoint : nk.map (v, f v) = nk.map (v, b) :=
          congrArg nk.map (show (v, f v) = (v, b) from Prod.ext rfl he)
        exact (Set.disjoint_left.mp hdis ⟨v, rfl⟩ ⟨u, hu.trans hpoint.symm⟩).elim
      · exact he
    obtain ⟨η, h, A, _, _, _, _, hA, _, hzero, hone, hc, _, hinter, hcover⟩ :=
      hreturn eps heps M g p p' nk nk' f hf hfsmall hfzero W a ha
        hregular hfront hdis hout v u b hfb hb.2 hu.symm
    exact ⟨η, A, hA, hzero, hone, hc, hinter, hcover⟩
  · left
    have hlen : (3 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith [nk.eps_small])
    have hsource : {z : Cylinder | z.2 ∈ uIcc (f z.1) 3} ⊆ nk.map.source := by
      intro z hz
      change z.2 ∈ uIcc (f z.1) 3 at hz
      rw [uIcc_of_le (by linarith [(abs_lt.mp (hfsmall z.1)).2])] at hz
      exact nk.domain ⟨mem_univ _, by linarith [hz.1, (abs_lt.mp (hfsmall z.1)).1],
        hz.2.trans_lt hlen⟩
    obtain ⟨A, hA, hformula, hrange, hcompact, _⟩ :=
      DifferentialGeometry.Topology.exists_graphBand_partialDiffeomorph nk.map f
        (fun _ => 3) hf contMDiff_const (fun q => by linarith [(abs_lt.mp (hfsmall q)).2])
        hsource
    have hzero (q) : A (q, 0) = nk.map (q, f q) := by rw [hformula]; simp
    have hone (q) : A (q, 1) = nk.map (q, 3) := by rw [hformula]; simp
    have hB : A '' (univ ×ˢ Icc (0 : ℝ) 1) = B := by
      rw [hrange]
      congr 1
      ext z
      change (z.2 ∈ uIcc (f z.1) 3) ↔ f z.1 ≤ z.2 ∧ z.2 ≤ 3
      rw [uIcc_of_le (by linarith [(abs_lt.mp (hfsmall z.1)).2]), mem_Icc]
    have hlen4 : (4 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) nk'.eps_pos).mpr (by linarith [nk'.eps_small])
    have hSclosed : IsClosed S := by
      apply IsCompact.isClosed
      apply isCompact_range
      exact nk'.map.contMDiffOn_toFun.continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const)
        (fun q => nk'.domain ⟨mem_univ _, by constructor <;>
          linarith [(abs_le.mp ha).1, (abs_le.mp ha).2]⟩)
    have hface (t : ℝ) : A '' (univ ×ˢ ({t} : Set ℝ)) = range (fun q => A (q, t)) := by
      ext y
      constructor
      · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
        have : s = t := hs
        subst s
        exact ⟨q, rfl⟩
      · rintro ⟨q, rfl⟩
        exact ⟨(q, t), ⟨mem_univ _, rfl⟩, rfl⟩
    have hfrontA : frontier W = A '' (univ ×ˢ ({0} : Set ℝ)) ∪ S := by
      rw [hface, show (fun q => A (q, 0)) = (fun q => nk.map (q, f q)) from funext hzero]
      exact hfront
    have havoid : Disjoint S (A '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
      rw [hB, disjoint_left]
      intro x hxS hxB
      exact hmeet ⟨x, hxB, hxS⟩
    have hseed : (A '' (univ ×ˢ Ioo (0 : ℝ) 1) ∩ Wᶜ).Nonempty := by
      obtain ⟨δ, hδ, houtside⟩ := hout
      let t := min δ 1 / 2
      have ht : 0 < t := by dsimp only [t]; positivity
      have htδ : t < δ := by dsimp only [t]; linarith [min_le_left δ 1]
      have ht3 : t < 3 := by dsimp only [t]; linarith [min_le_right δ 1]
      refine ⟨nk.map (nk.center, t), ⟨(nk.center, t / 3),
        ⟨mem_univ _, by constructor <;> linarith⟩, ?_⟩, houtside t ht htδ⟩
      rw [hformula, hfzero]
      congr 1
      exact Prod.ext rfl (show 0 + (3 - 0) * (t / 3) = t by ring)
    obtain ⟨hinter, hreg, hnewfront⟩ := A.toOpenPartialHomeomorph.closed_cylinder_advance
      (by norm_num : (0 : ℝ) < 1) hA hregular hSclosed hfrontA havoid hseed
    change A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W =
      A '' (univ ×ˢ ({0} : Set ℝ)) at hinter
    change closure (interior (A '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ W)) =
      A '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ W at hreg
    change frontier (A '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ W) =
      S ∪ A '' (univ ×ˢ ({1} : Set ℝ)) at hnewfront
    refine ⟨A, hA, fun q t => hformula (q, t), hzero, hone, hcompact, ?_, ?_, ?_, ?_⟩
    · rw [hinter, hface]
      congr 1
      exact funext hzero
    · simpa only [union_comm] using hreg
    · rw [hface] at hnewfront
      have he : (fun q => A (q, 1)) = (fun q => nk.map (q, 3)) := funext hone
      rw [he, union_comm (A '' (univ ×ˢ Icc (0 : ℝ) 1)) W] at hnewfront
      exact hnewfront
    · rintro x ⟨⟨q, t⟩, ht, rfl⟩
      have htB : nk.map (q, t) ∈ B :=
        ⟨(q, t), ⟨by linarith [(abs_lt.mp (hfsmall q)).2, ht.2.1], by linarith [ht.2.2]⟩, rfl⟩
      refine ⟨hB.symm ▸ htB, ?_⟩
      intro hxW
      have hl := hinter ▸ (show nk.map (q, t) ∈ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W from
        ⟨hB.symm ▸ htB, hxW⟩)
      rw [hface] at hl
      obtain ⟨z, hz⟩ := hl
      have hz' : nk.map (z, f z) = nk.map (q, t) := (hzero z).symm.trans hz
      have he := nk.map.injOn
        (nk.domain ⟨mem_univ _, by constructor <;> linarith [(abs_lt.mp (hfsmall z)).1,
          (abs_lt.mp (hfsmall z)).2]⟩)
        (nk.domain ⟨mem_univ _, by constructor <;> linarith [ht.2.1, ht.2.2]⟩) hz'
      have hh := congrArg Prod.snd he
      linarith [(abs_lt.mp (hfsmall z)).2, ht.2.1]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialFrontierStep.lean ======
