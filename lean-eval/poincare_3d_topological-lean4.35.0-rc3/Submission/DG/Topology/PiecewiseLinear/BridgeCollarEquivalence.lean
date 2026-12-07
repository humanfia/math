-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CollarCoreShrinking.lean, DifferentialGeometry/Topology/PiecewiseLinear/CollarShellExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeCollarSweep.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeCollarEquivalence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BicollarBands
import Submission.DG.Topology.PiecewiseLinear.CollarNeighborhood
import Submission.DG.Topology.PiecewiseLinear.FrontierBoundary
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.BridgeDiskArc
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphTopology
import Submission.DG.Topology.PiecewiseLinear.BridgeArcShrinking

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CollarCoreShrinking.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem isPLHomeomorphOn_collar_shift :
    IsPLHomeomorphOn (fun t : ℝ => 1 + t / 2) (Icc 0 2) (Icc 1 2) := by
  have hpl : IsPiecewiseAffineOn (fun t : ℝ => 1 + t / 2) (Icc 0 2) := by
    convert isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.const ℝ ℝ (1 : ℝ) + (1 / 2 : ℝ) • AffineMap.id ℝ ℝ)
      (isHPolytope_Icc (a := (0 : ℝ)) (b := 2)) using 1
    ext t
    simp [div_eq_mul_inv, mul_comm]
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron hpl
  refine ⟨fun t ht => ?_, fun s _ t _ hst => ?_, fun t ht => ?_⟩
  · constructor <;> linarith [ht.1, ht.2]
  · linarith
  · refine ⟨2 * (t - 1), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    ring

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_collar_core
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {W : Set E} {c : E × ℝ → E}
    (hc : IsPLHomeomorphOn c ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 2) W)
    (hWK : W ⊆ K.space)
    (hbottom : ∀ x ∈ (boundaryComplex 3 K).space, c (x, 0) = x) :
    ∃ s : E → E,
      IsPLHomeomorphOn s K.space
        (K.space \ c '' ((boundaryComplex 3 K).space ×ˢ Ico (0 : ℝ) 1)) ∧
      EqOn s id (K.space \ W) ∧
      ∀ x ∈ (boundaryComplex 3 K).space, ∀ t ∈ Icc (0 : ℝ) 2,
        s (c (x, t)) = c (x, 1 + t / 2) := by
  let L := boundaryComplex 3 K
  let _ : Finite L.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hL : IsCombinatorialManifold 2 L := isCombinatorialManifold_boundaryComplex K hK
  have hS : IsPolyhedron L.space := isPolyhedron_space L
  have hP : IsPolyhedron (L.space ×ˢ Icc (0 : ℝ) 2) :=
    hS.prod isHPolytope_Icc.isPolyhedron
  have hW : IsPolyhedron W := by
    rw [← hc.image_eq]
    exact hP.image_of_isPiecewiseAffineOn hc.isPiecewiseAffineOn hc.bijOn.injOn
  let R := closure (K.space \ W)
  have hR : IsPolyhedron R := (isPolyhedron_space K).closure_sdiff hW
  have hRK : R ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hnhds := hc.mem_nhdsSetWithin_boundaryComplex K hK (by norm_num) hWK hbottom
  have hseam : W ∩ R ⊆ c '' (L.space ×ˢ {(2 : ℝ)}) := by
    rintro y ⟨hyW, hyR⟩
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hc.bijOn.surjOn hyW
    by_cases ht2 : t = 2
    · exact ⟨(x, t), ⟨hx, ht2⟩, rfl⟩
    have hyn : W ∈ 𝓝[K.space] c (x, t) := by
      by_cases ht0 : t = 0
      · subst t
        rw [hbottom x hx]
        obtain ⟨O, hO, hSO, hOW⟩ := mem_nhdsSetWithin.mp hnhds
        exact mem_nhdsWithin.mpr ⟨O, hO, hSO hx, hOW⟩
      · exact hc.mem_nhdsWithin_of_mem_prod_Ioo hK hL (by norm_num) hWK
          ⟨hx, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht2⟩
    obtain ⟨O, hO, hyO, hOW⟩ := mem_nhdsWithin.mp hyn
    obtain ⟨z, hzO, hz⟩ := mem_closure_iff.mp hyR O hO hyO
    exact (hz.2 (hOW ⟨hzO, hz.1⟩)).elim
  let V := c '' (L.space ×ˢ Icc (1 : ℝ) 2)
  have hsub : L.space ×ˢ Icc (1 : ℝ) 2 ⊆ L.space ×ˢ Icc (0 : ℝ) 2 :=
    prod_mono subset_rfl (fun _ ht => ⟨le_trans (by norm_num) ht.1, ht.2⟩)
  have hVW : V ⊆ W := (image_mono hsub).trans hc.image_eq.subset
  let f := c ∘ Prod.map id (fun t : ℝ => 1 + t / 2) ∘
    Function.invFunOn c (L.space ×ˢ Icc (0 : ℝ) 2)
  have hf : IsPLHomeomorphOn f W V := hc.symm.trans
    ((hS.isPLHomeomorphOn_id.prodMap isPLHomeomorphOn_collar_shift).trans
      (hc.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsub))
  have hfc : ∀ x ∈ L.space, ∀ t ∈ Icc (0 : ℝ) 2,
      f (c (x, t)) = c (x, 1 + t / 2) := by
    intro x hx t ht
    change c (Prod.map id (fun t : ℝ => 1 + t / 2)
      (Function.invFunOn c (L.space ×ˢ Icc (0 : ℝ) 2) (c (x, t)))) = _
    rw [hc.bijOn.invOn_invFunOn.1 (show (x, t) ∈
      (boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 2 from ⟨hx, ht⟩)]
    rfl
  have hfix : EqOn f id (W ∩ R) := by
    intro y hy
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hseam hy
    have ht2 : t = 2 := ht
    subst t
    rw [hfc x hx 2 (by norm_num)]
    norm_num
  have hmeet : f '' (W ∩ R) = V ∩ R := by
    rw [hfix.image_eq, image_id]
    apply Subset.antisymm
    · intro y hy
      refine ⟨?_, hy.2⟩
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hseam hy
      exact ⟨(x, t), ⟨hx, by rw [show t = 2 from ht]; norm_num⟩, rfl⟩
    · exact fun _ hy => ⟨hVW hy.1, hy.2⟩
  have hcover : W ∪ R = K.space := by
    apply Subset.antisymm (union_subset hWK hRK)
    intro y hy
    by_cases hyW : y ∈ W
    · exact Or.inl hyW
    · exact Or.inr (subset_closure ⟨hy, hyW⟩)
  have htarget : V ∪ R = K.space \ c '' (L.space ×ˢ Ico (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro y (hyV | hyR)
      · refine ⟨hWK (hVW hyV), ?_⟩
        obtain ⟨z, hz, rfl⟩ := hyV
        rintro ⟨w, hw, hwz⟩
        have heq := hc.bijOn.injOn ⟨hw.1, hw.2.1, hw.2.2.le.trans (by norm_num)⟩
          (hsub hz) hwz
        have := congrArg Prod.snd heq
        linarith [hw.2.2, hz.2.1]
      · refine ⟨hRK hyR, ?_⟩
        rintro ⟨z, hz, rfl⟩
        have hzP : z ∈ L.space ×ˢ Icc (0 : ℝ) 2 :=
          ⟨hz.1, hz.2.1, hz.2.2.le.trans (by norm_num)⟩
        obtain ⟨w, hw, hwz⟩ := hseam ⟨hc.bijOn.mapsTo hzP, hyR⟩
        have hwP : w ∈ L.space ×ˢ Icc (0 : ℝ) 2 :=
          ⟨hw.1, by rw [show w.2 = 2 from hw.2]; norm_num⟩
        have heq := congrArg Prod.snd (hc.bijOn.injOn hwP hzP hwz)
        have hw2 : w.2 = 2 := hw.2
        linarith [hz.2.2]
    · rintro y ⟨hyK, hycut⟩
      by_cases hyW : y ∈ W
      · left
        obtain ⟨z, hz, rfl⟩ := hc.bijOn.surjOn hyW
        refine ⟨z, ⟨hz.1, ?_, hz.2.2⟩, rfl⟩
        by_contra hz1
        exact hycut ⟨z, ⟨hz.1, hz.2.1, lt_of_not_ge hz1⟩, rfl⟩
      · exact Or.inr (subset_closure ⟨hyK, hyW⟩)
  have hs := hf.piecewise hR.isPLHomeomorphOn_id hW hR hfix hmeet
  rw [hcover, htarget] at hs
  refine ⟨W.piecewise f id, hs, ?_, ?_⟩
  · exact fun y hy => W.piecewise_eq_of_notMem f id hy.2
  · intro x hx t ht
    rw [W.piecewise_eq_of_mem f id (hc.bijOn.mapsTo ⟨hx, ht⟩)]
    exact hfc x hx t ht

theorem IsPLBall.exists_isPLHomeomorphOn_collar_core
    (hdim : Module.finrank ℝ E = 3) {C W : Set E} (hC : IsPLBall 3 C)
    {c : E × ℝ → E} (hc : IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W)
    (hWC : W ⊆ C) (hbottom : ∀ x ∈ frontier C, c (x, 0) = x) :
    ∃ s : E → E,
      IsPLHomeomorphOn s C (C \ c '' (frontier C ×ˢ Ico (0 : ℝ) 1)) ∧
      IsPLBall 3 (C \ c '' (frontier C ×ˢ Ico (0 : ℝ) 1)) ∧
      frontier (C \ c '' (frontier C ×ˢ Ico (0 : ℝ) 1)) =
        c '' (frontier C ×ˢ {(1 : ℝ)}) ∧
      EqOn s id (C \ W) ∧
      ∀ x ∈ frontier C, ∀ t ∈ Icc (0 : ℝ) 2,
        s (c (x, t)) = c (x, 1 + t / 2) := by
  classical
  let _ : DecidableEq E := Classical.decEq _
  obtain ⟨K, hKfin, hKspace⟩ := hC.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 3 K.space := hKspace.symm ▸ hC
  have hboundary : (boundaryComplex 3 K).space = frontier C := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary, hKspace]
  have hcK : IsPLHomeomorphOn c ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 2) W := by
    rw [hboundary]
    exact hc
  obtain ⟨s, hs, hsid, hsc⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_collar_core K hcK
      (by rw [hKspace]; exact hWC) (by rw [hboundary]; exact hbottom)
  simp only [hKspace, hboundary] at hs hsid hsc
  have hD := hC.of_isPLHomeomorphOn hs
  refine ⟨s, hs, hD, ?_, hsid, hsc⟩
  rw [← hs.image_frontier rfl hC.isPolyhedron.isClosed hD.isPolyhedron.isClosed]
  have hsc0 : ∀ x ∈ frontier C, s x = c (x, 1) := by
    intro x hx
    have h := hsc x hx 0 (by norm_num)
    simpa only [hbottom x hx, zero_div, add_zero] using h
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(x, 1), ⟨hx, rfl⟩, (hsc0 x hx).symm⟩
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht1 : t = 1 := ht
    subst t
    exact ⟨x, hx, hsc0 x hx⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CollarCoreShrinking.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CollarShellExtension.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem collar_shell_cover_and_inter {C S W : Set E3} {c : E3 × ℝ → E3}
    (hc : IsPLHomeomorphOn c (S ×ˢ Icc (0 : ℝ) 2) W) (hWC : W ⊆ C) :
    c '' (S ×ˢ Icc (0 : ℝ) 1) ∪ (C \ c '' (S ×ˢ Ico (0 : ℝ) 1)) = C ∧
      c '' (S ×ˢ Icc (0 : ℝ) 1) ∩ (C \ c '' (S ×ˢ Ico (0 : ℝ) 1)) =
        c '' (S ×ˢ {(1 : ℝ)}) := by
  have hsub : S ×ˢ Icc (0 : ℝ) 1 ⊆ S ×ˢ Icc (0 : ℝ) 2 :=
    prod_mono subset_rfl (fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩)
  have hcut : S ×ˢ Ico (0 : ℝ) 1 ⊆ S ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono subset_rfl Ico_subset_Icc_self
  constructor
  · apply Subset.antisymm
    · exact union_subset ((image_mono hsub).trans (hc.image_eq.subset.trans hWC))
        sdiff_subset
    · intro y hy
      by_cases hys : y ∈ c '' (S ×ˢ Ico (0 : ℝ) 1)
      · exact Or.inl (image_mono hcut hys)
      · exact Or.inr ⟨hy, hys⟩
  · apply Subset.antisymm
    · rintro y ⟨⟨z, hz, rfl⟩, -, hnot⟩
      have ht : z.2 = 1 := by
        apply le_antisymm hz.2.2
        by_contra h
        exact hnot ⟨z, ⟨hz.1, hz.2.1, lt_of_not_ge h⟩, rfl⟩
      exact ⟨z, ⟨hz.1, ht⟩, rfl⟩
    · rintro y ⟨z, hz, rfl⟩
      have hz1 : z.2 = 1 := hz.2
      have hzS : z ∈ S ×ˢ Icc (0 : ℝ) 1 := ⟨hz.1, by rw [hz1]; norm_num⟩
      refine ⟨⟨z, hzS, rfl⟩, hWC (hc.bijOn.mapsTo (hsub hzS)), ?_⟩
      rintro ⟨w, hw, hwz⟩
      have h := congrArg Prod.snd (hc.bijOn.injOn (hsub (hcut hw)) (hsub hzS) hwz)
      linarith [hw.2.2]

theorem exists_isPLHomeomorphOn_eq_on_collars
    {C D W Z : Set E3} (hC : IsPLBall 3 C) (hD : IsPLBall 3 D)
    {c d : E3 × ℝ → E3}
    (hc : IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W)
    (hd : IsPLHomeomorphOn d (frontier D ×ˢ Icc (0 : ℝ) 2) Z)
    (hWC : W ⊆ C) (hZD : Z ⊆ D)
    (hc0 : ∀ x ∈ frontier C, c (x, 0) = x)
    (hd0 : ∀ y ∈ frontier D, d (y, 0) = y)
    {b : E3 → E3} (hb : IsPLHomeomorphOn b (frontier C) (frontier D)) :
    ∃ F : E3 → E3, IsPLHomeomorphOn F C D ∧ EqOn F b (frontier C) ∧
      ∀ x ∈ frontier C, ∀ t ∈ Icc (0 : ℝ) 1, F (c (x, t)) = d (b x, t) := by
  classical
  obtain ⟨-, -, hCcore, hCfront, -, -⟩ :=
    hC.exists_isPLHomeomorphOn_collar_core (by simp) hc hWC hc0
  obtain ⟨-, -, hDcore, hDfront, -, -⟩ :=
    hD.exists_isPLHomeomorphOn_collar_core (by simp) hd hZD hd0
  let P := c '' (frontier C ×ˢ Icc (0 : ℝ) 1)
  let Q := d '' (frontier D ×ˢ Icc (0 : ℝ) 1)
  let K := C \ c '' (frontier C ×ˢ Ico (0 : ℝ) 1)
  let L := D \ d '' (frontier D ×ˢ Ico (0 : ℝ) 1)
  have hCbd := hC.isPLSphere_frontier.isPolyhedron
  have hDbd := hD.isPLSphere_frontier.isPolyhedron
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 2 :=
    fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hcP := hc.restrict (hCbd.prod isHPolytope_Icc.isPolyhedron)
    (prod_mono subset_rfl hsub)
  have hdQ := hd.restrict (hDbd.prod isHPolytope_Icc.isPolyhedron)
    (prod_mono subset_rfl hsub)
  let f := d ∘ Prod.map b id ∘ Function.invFunOn c (frontier C ×ˢ Icc (0 : ℝ) 1)
  have hf : IsPLHomeomorphOn f P Q := hcP.symm.trans
    ((hb.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hdQ)
  have hfc : ∀ x ∈ frontier C, ∀ t ∈ Icc (0 : ℝ) 1,
      f (c (x, t)) = d (b x, t) := by
    intro x hx t ht
    change d (Prod.map b id
      (Function.invFunOn c (frontier C ×ˢ Icc (0 : ℝ) 1) (c (x, t)))) = _
    rw [hcP.bijOn.invOn_invFunOn.1
      (show (x, t) ∈ frontier C ×ˢ Icc (0 : ℝ) 1 from ⟨hx, ht⟩)]
    rfl
  have hP : IsPolyhedron P :=
    (hCbd.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hcP.isPiecewiseAffineOn hcP.bijOn.injOn
  obtain ⟨hcoverC, hmeetC⟩ := collar_shell_cover_and_inter hc hWC
  obtain ⟨hcoverD, hmeetD⟩ := collar_shell_cover_and_inter hd hZD
  have hKfrontP : frontier K ⊆ P := by
    rw [hCfront]
    exact image_mono (prod_mono subset_rfl (singleton_subset_iff.mpr (by norm_num)))
  have hfrontmap : f '' frontier K = frontier L := by
    rw [hCfront, hDfront]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
      have ht1 : t = 1 := ht
      subst t
      exact ⟨(b x, 1), ⟨hb.bijOn.mapsTo hx, rfl⟩,
        (hfc x hx 1 (by norm_num)).symm⟩
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have ht1 : t = 1 := ht
      subst t
      obtain ⟨x, hx, rfl⟩ := hb.bijOn.surjOn hy
      exact ⟨c (x, 1), ⟨(x, 1), ⟨hx, rfl⟩, rfl⟩, hfc x hx 1 (by norm_num)⟩
  have hfbd : IsPLHomeomorphOn f (frontier K) (frontier L) := by
    rw [← hfrontmap]
    exact hf.restrict hCcore.isPLSphere_frontier.isPolyhedron hKfrontP
  obtain ⟨G, hG, hGf⟩ := exists_isPLHomeomorphOn_of_frontier hCcore hDcore hfbd
  have heq : EqOn f G (P ∩ K) := by
    intro y hy
    exact (hGf (hCfront.symm.subset (hmeetC.subset hy))).symm
  have him : f '' (P ∩ K) = Q ∩ L := by
    rw [show P ∩ K = frontier K from hmeetC.trans hCfront.symm,
      hfrontmap, hDfront]
    exact hmeetD.symm
  have hF := hf.piecewise hG hP hCcore.isPolyhedron heq him
  rw [hcoverC, hcoverD] at hF
  have hFc : ∀ x ∈ frontier C, ∀ t ∈ Icc (0 : ℝ) 1,
      P.piecewise f G (c (x, t)) = d (b x, t) := by
    intro x hx t ht
    rw [P.piecewise_eq_of_mem f G (show c (x, t) ∈ P from ⟨(x, t), ⟨hx, ht⟩, rfl⟩)]
    exact hfc x hx t ht
  refine ⟨P.piecewise f G, hF, ?_, hFc⟩
  intro x hx
  have h := hFc x hx 0 (by norm_num)
  rwa [hc0 x hx, hd0 (b x) (hb.bijOn.mapsTo hx)] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CollarShellExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskTransport.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsBridgeDisk.image {C A B : Set E} {D : Set F} {a b : E}
    (h : IsBridgeDisk C A B a b) {f : E → F} (hf : IsPLHomeomorphOn f C D)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hC : IsClosed C) (hD : IsClosed D) :
    IsBridgeDisk D (f '' A) (f '' B) (f a) (f b) := by
  obtain ⟨q, hq, hBC, hbase, htrace, hq0, hq1⟩ := h
  have hB : IsPLBall 2 B := ⟨q, hq⟩
  have hfB := hf.restrict hB.isPolyhedron hBC
  refine ⟨f ∘ q, hq.trans hfB, (image_mono hBC).trans hf.image_eq.subset, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, hbase]
  · rw [← hf.image_frontier hdim hC hD,
      ← hf.bijOn.injOn.image_inter hBC hC.frontier_subset, htrace, image_comp]
  · exact congrArg f hq0
  · exact congrArg f hq1

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeCollarSweep.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsBridgeDisk.exists_isPLHomeomorphOn_to_collar_ribbon
    {C A B W : Set E} {a b : E} (h : IsBridgeDisk C A B a b) (hC : IsPolyhedron C)
    {c : E × ℝ → E} (hc : IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W)
    (hc0 : ∀ x ∈ frontier C, c (x, 0) = x)
    (htrace : B ∩ W = c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 2)) :
    ∃ e : E ≃ₜ E, IsPLHomeomorphOn e univ univ ∧ EqOn e id Cᶜ ∧
      EqOn e id (frontier C) ∧ e '' C = C ∧
      IsBridgeDisk C (e '' A) (c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1)) a b := by
  have hβ := h.isPLBall_inter_frontier
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc zero_lt_one
  have hsub : (B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1 ⊆
      frontier C ×ˢ Icc (0 : ℝ) 2 :=
    prod_mono inter_subset_right (fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩)
  have hcR := hc.restrict (hβ.isPolyhedron.prod hI.isPolyhedron) hsub
  have hR : IsPLBall 2 (c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1)) :=
    (isPLBall_two_prod hβ hI).of_isPLHomeomorphOn hcR
  have hRB : c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1) ⊆ B := by
    apply Subset.trans _ (htrace.symm.subset.trans inter_subset_left)
    exact image_mono (prod_mono subset_rfl
      (fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩))
  have hβR : B ∩ frontier C ⊆ c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1) := by
    intro x hx
    exact ⟨(x, 0), ⟨hx, by norm_num⟩, hc0 x hx.2⟩
  exact h.exists_isPLHomeomorphOn_to_subdisk hC hR hRB hβR

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeCollarSweep.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeCollarEquivalence.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_isPLHomeomorphOn_eqOn_boundary_map_bridge_arc_of_collars
    {C A B W D A' B' Z : Set E3} {a b a' b' : E3}
    (hC : IsPLBall 3 C) (hD : IsPLBall 3 D)
    (hbridge : IsBridgeDisk C A B a b) (hbridge' : IsBridgeDisk D A' B' a' b')
    {c d : E3 × ℝ → E3}
    (hc : IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W)
    (hd : IsPLHomeomorphOn d (frontier D ×ˢ Icc (0 : ℝ) 2) Z)
    (hWC : W ⊆ C) (hZD : Z ⊆ D)
    (hc0 : ∀ x ∈ frontier C, c (x, 0) = x)
    (hd0 : ∀ y ∈ frontier D, d (y, 0) = y)
    (hcB : B ∩ W = c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 2))
    (hdB : B' ∩ Z = d '' ((B' ∩ frontier D) ×ˢ Icc (0 : ℝ) 2))
    {f : E3 → E3} (hf : IsPLHomeomorphOn f (frontier C) (frontier D))
    (hfβ : f '' (B ∩ frontier C) = B' ∩ frontier D) :
    ∃ G : E3 → E3, IsPLHomeomorphOn G C D ∧ EqOn G f (frontier C) ∧ G '' A = A' := by
  obtain ⟨e, he, -, hefront, heC, hebridge⟩ :=
    hbridge.exists_isPLHomeomorphOn_to_collar_ribbon hC.isPolyhedron hc hc0 hcB
  obtain ⟨e', he', -, hefront', heD, hebridge'⟩ :=
    hbridge'.exists_isPLHomeomorphOn_to_collar_ribbon hD.isPolyhedron hd hd0 hdB
  obtain ⟨F, hF, hFf, hFcd⟩ :=
    exists_isPLHomeomorphOn_eq_on_collars hC hD hc hd hWC hZD hc0 hd0 hf
  have hFribbon : F '' (c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1)) =
      d '' ((B' ∩ frontier D) ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
      exact ⟨(f x, t), ⟨hfβ.subset ⟨x, hx, rfl⟩, ht⟩, (hFcd x hx.2 t ht).symm⟩
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hfβ.symm.subset hy
      exact ⟨c (x, t), ⟨(x, t), ⟨hx, ht⟩, rfl⟩, hFcd x hx.2 t ht⟩
  have hFarc : F '' (e '' A) = e' '' A' := by
    have hnew := hebridge.image hF rfl hC.isPolyhedron.isClosed hD.isPolyhedron.isClosed
    rw [hFribbon] at hnew
    exact hnew.arc_eq hebridge'
  have heCpl : IsPLHomeomorphOn e C C := by
    have h := he.restrict hC.isPolyhedron (subset_univ C)
    rwa [heC] at h
  have heDpl : IsPLHomeomorphOn e' D D := by
    have h := he'.restrict hD.isPolyhedron (subset_univ D)
    rwa [heD] at h
  let v := Function.invFunOn e' D
  have hleft : ∀ y ∈ D, v (e' y) = y := fun _ hy => heDpl.bijOn.invOn_invFunOn.1 hy
  have hvA : v '' (e' '' A') = A' := by
    rw [image_image]
    exact (show EqOn (v ∘ e') id A' from
      fun y hy => hleft y (hbridge'.subset hy)).image_eq.trans (image_id _)
  refine ⟨v ∘ F ∘ e, (heCpl.trans hF).trans heDpl.symm, ?_, ?_⟩
  · intro x hx
    change v (F (e x)) = f x
    rw [hefront hx, id_eq, hFf hx]
    have hy := hf.bijOn.mapsTo hx
    simpa only [hefront' hy, id_eq] using
      hleft (f x) (hD.isPolyhedron.isClosed.frontier_subset hy)
  · rw [image_comp, image_comp, hFarc, hvA]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeCollarEquivalence.lean ======
