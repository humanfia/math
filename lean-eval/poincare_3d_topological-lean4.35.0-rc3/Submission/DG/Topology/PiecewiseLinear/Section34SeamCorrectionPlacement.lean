-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionPlacementArcs.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionPlacement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CircleFourPoints
import Submission.DG.Topology.PiecewiseLinear.RectangleArcPair
import Submission.DG.Topology.PiecewiseLinear.Section34PlanarDiskBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionPlacementArcs.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem concat_with_half_images
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc 0 1) A) (hβ : IsPLHomeomorphOn β (Icc 0 1) B)
    (hjoin : β 0 = α 1) (hAB : A ∩ B = {α 1}) :
    ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) (A ∪ B) ∧
      γ 0 = α 0 ∧ γ (1 / 2) = α 1 ∧ γ 1 = β 1 ∧
      γ '' Icc (0 : ℝ) (1 / 2) = A ∧ γ '' Icc (1 / 2 : ℝ) 1 = B := by
  have h₀ := isPLHomeomorphOn_mul_add_Icc (two_pos : (0 : ℝ) < 2)
    (show (2 : ℝ) * 0 + 0 = 0 by ring) (show (2 : ℝ) * (1 / 2) + 0 = 1 by ring)
  have h₁ := isPLHomeomorphOn_mul_add_Icc (two_pos : (0 : ℝ) < 2)
    (show (2 : ℝ) * (1 / 2) + -1 = 0 by ring) (show (2 : ℝ) * 1 + -1 = 1 by ring)
  have hfirst := h₀.trans hα
  have hsecond := h₁.trans hβ
  have hinter : Icc (0 : ℝ) (1 / 2) ∩ Icc (1 / 2) 1 = {1 / 2} := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, h₀⟩, h₁, -⟩
      exact le_antisymm h₀ h₁
    · rintro rfl
      norm_num
  obtain ⟨γ, hγ, hleft, hright⟩ := exists_isPLHomeomorphOn_union
    isHPolytope_Icc.isPolyhedron isHPolytope_Icc.isPolyhedron hfirst hsecond
    (by
      rw [hinter]
      rintro t rfl
      simpa using hjoin.symm)
    (by
      rw [hinter, hAB]
      rintro y rfl
      exact ⟨1 / 2, rfl, by norm_num⟩)
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hγ
  refine ⟨γ, hγ, ?_, ?_, ?_, hleft.image_eq.trans hfirst.image_eq,
    hright.image_eq.trans hsecond.image_eq⟩
  · simpa using hleft (by norm_num : (0 : ℝ) ∈ Icc 0 (1 / 2))
  · simpa using hleft (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2))
  · have h := hright (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1)
    norm_num [Function.comp_apply] at h
    exact h

theorem exists_seam_arc_and_disjoint_compensation_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} {δ ε : ℝ → E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1) (hAB : A ∩ B = {δ 0, δ 1}) :
    ∃ γ : ℝ → E,
      IsPLHomeomorphOn γ (Icc 0 1) (ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4)) ∧
      γ 0 = ε (1 / 4) ∧ γ (1 / 2) = δ 0 ∧ γ 1 = δ (1 / 4) ∧
      γ '' Icc (0 : ℝ) (1 / 2) = ε '' Icc (0 : ℝ) (1 / 4) ∧
      γ '' Icc (1 / 2 : ℝ) 1 = δ '' Icc (0 : ℝ) (1 / 4) ∧
      Disjoint (γ '' Icc (0 : ℝ) 1) (δ '' Icc (1 / 2 : ℝ) (3 / 4)) ∧
      δ 1 ∉ γ '' Icc (0 : ℝ) 1 ∧
      Disjoint (δ '' Icc (1 / 2 : ℝ) (3 / 4)) ({δ 0, δ 1} : Set E) := by
  have hδs := isPLHomeomorphOn_comp_mul_add_Icc hδ (a := 0) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hεs := isPLHomeomorphOn_comp_mul_add_Icc hε (a := 0) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hδin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) : t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hδmid {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) : t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hcross {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (heq : ε s = δ t) : t = 0 ∨ t = 1 := by
    have hm := hAB.subset ⟨hδ.bijOn.mapsTo ht, heq ▸ hε.bijOn.mapsTo hs⟩
    rcases hm with h | h
    · exact Or.inl (hδ.bijOn.injOn ht (by norm_num) h)
    · exact Or.inr (hδ.bijOn.injOn ht (by norm_num) h)
  have hinter : ε '' Icc (0 : ℝ) (1 / 4) ∩ δ '' Icc (0 : ℝ) (1 / 4) = {δ 0} := by
    apply Subset.antisymm
    · rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
      rcases hcross (hδin hs) (hδin ht) heq.symm with h | h
      · exact heq.symm.trans (congrArg δ h)
      · linarith [ht.2]
    · rintro z rfl
      exact ⟨⟨0, by norm_num, hεzero⟩, ⟨0, by norm_num, rfl⟩⟩
  obtain ⟨γ, hγ, hγzero, hγmid, hγone, hγleft, hγright⟩ := concat_with_half_images
    (isPLHomeomorphOn_comp_one_sub hεs) hδs (by simpa using hεzero.symm)
    (by simpa [hεzero] using hinter)
  refine ⟨γ, hγ, ?_, ?_, ?_, hγleft, hγright, ?_, ?_, ?_⟩
  · simpa using hγzero
  · simpa [hεzero] using hγmid
  · simpa using hγone
  · rw [hγ.image_eq]
    apply disjoint_left.mpr
    rintro z (hz | hz) ⟨t, ht, rfl⟩
    · obtain ⟨s, hs, heq⟩ := hz
      rcases hcross (hδin hs) (hδmid ht) heq with h | h <;> linarith [ht.1, ht.2]
    · obtain ⟨s, hs, heq⟩ := hz
      have he := hδ.bijOn.injOn (hδin hs) (hδmid ht) heq
      linarith [hs.2, ht.1]
  · rw [hγ.image_eq]
    rintro (⟨t, ht, heq⟩ | ⟨t, ht, heq⟩)
    · have he := hε.bijOn.injOn (hδin ht) (by norm_num) (heq.trans hεone.symm)
      linarith [ht.2]
    · have he := hδ.bijOn.injOn (hδin ht) (by norm_num) heq
      linarith [ht.2]
  · apply disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ (h | h)
    · have he := hδ.bijOn.injOn (hδmid ht) (by norm_num) h
      linarith [ht.1]
    · have he := hδ.bijOn.injOn (hδmid ht) (by norm_num) h
      linarith [ht.2]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionPlacementArcs.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionPlacement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem square_frontier_mem {p : ℝ × ℝ} :
    p ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↔
      (p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ ({0, 1} : Set ℝ)) ∨
        (p.1 ∈ ({0, 1} : Set ℝ) ∧ p.2 ∈ Icc (0 : ℝ) 1) := by
  rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc (zero_le_one' ℝ)]
  rfl

theorem IsPLHomeomorphOn.image_vertical_subarc_mem_nhdsWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {θ : ℝ × ℝ → E} {P B : Set E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) P)
    (hB : θ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = B)
    {r s a b : ℝ} (hr : r ∈ ({0, 1} : Set ℝ)) (has : a < s) (hsb : s < b)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    θ '' ({r} ×ˢ Icc a b) ∈ 𝓝[B] (θ (r, s)) := by
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let τ := Function.invFunOn θ Q
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans has.le, hsb.le.trans hb⟩
  have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
  have hleft : τ (θ (r, s)) = (r, s) := hθ.bijOn.invOn_invFunOn.1 ⟨hrI, hs⟩
  have hBP : B ⊆ P := by
    rw [← hB]
    exact (image_mono isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset).trans
      hθ.image_eq.subset
  have hyp : θ (r, s) ∈ B := hB.subset ⟨(r, s), square_frontier_mem.mpr (Or.inr ⟨hr, hs⟩), rfl⟩
  have hcont := (hθ.symm.isPiecewiseAffineOn.continuousOn.mono hBP) _ hyp
  have hopen : IsOpen {p : ℝ × ℝ | |p.1 - r| < 1 / 2 ∧ p.2 ∈ Ioo a b} :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
      continuous_const).inter (isOpen_Ioo.preimage continuous_snd)
  have hmem : τ (θ (r, s)) ∈ {p : ℝ × ℝ | |p.1 - r| < 1 / 2 ∧ p.2 ∈ Ioo a b} := by
    rw [hleft]
    exact ⟨by norm_num, has, hsb⟩
  filter_upwards [hcont.preimage_mem_nhdsWithin (hopen.mem_nhds hmem),
    self_mem_nhdsWithin] with y hy hyB
  obtain ⟨p, hp, rfl⟩ := hB.symm.subset hyB
  have hpQ : p ∈ Q := isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset hp
  change |(τ (θ p)).1 - r| < 1 / 2 ∧ (τ (θ p)).2 ∈ Ioo a b at hy
  have hpInv : τ (θ p) = p := hθ.bijOn.invOn_invFunOn.1 hpQ
  rw [hpInv] at hy
  have hpedge : p.1 ∈ ({0, 1} : Set ℝ) := by
    rcases square_frontier_mem.mp hp with h | h
    · rcases h.2 with hzero | hone
      · have he : p.2 = 0 := hzero
        linarith [hy.2.1]
      · have he : p.2 = 1 := hone
        linarith [hy.2.2]
    · exact h.1
  have hpr : p.1 = r := by
    rcases hpedge with hpzero | hpone <;> rcases hr with hrzero | hrone
    · exact hpzero.trans hrzero.symm
    · have he : p.1 - r = -1 := by rw [hpzero, hrone]; norm_num
      rw [he] at hy
      norm_num at hy
    · have he : p.1 - r = 1 := by rw [hpone, hrzero]; norm_num
      rw [he] at hy
      norm_num at hy
    · exact hpone.trans hrone.symm
  exact ⟨p, ⟨hpr, hy.2.1.le, hy.2.2.le⟩, rfl⟩

theorem IsPLHomeomorphOn.image_horizontal_subarc_mem_nhdsWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {θ : ℝ × ℝ → E} {P B : Set E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) P)
    (hB : θ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = B)
    {r s a b : ℝ} (hr : r ∈ ({0, 1} : Set ℝ)) (has : a < s) (hsb : s < b)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    θ '' (Icc a b ×ˢ {r}) ∈ 𝓝[B] (θ (s, r)) := by
  have hswap : IsPLHomeomorphOn (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      isPLBall_unit_square.isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope
        (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap
        (isHPolytope_Icc.prod isHPolytope_Icc))
      ⟨fun _ hp => ⟨hp.2, hp.1⟩, Prod.swap_injective.injOn,
        fun p hp => ⟨p.swap, ⟨hp.2, hp.1⟩, Prod.swap_swap p⟩⟩
  have hswapFront : Prod.swap '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hswap.image_frontier rfl isPLBall_unit_square.isPolyhedron.isClosed
      isPLBall_unit_square.isPolyhedron.isClosed
  have hB' : (θ ∘ Prod.swap) '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = B := by
    rw [image_comp, hswapFront, hB]
  have h := (hswap.trans hθ).image_vertical_subarc_mem_nhdsWithin hB' hr has hsb ha hb
  change (θ ∘ Prod.swap) '' ({r} ×ˢ Icc a b) ∈ 𝓝[B] (θ (s, r)) at h
  simpa only [image_comp, image_swap_prod] using h

open Classical in
theorem exists_seam_correction_rectangle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {A B : Set E} {δ ε : ℝ → E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1)
    (hcover : A ∪ B = (boundaryComplex 2 K).space) (hAB : A ∩ B = {δ 0, δ 1}) :
    ∃ (θ : ℝ × ℝ → E) (r s : ℝ),
      IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K.space ∧
      θ (1 / 2, 0) = δ 0 ∧
      θ '' (Icc (0 : ℝ) 1 ×ˢ {0}) =
        ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4) ∧
      θ '' (Icc (0 : ℝ) (1 / 2) ×ˢ {0}) = ε '' Icc (0 : ℝ) (1 / 4) ∧
      θ '' (Icc (1 / 2 : ℝ) 1 ×ˢ {0}) = δ '' Icc (0 : ℝ) (1 / 4) ∧
      θ '' (Icc (0 : ℝ) 1 ×ˢ {1}) = δ '' Icc (1 / 2 : ℝ) (3 / 4) ∧
      Disjoint (θ '' (Icc (0 : ℝ) 1 ×ˢ {1})) ({δ 0, δ 1} : Set E) ∧
      θ '' (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ {0}) ∈
        𝓝[(boundaryComplex 2 K).space] (δ 0) ∧
      r ∈ ({0, 1} : Set ℝ) ∧ s ∈ Ioo (0 : ℝ) 1 ∧ θ (r, s) = δ 1 ∧
      θ '' ({r} ×ˢ Icc (s / 2) ((s + 1) / 2)) ∈
        𝓝[(boundaryComplex 2 K).space] (δ 1) := by
  obtain ⟨γ, hγ, -, hγmid, -, hγleft, hγright, hdis, hybot, hdisEnds⟩ :=
    exists_seam_arc_and_disjoint_compensation_arc hδ hε hεzero hεone hAB
  have hAK : A ⊆ (boundaryComplex 2 K).space := hcover ▸ subset_union_left
  have hBK : B ⊆ (boundaryComplex 2 K).space := hcover ▸ subset_union_right
  have hsmall : Icc (0 : ℝ) (1 / 4) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hmid : Icc (1 / 2 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hfirst : γ '' Icc (0 : ℝ) 1 ⊆ (boundaryComplex 2 K).space := by
    rw [hγ.image_eq]
    exact union_subset ((image_mono hsmall).trans (hε.image_eq.subset.trans hBK))
      ((image_mono hsmall).trans (hδ.image_eq.subset.trans hAK))
  have hlast : δ '' Icc (1 / 2 : ℝ) (3 / 4) ⊆ (boundaryComplex 2 K).space :=
    (image_mono hmid).trans (hδ.image_eq.subset.trans hAK)
  have hlastBall : IsPLBall 1 (δ '' Icc (1 / 2 : ℝ) (3 / 4)) :=
    (isPLBall_Icc (by norm_num : (1 / 2 : ℝ) < 3 / 4)).of_isPLHomeomorphOn
      (hδ.restrict isHPolytope_Icc.isPolyhedron hmid)
  obtain ⟨θ, hθ, hbottom, htop⟩ := exists_isPLHomeomorphOn_rectangle_map_ends
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) K hK
    hfirst hlastBall hlast hdis (by rw [hγ.image_eq]; exact hγ)
  have hbottomImage : θ '' (Icc (0 : ℝ) 1 ×ˢ {0}) = γ '' Icc (0 : ℝ) 1 := by
    rw [prod_singleton, image_image]
    exact image_congr hbottom
  have hbottomSub (I : Set ℝ) (hI : I ⊆ Icc (0 : ℝ) 1) :
      θ '' (I ×ˢ {0}) = γ '' I := by
    rw [prod_singleton, image_image]
    exact image_congr (fun t ht => hbottom t (hI ht))
  have hbd : θ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      (boundaryComplex 2 K).space := by
    obtain ⟨q, hq⟩ := isPLBall_unit_square
    rw [← hq.image_stdSimplexBoundary_eq_frontier_real_prod, ← image_comp]
    exact (hq.trans hθ).image_stdSimplexBoundary_eq_boundaryComplex K rfl
  have hyK := hAK (hδ.bijOn.mapsTo (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
  obtain ⟨p, hp, hpY⟩ := hbd.symm.subset hyK
  have hpQ := isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset hp
  have hpzero : p.2 ≠ 0 := by
    intro h
    apply hybot
    rw [← hbottomImage]
    exact ⟨p, ⟨hpQ.1, h⟩, hpY⟩
  have hpone : p.2 ≠ 1 := by
    intro h
    apply (disjoint_left.mp hdisEnds) ?_ (by simp : δ 1 ∈ ({δ 0, δ 1} : Set E))
    rw [← htop]
    exact ⟨p, ⟨hpQ.1, h⟩, hpY⟩
  have hs : p.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hpQ.2.1 hpzero.symm, lt_of_le_of_ne hpQ.2.2 hpone⟩
  have hr : p.1 ∈ ({0, 1} : Set ℝ) := by
    rcases square_frontier_mem.mp hp with h | h
    · exact False.elim (h.2.elim hpzero hpone)
    · exact h.1
  have hcore : θ (1 / 2, 0) = δ 0 := (hbottom _ (by norm_num)).trans hγmid
  refine ⟨θ, p.1, p.2, hθ, hcore, hbottomImage.trans hγ.image_eq,
    (hbottomSub _ (Icc_subset_Icc le_rfl (by norm_num))).trans hγleft,
    (hbottomSub _ (Icc_subset_Icc (by norm_num) le_rfl)).trans hγright, htop,
    htop.symm ▸ hdisEnds, ?_, hr, hs, hpY, ?_⟩
  · rw [← hcore]
    exact hθ.image_horizontal_subarc_mem_nhdsWithin hbd (by simp) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [← hpY]
    exact hθ.image_vertical_subarc_mem_nhdsWithin hbd hr (by linarith [hs.1])
      (by linarith [hs.2]) (by linarith [hs.1]) (by linarith [hs.2])

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionPlacement.lean ======
