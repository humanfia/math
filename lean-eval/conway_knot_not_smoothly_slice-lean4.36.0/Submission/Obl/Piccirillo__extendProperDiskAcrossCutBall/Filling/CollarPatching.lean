-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/CollarPatching.lean.
import Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct.Slide
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CollarBlocks

/-! Absorb finitely many local half-collars into a single bicollar. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CollarPatching

section
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E}
namespace SideChart

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.blockMap, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Patch.lean:12-13, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E} | namespace SideChart
noncomputable def blockMap (c : SideChart S K) : C(block, Attached S K) :=
  c.attachedChart.comp ⟨Subtype.val, continuous_subtype_val⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.range_blockMap, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Patch.lean:15-23, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E} | namespace SideChart
omit [T2Space E] in
theorem range_blockMap (c : SideChart S K) :
    range c.blockMap = c.attachedChart '' block := by
  ext x
  simp only [mem_range, mem_image]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.val, q.property, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.blockMap_frontier, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Patch.lean:25-38, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E} | namespace SideChart
omit [T2Space E] in
theorem blockMap_frontier (c : SideChart S K) (q : block)
    (hq : c.blockMap q ∈ frontier (range c.blockMap)) :
    ‖q.val.1‖ = 2 ∨ q.val.2 = -3 ∨ q.val.2 = 3 := by
  have hz : ‖q.val.1‖ ≤ 2 := by simpa using q.property.1
  by_contra hn
  push Not at hn
  have hi := c.attachedChart_mem_interior (by norm_num : (0 : ℝ) < 2)
    (q := q.val) (show q.val ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-3 : ℝ) 3 from
      ⟨by simpa using lt_of_le_of_ne hz hn.1,
        lt_of_le_of_ne q.property.2.1 hn.2.1.symm,
        lt_of_le_of_ne q.property.2.2 hn.2.2⟩)
  change c.attachedChart q.val ∈ interior (c.attachedChart '' block) at hi
  rw [← c.range_blockMap] at hi
  exact hq.2 hi

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.extend_block, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Patch.lean:40-52, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E} | namespace SideChart
/-- A compact coordinate change that fixes the edge of the block extends to the attached space. -/
theorem extend_block (c : SideChart S K) (g : C(block, block)) (hg : Function.Bijective g)
    (hfix : ∀ q : block, ‖q.val.1‖ = 2 ∨ q.val.2 = -3 ∨ q.val.2 = 3 → g q = q) :
    ∃ G : C(Attached S K, Attached S K), Function.Bijective G ∧
      (∀ q : block, G (c.blockMap q) = c.blockMap (g q)) ∧
      ∀ x, x ∉ range c.blockMap → G x = x := by
  let : CompactSpace block := isCompact_iff_compactSpace.mp isCompact_block
  have hi : Function.Injective c.blockMap := c.attachedChart_injective.comp Subtype.val_injective
  let d := (c.blockMap.continuous.isClosedEmbedding hi).isEmbedding.toHomeomorph
  let a := (Equiv.ofBijective g hg).toHomeomorphOfContinuousClosed g.continuous g.continuous.isClosedMap
  let b := (d.symm.trans a).trans d
  obtain ⟨H,hout,hin⟩ := Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct.extend_closed
    (isCompact_range c.blockMap.continuous).isClosed b (by
      intro x hx
      have hz : c.blockMap (d.symm x) = x.val := congrArg Subtype.val (d.apply_symm_apply x)
      change d (g (d.symm x)) = x
      rw [hfix _ (c.blockMap_frontier _ (hz.symm ▸ hx)),d.apply_symm_apply])
  refine ⟨H,H.bijective,fun z => ?_, fun _ hx => hout hx⟩
  have hz := hin (d z)
  change H (c.blockMap z) = (d (g (d.symm (d z)))).val at hz
  rw [d.symm_apply_apply] at hz
  change H (c.blockMap z) = (d (g z)).val
  exact hz

end SideChart
end

section
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.reduceWidth, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Peel.lean:9-10, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
noncomputable def reduceWidth (α β : C(S, ℝ)) : C(S, ℝ) :=
  ⟨fun s => (1 - β s) * α s, by fun_prop⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.reduceWidth_bounds, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Peel.lean:12-18, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
theorem reduceWidth_bounds (α β : C(S, ℝ))
    (hα : ∀ s, α s ∈ Icc (0 : ℝ) 1) (hβ : ∀ s, β s ∈ Icc (0 : ℝ) 1) (s : S) :
    reduceWidth α β s ∈ Icc (0 : ℝ) 1 := by
  change 0 ≤ (1 - β s) * α s ∧ (1 - β s) * α s ≤ 1
  constructor
  · exact mul_nonneg (sub_nonneg.mpr (hβ s).2) (hα s).1
  · nlinarith [mul_nonneg (hβ s).1 (hα s).1, (hα s).2]

end

section
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] {S K : Set E}
namespace SideChart
variable [T2Space E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.external_mem_block_of_beta_ne_zero, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Peel.lean:24-35, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] {S K : Set E} | namespace SideChart | variable [T2Space E]
omit [T2Space E] in
theorem external_mem_block_of_beta_ne_zero (c : SideChart S K) (β : C(S, ℝ))
    (hβ0 : ∀ s, s ∉ c.core '' ball (0 : ℂ) 2 → β s = 0)
    (s : S) (hs : β s ≠ 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    external (K := K) s t ht.1 ∈ range c.blockMap := by
  have hm : s ∈ c.core '' ball (0 : ℂ) 2 := by
    by_contra h
    exact hs (hβ0 s h)
  obtain ⟨z, hz, hzs⟩ := hm
  have hq : (z, -t) ∈ block :=
    ⟨ball_subset_closedBall hz, by constructor <;> linarith [ht.1, ht.2]⟩
  refine ⟨⟨(z, -t), hq⟩, ?_⟩
  exact (c.attachedChart_external_iff (z, -t) s t ht.1).2 ⟨hzs, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.peel, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Peel.lean:37-106, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] {S K : Set E} | namespace SideChart | variable [T2Space E]
/-- One local chart shortens the artificial collar by a continuous cutoff. -/
theorem peel (c : SideChart S K) (α β : C(S, ℝ))
    (hα : ∀ s, α s ∈ Icc (0 : ℝ) 1) (hβ : ∀ s, β s ∈ Icc (0 : ℝ) 1)
    (hβ0 : ∀ s, s ∉ c.core '' ball (0 : ℂ) 2 → β s = 0) :
    ∃ G : C(Attached S K, Attached S K), Function.Injective G ∧
      MapsTo G (widthSet α) (widthSet (reduceWidth α β)) ∧
      ∀ s : S, G (external s (α s) (hα s).1) =
        external s (reduceWidth α β s) (reduceWidth_bounds α β hα hβ s).1 := by
  obtain ⟨g, hg, hgeq⟩ := exists_block_slide c α β hα hβ
  have hfix : ∀ q : block, ‖q.val.1‖ = 2 ∨ q.val.2 = -3 ∨ q.val.2 = 3 → g q = q := by
    intro q hq
    apply Subtype.ext
    rw [hgeq]
    rcases hq with hz | ht | ht
    · have hz0 : β (c.core q.val.1) = 0 := by
        apply hβ0
        intro hm
        have hmem := c.core_injective.mem_set_image.mp hm
        have hlt : ‖q.val.1‖ < 2 := by simpa using hmem
        linarith
      simp only [hz0, peelCoefficient, mul_zero, zero_div, slide3_zero, Prod.mk.eta]
    · rw [ht, slide3_lower]
      exact Prod.ext rfl ht.symm
    · rw [ht, slide3_upper]
      exact Prod.ext rfl ht.symm
  obtain ⟨G, hG, hagree, hout⟩ := c.extend_block g hg hfix
  have hformula (q : ℂ × ℝ) (hq : q ∈ block) :
      G (c.attachedChart q) = c.attachedChart
        (q.1, slide3 (peelCoefficient (α (c.core q.1)) (β (c.core q.1))) q.2) := by
    exact (hagree ⟨q, hq⟩).trans (congrArg c.attachedChart (hgeq ⟨q, hq⟩))
  refine ⟨G, hG.injective, ?_, ?_⟩
  · intro p hp
    by_cases hpin : p ∈ range c.blockMap
    · obtain ⟨q, rfl⟩ := hpin
      change c.attachedChart q.val ∈ widthSet α at hp
      have hq := (c.attachedChart_mem_width_iff α (fun s => (hα s).1) q.val).1 hp
      change G (c.attachedChart q.val) ∈ _
      rw [hformula q.val q.property]
      apply (c.attachedChart_mem_width_iff (reduceWidth α β)
        (fun s => (reduceWidth_bounds α β hα hβ s).1) _).2
      have hbnd := peelCoefficient_bounds (hα (c.core q.val.1)) (hβ (c.core q.val.1))
      have hmono := (strictMono_slide3 hbnd.1 hbnd.2).monotone hq
      rw [slide3_peel_boundary (hα _)] at hmono
      exact hmono
    · rw [hout p hpin]
      rcases hp with ht | ⟨s, hs, ht⟩
      · exact Or.inl ht
      · have hbzero : β s = 0 := by
          by_contra h
          have h0 : 0 ≤ p.val.2 := attached_height_nonneg p
          have hext : p = external s p.val.2 h0 := Subtype.ext (Prod.ext hs rfl)
          rw [hext] at hpin
          exact hpin (c.external_mem_block_of_beta_ne_zero β hβ0 s h _ ⟨h0, ht.trans (hα s).2⟩)
        refine Or.inr ⟨s, hs, ?_⟩
        simpa only [reduceWidth, ContinuousMap.coe_mk, hbzero, sub_zero, one_mul] using ht
  · intro s
    by_cases hpin : external (K := K) s (α s) (hα s).1 ∈ range c.blockMap
    · obtain ⟨q, hq⟩ := hpin
      have hcoord := (c.attachedChart_external_iff q.val s (α s) (hα s).1).1 hq
      rw [← hq]
      change G (c.attachedChart q.val) = _
      rw [hformula q.val q.property, hcoord.1, hcoord.2, slide3_peel_boundary (hα s)]
      apply (c.attachedChart_external_iff _ s _ _).2
      exact ⟨hcoord.1, rfl⟩
    · have hbzero : β s = 0 := by
        by_contra h
        exact hpin (c.external_mem_block_of_beta_ne_zero β hβ0 s h _ (hα s))
      rw [hout _ hpin]
      apply Subtype.ext
      simp [external, reduceWidth, hbzero]

end SideChart
end

section
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.exists_cutoff, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Cutoff.lean:9-24, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E}
theorem SideChart.exists_cutoff [NormalSpace S] (c : SideChart S K) :
    ∃ β : C(S, ℝ), (∀ s, β s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, s ∉ c.core '' ball (0 : ℂ) 2 → β s = 0) ∧
      ∀ s, s ∈ c.core '' ball (0 : ℂ) 1 → β s = 1 := by
  let A : Set S := c.core '' closedBall (0 : ℂ) 1
  let U : Set S := c.core '' ball (0 : ℂ) 2
  have hA : IsClosed A := ((isCompact_closedBall _ _).image c.core.continuous).isClosed
  have hU : IsOpen U := c.core_openEmbedding.isOpenMap _ isOpen_ball
  have hAU : A ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, closedBall_subset_ball (by norm_num) hz, rfl⟩
  obtain ⟨β, hzero, hone, hb⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl hA (Set.disjoint_left.2 fun s hs hsa => hs (hAU hsa))
  refine ⟨β, hb, fun s hs => hzero hs, ?_⟩
  intro s hs
  exact hone ((image_mono ball_subset_closedBall) hs)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.absorb_attached_collar, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Cutoff.lean:26-78, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E}
/-- Finitely many local collar moves absorb a whole artificial collar. -/
theorem absorb_attached_collar (hS : IsCompact S) (hloc : LocallyCollared S K) :
    ∃ F : C(Attached S K, Attached S K), Function.Injective F ∧
      MapsTo F (widthSet (ContinuousMap.const S (1 : ℝ)))
        (widthSet (ContinuousMap.const S (0 : ℝ))) ∧
      ∀ s : S, (F (external s 1 zero_le_one)).val.1 = s.val := by
  classical
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  choose c hc using hloc
  choose β hβ hβzero hβone using fun s => (c s).exists_cutoff
  let U : S → Set S := fun s => (c s).core '' ball (0 : ℂ) 1
  have hU (s : S) : IsOpen (U s) := (c s).core_openEmbedding.isOpenMap _ isOpen_ball
  have hcover : (univ : Set S) ⊆ ⋃ s : S, U s := by
    intro s _
    refine mem_iUnion.2 ⟨s, 0, by simp, ?_⟩
    exact Subtype.ext (hc s)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hfinite : ∀ T : Finset S, ∃ (α : C(S, ℝ)) (F : C(Attached S K, Attached S K)),
      (∀ s, α s ∈ Icc (0 : ℝ) 1) ∧ Function.Injective F ∧
      MapsTo F (widthSet (ContinuousMap.const S (1 : ℝ))) (widthSet α) ∧
      (∀ s : S, ∀ ha : 0 ≤ α s, F (external s 1 zero_le_one) = external s (α s) ha) ∧
      ∀ i ∈ T, ∀ s ∈ U i, α s = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨ContinuousMap.const S 1, ContinuousMap.id _, fun _ => ⟨zero_le_one, le_rfl⟩,
        Function.injective_id, fun _ h => h, fun _ _ => rfl, ?_⟩
      simp
    | @insert i T hi ih =>
      obtain ⟨α, F, hα, hF, hmap, hcore, hzero⟩ := ih
      obtain ⟨G, hG, hGmap, hGcore⟩ := (c i).peel α (β i) hα (hβ i) (hβzero i)
      refine ⟨reduceWidth α (β i), G.comp F, reduceWidth_bounds α (β i) hα (hβ i),
        hG.comp hF, hGmap.comp hmap, ?_, ?_⟩
      · intro s ha
        change G (F (external s 1 zero_le_one)) = _
        rw [hcore s (hα s).1]
        exact hGcore s
      · intro j hj s hs
        rcases Finset.mem_insert.1 hj with hji | hj
        · subst j
          change (1 - β i s) * α s = 0
          rw [hβone i s hs, sub_self, zero_mul]
        · change (1 - β i s) * α s = 0
          rw [hzero j hj s hs, mul_zero]
  obtain ⟨α, F, hα, hF, hmap, hcore, hzero⟩ := hfinite T
  have hαzero : α = ContinuousMap.const S 0 := by
    ext s
    obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (hT (mem_univ s))
    exact hzero i hi s hsi
  refine ⟨F, hF, ?_, ?_⟩
  · simpa only [hαzero] using hmap
  · intro s
    exact congrArg (fun p => p.val.1) (hcore s (hα s).1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.exists_one_sided_collar, obligation o191, Submission/Obl/hs_compression_surgery_open_region/OneSided.lean:9-46, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E}
/-- A compact locally collared closed side admits a collar with its prescribed zero section. -/
theorem exists_one_sided_collar (hS : IsCompact S) (hSK : S ⊆ K)
    (hloc : LocallyCollared S K) :
    ∃ f : C(S × unitInterval, E), Function.Injective f ∧
      (∀ s : S, f (s, 0) = s.val) ∧
      (∀ p, f p ∈ K) ∧ ∀ (s : S) (t : unitInterval), 0 < t → f (s, t) ∉ S := by
  obtain ⟨F, hF, hmap, hcore⟩ := absorb_attached_collar hS hloc
  let d : C(S × unitInterval, Attached S K) :=
    ⟨fun p => external p.1 (1 - p.2) (sub_nonneg.mpr p.2.property.2), by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd))⟩
  have hd (p : S × unitInterval) : d p ∈ widthSet (ContinuousMap.const S (1 : ℝ)) :=
    Or.inr ⟨p.1, rfl, by change 1 - (p.2 : ℝ) ≤ 1; linarith [p.2.property.1]⟩
  have hgood (p : S × unitInterval) : (F (d p)).val.1 ∈ K ∧ (F (d p)).val.2 = 0 :=
    widthSet_zero hSK _ (hmap (hd p))
  let f : C(S × unitInterval, E) :=
    ⟨fun p => (F (d p)).val.1, by fun_prop⟩
  have hf0 (s : S) : f (s, 0) = s.val := by
    change (F (external s (1 - (0 : ℝ)) (by norm_num))).val.1 = s.val
    simpa only [sub_zero] using hcore s
  have hfi : Function.Injective f := by
    intro p q hpq
    have hFpq : F (d p) = F (d q) := by
      apply Subtype.ext
      exact Prod.ext hpq ((hgood p).2.trans (hgood q).2.symm)
    have hext : d p = d q := hF hFpq
    have hs : p.1 = q.1 := Subtype.ext (congrArg (fun z => z.val.1) hext)
    apply Prod.ext hs
    apply Subtype.ext
    have ht : 1 - (p.2 : ℝ) = 1 - (q.2 : ℝ) := congrArg (fun z => z.val.2) hext
    linarith
  refine ⟨f, hfi, hf0, fun p => (hgood p).1, ?_⟩
  intro s t ht hs
  let y : S := ⟨f (s, t), hs⟩
  have heq : f (s, t) = f (y, 0) := (hf0 y).symm
  have ht0 : t = 0 := congrArg Prod.snd (hfi heq)
  exact ht.ne' ht0

end

section
open Set Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.J, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:8-8, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
abbrev J := Icc (-1 : ℝ) 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.absoluteTime, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:10-11, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
noncomputable def absoluteTime (t : J) : unitInterval :=
  ⟨|t.val|, abs_nonneg _, abs_le.2 t.property⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.continuous_absoluteTime, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:13-13, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
theorem continuous_absoluteTime : Continuous absoluteTime := by unfold absoluteTime; fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.normalTime, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:15-20, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
noncomputable def normalTime (t : ℝ) : J :=
  ⟨Homeomorph.unitBall t, abs_le.1 (by
    have h : |(Homeomorph.unitBall t : ℝ)| < 1 := by
      simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using
        (Homeomorph.unitBall t).property
    exact h.le)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.continuous_normalTime, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:22-24, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
theorem continuous_normalTime : Continuous normalTime := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp Homeomorph.unitBall.continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.normalTime_injective, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:26-31, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
theorem normalTime_injective : Function.Injective normalTime := by
  intro t u h
  have hv := congrArg (fun t : J => t.val) h
  change (Homeomorph.unitBall t : ℝ) = (Homeomorph.unitBall u : ℝ) at hv
  apply Homeomorph.unitBall.injective
  exact Subtype.ext hv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.normalTime_zero, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:33-34, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
theorem normalTime_zero : normalTime 0 = ⟨0, by norm_num⟩ :=
  Subtype.ext Homeomorph.coe_unitBall_apply_zero

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.paste_one_sided, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:36-99, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
theorem paste_one_sided {E : Type*} [TopologicalSpace E] {S K L : Set E}
    (hKL : K ∩ L ⊆ S) (f g : C(S × unitInterval, E))
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hf0 : ∀ s : S, f (s, 0) = s.val) (hg0 : ∀ s : S, g (s, 0) = s.val)
    (hfK : ∀ p, f p ∈ K) (hgL : ∀ p, g p ∈ L)
    (_hfS : ∀ (s : S) (t : unitInterval), 0 < t → f (s, t) ∉ S)
    (hgS : ∀ (s : S) (t : unitInterval), 0 < t → g (s, t) ∉ S) :
    ∃ b : C(S × ℝ, E), Function.Injective b ∧ ∀ s : S, b (s, 0) = s.val := by
  classical
  let F : S × J → E := fun p =>
    if 0 ≤ (p.2 : ℝ) then f (p.1, absoluteTime p.2) else g (p.1, absoluteTime p.2)
  have hFcont : Continuous F := by
    apply Continuous.if_le
      (f.continuous.comp (continuous_fst.prodMk (continuous_absoluteTime.comp continuous_snd)))
      (g.continuous.comp (continuous_fst.prodMk (continuous_absoluteTime.comp continuous_snd)))
      continuous_const (continuous_subtype_val.comp continuous_snd)
    intro p hp
    dsimp only [Function.comp_def] at hp ⊢
    have ha : absoluteTime p.2 = 0 := Subtype.ext (by change |(p.2 : ℝ)| = 0; rw [← hp, abs_zero])
    rw [ha, hf0, hg0]
  have hFinj : Function.Injective F := by
    intro p q hpq
    change (if 0 ≤ (p.2 : ℝ) then _ else _) = (if 0 ≤ (q.2 : ℝ) then _ else _) at hpq
    by_cases hp : 0 ≤ (p.2 : ℝ) <;> by_cases hq : 0 ≤ (q.2 : ℝ)
    · rw [ite_eq_left hp, ite_eq_left hq] at hpq
      have heq := hf hpq
      apply Prod.ext
      · exact congrArg (fun r : S × unitInterval => r.1) heq
      apply Subtype.ext
      have ht := congrArg (fun r : S × unitInterval => (r.2 : ℝ)) heq
      change |(p.2 : ℝ)| = |(q.2 : ℝ)| at ht
      simpa only [abs_of_nonneg hp, abs_of_nonneg hq] using ht
    · rw [ite_eq_left hp, ite_eq_right hq] at hpq
      exfalso
      have hpos : 0 < absoluteTime q.2 := abs_pos.2 (ne_of_lt (lt_of_not_ge hq))
      exact hgS q.1 _ hpos (hKL ⟨hpq ▸ hfK _, hgL _⟩)
    · rw [ite_eq_right hp, ite_eq_left hq] at hpq
      exfalso
      have hpos : 0 < absoluteTime p.2 := abs_pos.2 (ne_of_lt (lt_of_not_ge hp))
      exact hgS p.1 _ hpos (hKL ⟨hpq.symm ▸ hfK _, hgL _⟩)
    · rw [ite_eq_right hp, ite_eq_right hq] at hpq
      have heq := hg hpq
      apply Prod.ext
      · exact congrArg (fun r : S × unitInterval => r.1) heq
      apply Subtype.ext
      have ht := congrArg (fun r : S × unitInterval => (r.2 : ℝ)) heq
      change |(p.2 : ℝ)| = |(q.2 : ℝ)| at ht
      rw [abs_of_nonpos (le_of_not_ge hp), abs_of_nonpos (le_of_not_ge hq)] at ht
      exact neg_injective ht
  let d : C(S × ℝ, S × J) := ⟨fun p => (p.1, normalTime p.2), by
    exact continuous_fst.prodMk (continuous_normalTime.comp continuous_snd)⟩
  have hdinj : Function.Injective d := by
    intro p q h
    apply Prod.ext
    · exact congrArg (fun r : S × J => r.1) h
    · have ht := congrArg Prod.snd h
      change normalTime p.2 = normalTime q.2 at ht
      exact normalTime_injective ht
  refine ⟨(⟨F, hFcont⟩ : C(S × J, E)).comp d, hFinj.comp hdinj, ?_⟩
  intro s
  change F (s, normalTime 0) = s.val
  rw [normalTime_zero]
  simp only [F, le_refl, ite_eq_left, absoluteTime, abs_zero]
  exact hf0 s

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.exists_bicollar, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:101-109, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
/-- Compact local collars on the two closed sides give a global open bicollar. -/
theorem exists_bicollar {S K L : Set Space} (hS : IsCompact S)
    (hSK : S ⊆ K) (hSL : S ⊆ L) (hKL : K ∩ L ⊆ S)
    (hK : LocallyCollared S K) (hL : LocallyCollared S L) :
    ∃ b : C(S × ℝ, Space), IsOpenEmbedding b ∧ ∀ s : S, b (s, 0) = s.val := by
  obtain ⟨f, hf, hf0, hfK, hfS⟩ := exists_one_sided_collar hS hSK hK
  obtain ⟨g, hg, hg0, hgL, hgS⟩ := exists_one_sided_collar hS hSL hL
  obtain ⟨b, hb, hb0⟩ := paste_one_sided hKL f g hf hg hf0 hg0 hfK hgL hfS hgS
  exact ⟨b, openEmbedding_collared_product hK b hb, hb0⟩

end

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CollarPatching
