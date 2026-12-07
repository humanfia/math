-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/IntervalInterpolation.lean, DifferentialGeometry/Topology/PiecewiseLinear/ArcCapParameters.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeRealisation.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeAssembly.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCapMatching.lean, DifferentialGeometry/Topology/PiecewiseLinear/FourSpokeSheetPermutation.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedCellCore.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSourceCells.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.IntervalHomeomorph
import Submission.DG.Topology.PiecewiseLinear.BallMarkedExtension
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeCells
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneTransport
import Submission.DG.Topology.Covering.SheetTrace
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchCollarSides
import Submission.DG.Topology.PiecewiseLinear.FourSpokeLabels
import Submission.DG.Topology.PiecewiseLinear.DerivedCellSurfaceTrace
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchCellSheetLabels

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/IntervalInterpolation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem extend_interval_homeomorph {a b c d e f : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b < c) (hde : d ≤ e) (hef : e < f)
    (hg : IsPLHomeomorphOn g (Icc a b) (Icc d e)) (hgb : g b = e) :
    ∃ h : ℝ → ℝ, IsPLHomeomorphOn h (Icc a c) (Icc d f) ∧
      EqOn h g (Icc a b) ∧ h c = f := by
  obtain ⟨q, hq, hqb, hqc⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints hbc hef
  have hcompat : EqOn g q (Icc a b ∩ Icc b c) := by
    intro x hx
    have hxb : x = b := le_antisymm hx.1.2 hx.2.1
    rw [hxb, hgb, hqb]
  have hmeet : SurjOn g (Icc a b ∩ Icc b c) (Icc d e ∩ Icc e f) := by
    intro y hy
    have hye : y = e := le_antisymm hy.1.2 hy.2.1
    exact ⟨b, ⟨⟨hab, le_rfl⟩, ⟨le_rfl, hbc.le⟩⟩, hgb.trans hye.symm⟩
  obtain ⟨h, hh, hhg, hhq⟩ := exists_isPLHomeomorphOn_union
    isHPolytope_Icc.isPolyhedron isHPolytope_Icc.isPolyhedron hg hq hcompat hmeet
  rw [Icc_union_Icc_eq_Icc hab hbc.le, Icc_union_Icc_eq_Icc hde hef.le] at hh
  exact ⟨h, hh, hhg, (hhq ⟨hbc.le, le_rfl⟩).trans hqc⟩

theorem exists_isPLHomeomorphOn_Icc_map_three_points
    {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ}
    (ha₀ : a₀ < a₁) (ha₁ : a₁ < a₂) (ha₂ : a₂ < a₃) (ha₃ : a₃ < a₄)
    (hb₀ : b₀ < b₁) (hb₁ : b₁ < b₂) (hb₂ : b₂ < b₃) (hb₃ : b₃ < b₄) :
    ∃ f : ℝ → ℝ, IsPLHomeomorphOn f (Icc a₀ a₄) (Icc b₀ b₄) ∧
      f a₀ = b₀ ∧ f a₁ = b₁ ∧ f a₂ = b₂ ∧ f a₃ = b₃ ∧ f a₄ = b₄ := by
  obtain ⟨f₀, hf₀, hf₀l, hf₀r⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints ha₀ hb₀
  obtain ⟨f₁, hf₁, h₁₀, hf₁r⟩ :=
    extend_interval_homeomorph ha₀.le ha₁ hb₀.le hb₁ hf₀ hf₀r
  obtain ⟨f₂, hf₂, h₂₁, hf₂r⟩ := extend_interval_homeomorph
    (ha₀.le.trans ha₁.le) ha₂ (hb₀.le.trans hb₁.le) hb₂ hf₁ hf₁r
  obtain ⟨f₃, hf₃, h₃₂, hf₃r⟩ := extend_interval_homeomorph
    (ha₀.le.trans (ha₁.le.trans ha₂.le)) ha₃
    (hb₀.le.trans (hb₁.le.trans hb₂.le)) hb₃ hf₂ hf₂r
  refine ⟨f₃, hf₃, ?_, ?_, ?_, ?_, hf₃r⟩
  · exact (h₃₂ ⟨le_rfl, ha₀.le.trans (ha₁.le.trans ha₂.le)⟩).trans
      ((h₂₁ ⟨le_rfl, ha₀.le.trans ha₁.le⟩).trans
        ((h₁₀ ⟨le_rfl, ha₀.le⟩).trans hf₀l))
  · exact (h₃₂ ⟨ha₀.le, ha₁.le.trans ha₂.le⟩).trans
      ((h₂₁ ⟨ha₀.le, ha₁.le⟩).trans ((h₁₀ ⟨ha₀.le, le_rfl⟩).trans hf₀r))
  · exact (h₃₂ ⟨ha₀.le.trans ha₁.le, ha₂.le⟩).trans
      ((h₂₁ ⟨ha₀.le.trans ha₁.le, le_rfl⟩).trans hf₁r)
  · exact (h₃₂ ⟨ha₀.le.trans (ha₁.le.trans ha₂.le), le_rfl⟩).trans hf₂r

theorem IsPLHomeomorphOn.exists_parametrization_three_points
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {γ : ℝ → E} {T : Set E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) T)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < 1) :
    ∃ δ : ℝ → E, IsPLHomeomorphOn δ (Icc 0 1) T ∧
      δ 0 = γ 0 ∧ δ (1 / 4) = γ a ∧ δ (1 / 2) = γ b ∧
      δ (3 / 4) = γ c ∧ δ 1 = γ 1 := by
  obtain ⟨f, hf, hf₀, hf₁, hf₂, hf₃, hf₄⟩ :=
    exists_isPLHomeomorphOn_Icc_map_three_points
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 3 / 4) (by norm_num : (3 : ℝ) / 4 < 1)
      ha hab hbc hc
  exact ⟨γ ∘ f, hf.trans hγ, congrArg γ hf₀, congrArg γ hf₁, congrArg γ hf₂,
    congrArg γ hf₃, congrArg γ hf₄⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/IntervalInterpolation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcCapParameters.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.image_Icc_eq_segment_of_segment_subset
    {γ : ℝ → E} {T : Set E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) T)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hst : s ≤ t)
    (hseg : segment ℝ (γ s) (γ t) ⊆ T) :
    γ '' Icc s t = segment ℝ (γ s) (γ t) := by
  rcases eq_or_lt_of_le hst with rfl | hst
  · simp
  let q : ℝ →ᵃ[ℝ] E := AffineMap.lineMap (γ s) (γ t)
  have hqimg : q '' Icc 0 1 = segment ℝ (γ s) (γ t) :=
    (segment_eq_image_lineMap ℝ _ _).symm
  have hqT : MapsTo q (Icc 0 1) T := fun u hu => hseg (hqimg.subset ⟨u, hu, rfl⟩)
  let g : ℝ → ℝ := Function.invFunOn γ (Icc 0 1) ∘ q
  have hgc : ContinuousOn g (Icc 0 1) :=
    hγ.symm.isPiecewiseAffineOn.continuousOn.comp q.continuous_of_finiteDimensional.continuousOn hqT
  have hqne : γ s ≠ γ t := fun h => hst.ne (hγ.bijOn.injOn hs ht h)
  have hginj : InjOn g (Icc 0 1) :=
    hγ.symm.bijOn.injOn.comp (AffineMap.lineMap_injective ℝ hqne).injOn hqT
  have hg0 : g 0 = s := by
    change Function.invFunOn γ (Icc 0 1) (AffineMap.lineMap (γ s) (γ t) 0) = s
    rw [AffineMap.lineMap_apply_zero, hγ.bijOn.invOn_invFunOn.1 hs]
  have hg1 : g 1 = t := by
    change Function.invFunOn γ (Icc 0 1) (AffineMap.lineMap (γ s) (γ t) 1) = t
    rw [AffineMap.lineMap_apply_one, hγ.bijOn.invOn_invFunOn.1 ht]
  have hgmono : StrictMonoOn g (Icc 0 1) :=
    hgc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hg0, hg1]; exact hst.le) hginj
  have hgimg : g '' Icc 0 1 = Icc s t := by
    rw [hgc.image_Icc_of_monotoneOn zero_le_one hgmono.monotoneOn, hg0, hg1]
  rw [← hgimg, image_image]
  exact (image_congr fun u hu => hγ.bijOn.invOn_invFunOn.2 (hqT hu)).trans hqimg

theorem IsPLHomeomorphOn.exists_parametrization_terminal_segments
    {γ : ℝ → E} {T D₀ D₁ : Set E} {x₀ x x₁ : E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) T)
    (h₀ : T ∩ D₀ = segment ℝ (γ 0) x₀) (h₁ : T ∩ D₁ = segment ℝ (γ 1) x₁)
    (hne₀ : γ 0 ≠ x₀) (hne₁ : γ 1 ≠ x₁) (hx : x ∈ T \ (D₀ ∪ D₁)) :
    ∃ δ : ℝ → E, IsPLHomeomorphOn δ (Icc 0 1) T ∧
      δ 0 = γ 0 ∧ δ (1 / 4) = x₀ ∧ δ (1 / 2) = x ∧
      δ (3 / 4) = x₁ ∧ δ 1 = γ 1 := by
  have hx₀ : x₀ ∈ T ∩ D₀ := h₀.symm ▸ right_mem_segment ℝ (γ 0) x₀
  have hx₁ : x₁ ∈ T ∩ D₁ := h₁.symm ▸ right_mem_segment ℝ (γ 1) x₁
  obtain ⟨a, ha, hγa⟩ := hγ.bijOn.surjOn hx₀.1
  obtain ⟨b, hb, hγb⟩ := hγ.bijOn.surjOn hx.1
  obtain ⟨c, hc, hγc⟩ := hγ.bijOn.surjOn hx₁.1
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 fun heq => hne₀ (heq.symm ▸ hγa)
  have hc1 : c < 1 := lt_of_le_of_ne hc.2 fun heq => hne₁ (heq ▸ hγc)
  have hlow : γ '' Icc 0 a = T ∩ D₀ := by
    rw [hγ.image_Icc_eq_segment_of_segment_subset ⟨le_rfl, zero_le_one⟩ ha ha.1
      (by rw [hγa, ← h₀]; exact inter_subset_left), hγa, ← h₀]
  have hhigh : γ '' Icc c 1 = T ∩ D₁ := by
    rw [hγ.image_Icc_eq_segment_of_segment_subset hc ⟨zero_le_one, le_rfl⟩ hc.2
      (by rw [hγc, segment_symm, ← h₁]; exact inter_subset_left), hγc, segment_symm, ← h₁]
  have hab : a < b := by
    by_contra! hba
    exact hx.2 (Or.inl (hlow.subset ⟨b, ⟨hb.1, hba⟩, hγb⟩).2)
  have hbc : b < c := by
    by_contra! hcb
    exact hx.2 (Or.inr (hhigh.subset ⟨b, ⟨hcb, hb.2⟩, hγb⟩).2)
  obtain ⟨δ, hδ, hδ₀, hδa, hδb, hδc, hδ₁⟩ :=
    hγ.exists_parametrization_three_points ha0 hab hbc hc1
  exact ⟨δ, hδ, hδ₀, hδa.trans hγa, hδb.trans hγb, hδc.trans hγc, hδ₁⟩

theorem IsPLHomeomorphOn.exists_mem_sdiff_of_disjoint_terminal_segments
    {γ : ℝ → E} {T D₀ D₁ : Set E} {x₀ x₁ : E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) T)
    (h₀ : T ∩ D₀ = segment ℝ (γ 0) x₀) (h₁ : T ∩ D₁ = segment ℝ (γ 1) x₁)
    (hdis : Disjoint D₀ D₁) : (T \ (D₀ ∪ D₁)).Nonempty := by
  have hx₀ : x₀ ∈ T ∩ D₀ := h₀.symm ▸ right_mem_segment ℝ (γ 0) x₀
  have hx₁ : x₁ ∈ T ∩ D₁ := h₁.symm ▸ right_mem_segment ℝ (γ 1) x₁
  obtain ⟨a, ha, hγa⟩ := hγ.bijOn.surjOn hx₀.1
  obtain ⟨c, hc, hγc⟩ := hγ.bijOn.surjOn hx₁.1
  have hlow : γ '' Icc 0 a = T ∩ D₀ := by
    rw [hγ.image_Icc_eq_segment_of_segment_subset ⟨le_rfl, zero_le_one⟩ ha ha.1
      (by rw [hγa, ← h₀]; exact inter_subset_left), hγa, ← h₀]
  have hhigh : γ '' Icc c 1 = T ∩ D₁ := by
    rw [hγ.image_Icc_eq_segment_of_segment_subset hc ⟨zero_le_one, le_rfl⟩ hc.2
      (by rw [hγc, segment_symm, ← h₁]; exact inter_subset_left), hγc, segment_symm, ← h₁]
  have hac : a < c := by
    by_contra! hca
    exact disjoint_left.mp hdis (hlow.subset ⟨c, ⟨hc.1, hca⟩, hγc⟩).2 hx₁.2
  let b := (a + c) / 2
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [b]; linarith [ha.1, hc.1],
    by dsimp [b]; linarith [ha.2, hc.2]⟩
  refine ⟨γ b, hγ.bijOn.mapsTo hb, ?_⟩
  rintro (hmem | hmem)
  · obtain ⟨t, ht, htb⟩ := hlow.symm.subset ⟨hγ.bijOn.mapsTo hb, hmem⟩
    have htb' : t = b := hγ.bijOn.injOn ⟨ht.1, ht.2.trans ha.2⟩ hb htb
    dsimp [b] at htb'
    linarith [ht.2]
  · obtain ⟨t, ht, htb⟩ := hhigh.symm.subset ⟨hγ.bijOn.mapsTo hb, hmem⟩
    have htb' : t = b := hγ.bijOn.injOn ⟨hc.1.trans ht.1, ht.2⟩ hb htb
    dsimp [b] at htb'
    linarith [ht.1]

theorem eq_of_cap_boundary_singletons_of_inter_eq
    {A B C : Set E} {q r : (Fin 3 → ℝ) → E} {x y : E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) C)
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) C)
    (hA : q '' stdSimplexBoundary 2 ∩ A = {x})
    (hB : r '' stdSimplexBoundary 2 ∩ B = {y}) (hAB : A ∩ C = B ∩ C) : x = y := by
  have hbd : q '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 :=
    hq.image_stdSimplexBoundary_congr hr
  have hbdC : q '' stdSimplexBoundary 2 ⊆ C :=
    (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ h => h.1)).trans hq.image_eq.subset
  have hxy : {x} = ({y} : Set E) := by
    rw [← hA, ← hB, ← hbd]
    ext z
    constructor
    · rintro ⟨hz, hzA⟩
      exact ⟨hz, (hAB.subset ⟨hzA, hbdC hz⟩).1⟩
    · rintro ⟨hz, hzB⟩
      exact ⟨hz, (hAB.symm.subset ⟨hzB, hbdC hz⟩).1⟩
  exact singleton_injective hxy

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcCapParameters.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeRealisation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem exists_loopCircle_homeomorph_of_loop {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {S : Set X} (hS : IsCompact S) {m : X → Y}
    (hm : ContinuousOn m S) (hminj : InjOn m S) {γ : ℝ → Y} (hγ : ContinuousOn γ (Icc 0 1))
    (hγimg : γ '' Icc 0 1 = m '' S) (hγinj : InjOn γ (Ico 0 1)) (hγ01 : γ 0 = γ 1) :
    ∃ e : loopCircle ≃ₜ S, ∀ t ∈ Icc (0 : ℝ) 1, m (e (t : loopCircle)) = γ t := by
  have hγ01' : γ 0 = γ (0 + 1) := by rw [zero_add]; exact hγ01
  have hf₀c : Continuous (AddCircle.liftIco (1 : ℝ) 0 γ) :=
    AddCircle.liftIco_continuous hγ01' (by rw [zero_add]; exact hγ)
  have hf₀app : ∀ t ∈ Ico (0 : ℝ) 1, AddCircle.liftIco (1 : ℝ) 0 γ (t : loopCircle) = γ t :=
    fun t ht => AddCircle.liftIco_coe_apply (by rwa [zero_add])
  have hmemIco : ∀ z : loopCircle, (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) ∈ Ico (0 : ℝ) 1 :=
    fun z => by simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 z).2
  have hf₀val : ∀ z : loopCircle, AddCircle.liftIco (1 : ℝ) 0 γ z =
      γ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) := fun _ => rfl
  have hf₀mem : ∀ z : loopCircle, AddCircle.liftIco (1 : ℝ) 0 γ z ∈ m '' S := by
    intro z
    rw [← hγimg, hf₀val]
    exact mem_image_of_mem γ (Ico_subset_Icc_self (hmemIco z))
  have hf₀app1 : AddCircle.liftIco (1 : ℝ) 0 γ ((1 : ℝ) : loopCircle) = γ 1 := by
    rw [← hγ01, ← hf₀app 0 ⟨le_rfl, zero_lt_one⟩]
    congr 1
    rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
  let F : loopCircle → m '' S := fun z => ⟨AddCircle.liftIco (1 : ℝ) 0 γ z, hf₀mem z⟩
  have hFbij : Function.Bijective F := by
    refine ⟨fun z w h => (AddCircle.equivIco (1 : ℝ) 0).injective (Subtype.ext
      (hγinj (hmemIco z) (hmemIco w) (congrArg Subtype.val h))), fun y => ?_⟩
    · obtain ⟨t, ht, hty⟩ : (y : Y) ∈ γ '' Icc 0 1 := by
        rw [hγimg]
        exact y.2
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · refine ⟨((1 : ℝ) : loopCircle), Subtype.ext ?_⟩
        change AddCircle.liftIco (1 : ℝ) 0 γ ((1 : ℝ) : loopCircle) = y
        rw [hf₀app1, ← h1, hty]
      · exact ⟨(t : loopCircle), Subtype.ext ((hf₀app t ⟨ht.1, h1⟩).trans hty)⟩
  have hFc : Continuous (Equiv.ofBijective F hFbij) := hf₀c.subtype_mk _
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let H : S → m '' S := fun x => ⟨m x, mem_image_of_mem m x.2⟩
  have hHbij : Function.Bijective H := by
    refine ⟨fun x y h => Subtype.ext (hminj x.2 y.2 (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hHc : Continuous (Equiv.ofBijective H hHbij) := hm.domRestrict.subtype_mk _
  let eF := hFc.homeoOfEquivCompactToT2
  let eH := hHc.homeoOfEquivCompactToT2
  refine ⟨eF.trans eH.symm, fun t ht => ?_⟩
  have hkey : ∀ z : loopCircle, m ((eF.trans eH.symm) z) = AddCircle.liftIco (1 : ℝ) 0 γ z := by
    intro z
    have h := congrArg Subtype.val (eH.apply_symm_apply (eF z))
    exact h
  rw [hkey]
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1, hf₀app1]
  · exact hf₀app t ⟨ht.1, h1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isSourceTrackedBranchTube_of_cylinder {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {D : SingularTwoCell M}
    {BdM B : Set M} (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {ι : M → E} (hιc : Continuous ι) (hι : Function.Injective ι)
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsCombinatorialManifold 3 L)
    {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsPLSphere 1 J)
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hτ : hD.IsBranchDeckInvolution c J τ)
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {R Lc : Geometry.SimplicialComplex ℝ E} (hRfin : R.faces.Finite) (hRL : IsSubdivision R L)
    {Pc : Geometry.SimplicialComplex ℝ (ℝ × ℝ)} [Finite Pc.faces] (hPc : Pc.space = spliceSquare)
    {φ : (ℝ × ℝ) × ℝ → E} {u : ℝ × ℝ → ℝ × ℝ} {σ : Fin 4 → Fin 4}
    {α : Fin 4 → EuclideanSpace ℝ (Fin 2)} {v : Fin 4 → ℝ}
    (hcyl : IsCylindricalDiagram φ spliceSquare (derivedNeighborhood R Lc).space)
    (hu : IsPLHomeomorphOn u spliceSquare spliceSquare)
    (hseam : ∀ x ∈ spliceSquare, φ (x, 0) = φ (u x, 1)) (hu0 : u 0 = 0)
    (huσ : ∀ i, u (fourSpokeModelLeaf i) = fourSpokeModelLeaf (σ i))
    (hcore : φ '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) =
      ι '' hD.singularSet.branchCarrier c)
    (hαJ : ∀ i, α i ∈ J) (hv : ∀ i, v i ∈ Icc (-1 : ℝ) 1)
    (hray : ∀ i, φ (fourSpokeModelLeaf i, 0) = ι (D (ρ (α i, v i))))
    (hbase : φ (0, 0) = ι (D (α 0))) (hα2 : α 2 = α 0) (hα1 : α 1 = τ (α 0))
    (hα3 : α 3 = α 1) (hv0 : 0 < v 0) (hv1 : 0 < v 1) (hv2 : v 2 < 0) (hv3 : v 3 < 0)
    (hmono : ∀ j, α j = τ (α (σ j)) ∧ (0 < v j ↔ 0 < v (σ j))) :
    IsSourceTrackedBranchTube hD c ι L J ρ (derivedNeighborhood R Lc) Pc φ u
      fourSpokeModelLeaf := by
  obtain ⟨hpre, -, -, hτmaps, -, hτfix, -, hDτ, hDiff⟩ := hτ
  have : Finite R.faces := hRfin.to_subtype
  have hrmem : ∀ i, fourSpokeModelLeaf i ∈ spliceSquare :=
    fun i => (fourSpokeModelLeaf_mem_spliceSquareBoundary i).1
  have hσinj : Function.Injective σ := by
    intro i j hij
    apply fourSpokeModelLeaf_injective
    apply hu.bijOn.injOn (hrmem i) (hrmem j)
    rw [huσ, huσ, hij]
  let σe : Fin 4 ≃ Fin 4 := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσinj)
  have hσe : ∀ i, σ (σe.symm i) = i := fun i => σe.apply_symm_apply i
  have hvne : ∀ i, v i ≠ 0 := by
    intro i
    rcases fourSpokeIndexCases i with rfl | rfl | rfl | rfl
    · exact hv0.ne'
    · exact hv1.ne'
    · exact hv2.ne
    · exact hv3.ne
  have hαD : ∀ i, D (α i) = D (α 0) := by
    intro i
    rcases fourSpokeIndexCases i with rfl | rfl | rfl | rfl
    · rfl
    · rw [hα1, hDτ _ (hαJ 0)]
    · rw [hα2]
    · rw [hα3, hα1, hDτ _ (hαJ 0)]
  have hcont : ContinuousOn φ (spliceSquare ×ˢ Icc (0 : ℝ) 1) :=
    hcyl.isPiecewiseAffineOn.continuousOn
  have : Finite (hD.singularSet.branchComplex c).faces :=
    (hD.singularSet.branchComplex_faces_finite c).to_subtype
  have hScompact : IsCompact (hD.singularSet.branchComplex c).space :=
    (PiecewiseLinear.isPolyhedron_space (hD.singularSet.branchComplex c)).isCompact
  have hmcont : ContinuousOn (ι ∘ (hD.singularSet.branchPieceIn c).map)
      (hD.singularSet.branchComplex c).space :=
    hιc.comp_continuousOn (hD.singularSet.branchPieceIn c).continuousOn
  have hminj : InjOn (ι ∘ (hD.singularSet.branchPieceIn c).map)
      (hD.singularSet.branchComplex c).space :=
    hι.comp_injOn (hD.singularSet.branchPieceIn c).bijOn.injOn
  have hcarrier : (hD.singularSet.branchPieceIn c).map ''
      (hD.singularSet.branchComplex c).space = hD.singularSet.branchCarrier c :=
    (hD.singularSet.branchPieceIn c).bijOn.image_eq
  have hγc : ContinuousOn (fun t : ℝ => φ (0, t)) (Icc 0 1) :=
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨zero_mem_spliceSquare, ht⟩
  have hγimg : (fun t : ℝ => φ (0, t)) '' Icc 0 1 =
      (ι ∘ (hD.singularSet.branchPieceIn c).map) '' (hD.singularSet.branchComplex c).space := by
    rw [image_comp, hcarrier, ← hcore, singleton_prod, image_image]
  have hγinj : InjOn (fun t : ℝ => φ (0, t)) (Ico 0 1) := by
    intro s hs t ht hst
    rcases hcyl.eq_or_endpoints (0, s) ⟨zero_mem_spliceSquare, Ico_subset_Icc_self hs⟩ (0, t)
      ⟨zero_mem_spliceSquare, Ico_subset_Icc_self ht⟩ hst with h | h | h
    · exact congrArg Prod.snd h
    · exact absurd h.2 ht.2.ne
    · exact absurd h.1 hs.2.ne
  have hγ01 : φ (0, 0) = φ (0, 1) := by
    rw [hseam 0 zero_mem_spliceSquare, hu0]
  obtain ⟨e, he⟩ := exists_loopCircle_homeomorph_of_loop hScompact hmcont hminj hγc hγimg
    hγinj hγ01
  have hpD : ∀ x : hD.branchPreimage c,
      (hD.singularSet.branchPieceIn c).map (hD.branchProjection c x) = D x := by
    intro x
    have hx : D x ∈ (hD.singularSet.branchPieceIn c).map ''
        (hD.singularSet.branchPieceIn c).complex.space := by
      rw [(hD.singularSet.branchPieceIn c).bijOn.image_eq]
      exact x.2.2
    exact Function.invFunOn_eq hx
  let β : C(unitInterval, (hD.singularSet.branchComplex c).space) :=
    ⟨fun t => e ((t : ℝ) : loopCircle),
      e.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)⟩
  have hβmap : ∀ t : unitInterval, ι ((hD.singularSet.branchPieceIn c).map (β t)) =
      φ (0, (t : ℝ)) := fun t => he t t.2
  have hmemJ : ∀ i, α i ∈ hD.branchPreimage c := fun i => hpre ▸ hαJ i
  have hβ0 : ∀ i, β 0 = hD.branchProjection c ⟨α i, hmemJ i⟩ := by
    intro i
    apply Subtype.ext
    apply (hD.singularSet.branchPieceIn c).bijOn.injOn (β 0).2
      (hD.branchProjection c ⟨α i, hmemJ i⟩).2
    apply hι
    rw [hβmap 0, hpD, hαD i, ← hbase]
    rfl
  have hlift : ∀ i, ∃ Γ : C(unitInterval, hD.branchPreimage c),
      hD.branchProjection c ∘ Γ = β ∧ Γ 0 = ⟨α i, hmemJ i⟩ := fun i =>
    (hD.branchProjection_isCoveringMap c).exists_path_lifts β ⟨α i, hmemJ i⟩ (hβ0 i)
  choose Γ hΓ hΓ0 using hlift
  have hΓD : ∀ i t, D (Γ i t : EuclideanSpace ℝ (Fin 2)) =
      (hD.singularSet.branchPieceIn c).map (β t) := by
    intro i t
    rw [← hpD, ← congrFun (hΓ i) t]
    rfl
  have hβ1 : β 1 = β 0 := by
    change e (((1 : unitInterval) : ℝ) : loopCircle) = e (((0 : unitInterval) : ℝ) : loopCircle)
    congr 1
    rw [Set.Icc.coe_one, Set.Icc.coe_zero, AddCircle.coe_period, QuotientAddGroup.mk_zero]
  have hend : ∀ i, (Γ i 1 : EuclideanSpace ℝ (Fin 2)) = τ (α i) := by
    intro i
    have hp1 : hD.branchProjection c (Γ i 1) = hD.branchProjection c (Γ i 0) := by
      have h1 := congrFun (hΓ i) 1
      have h0 := congrFun (hΓ i) 0
      simp only [Function.comp_apply] at h1 h0
      rw [h1, h0, hβ1]
    have hD1 : D (α i) = D (Γ i 1 : EuclideanSpace ℝ (Fin 2)) := by
      rw [← hpD, hp1, hΓ0 i]
      exact (hpD ⟨α i, hmemJ i⟩).symm
    rcases (hDiff (α i) (hαJ i) _ (hpre ▸ (Γ i 1).2)).mp hD1 with h | h
    · exfalso
      have hclosed : Γ i 1 = Γ i 0 := Subtype.ext (h.trans (congrArg Subtype.val (hΓ0 i)).symm)
      let Lf : ℝ → hD.branchPreimage c := fun t => Γ i (Set.projIcc 0 1 zero_le_one t)
      have hL01 : Lf 0 = Lf (0 + 1) := by
        simp only [Lf, zero_add, Set.projIcc_left, Set.projIcc_right]
        exact hclosed.symm
      have hLc : Continuous Lf := (Γ i).continuous.comp continuous_projIcc
      have hσ₀c : Continuous (AddCircle.liftIco (1 : ℝ) 0 Lf) :=
        AddCircle.liftIco_continuous hL01 hLc.continuousOn
      refine hD.not_exists_rightInverse_branchProjection_of_isPLSphere_one c hJ hpre
        ⟨⟨AddCircle.liftIco (1 : ℝ) 0 Lf ∘ e.symm, hσ₀c.comp e.symm.continuous⟩, fun y => ?_⟩
      have hmem : (AddCircle.equivIco (1 : ℝ) 0 (e.symm y) : ℝ) ∈ Ico (0 : ℝ) 1 := by
        simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (e.symm y)).2
      set t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (e.symm y) : ℝ) with ht
      have hty : ((t : ℝ) : loopCircle) = e.symm y := by
        rw [ht]
        exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (e.symm y)
      change hD.branchProjection c (AddCircle.liftIco (1 : ℝ) 0 Lf (e.symm y)) = y
      rw [← hty, AddCircle.liftIco_coe_apply (by rwa [zero_add])]
      have hproj := congrFun (hΓ i) (Set.projIcc 0 1 zero_le_one t)
      simp only [Function.comp_apply] at hproj
      change hD.branchProjection c (Γ i (Set.projIcc 0 1 zero_le_one t)) = y
      rw [hproj]
      change e (((Set.projIcc 0 1 zero_le_one t : unitInterval) : ℝ) : loopCircle) = y
      rw [Set.projIcc_of_mem zero_le_one (Ico_subset_Icc_self hmem), hty, e.apply_symm_apply]
    · exact h
  let a : Fin 4 → C(unitInterval, EuclideanSpace ℝ (Fin 2)) := fun i =>
    ⟨fun t => (Γ i t : EuclideanSpace ℝ (Fin 2)), continuous_subtype_val.comp (Γ i).continuous⟩
  let s : Fin 4 → C(unitInterval, ℝ) := fun i =>
    ⟨fun t => (1 - (t : ℝ)) * v i + (t : ℝ) * v (σe.symm i),
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)⟩
  have ha0 : ∀ i, a i 0 = α i := fun i => congrArg Subtype.val (hΓ0 i)
  have ha1 : ∀ i, a i 1 = τ (α i) := hend
  have hs0 : ∀ i, s i 0 = v i := fun i => by
    change (1 - ((0 : unitInterval) : ℝ)) * v i + ((0 : unitInterval) : ℝ) * v (σe.symm i) = v i
    rw [Set.Icc.coe_zero]
    ring
  have hs1 : ∀ i, s i 1 = v (σe.symm i) := fun i => by
    change (1 - ((1 : unitInterval) : ℝ)) * v i + ((1 : unitInterval) : ℝ) * v (σe.symm i) =
      v (σe.symm i)
    rw [Set.Icc.coe_one]
    ring
  have hsign : ∀ i, (0 < v i ↔ 0 < v (σe.symm i)) := fun i => by
    have h := (hmono (σe.symm i)).2
    rw [hσe] at h
    exact h.symm
  obtain ⟨g, w, hg, hgb, hw01, hw12, hw23, hw30, hgr⟩ := exists_spliceSquare_cyclic
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨R, Lc, hRfin, hRL, rfl⟩, ⟨g, w, hg, ?_, hw01, hw12, hw23, hw30,
    hgr⟩, ⟨e, a, s, fun i t => hpre ▸ (Γ i t).2, fun i t => ?_, fun i t => ?_, fun i t => ?_,
      fun i t ht => ?_, fun i j hij hs => ?_, ?_, ?_, ?_⟩⟩
  · rw [hPc]
    exact isPLBall_spliceSquare
  · exact (hL.of_isSubdivision hRL).isCombinatorialManifoldWithBoundary.derivedNeighborhood Lc
  · rw [hPc]
    exact hcyl
  · rw [hPc]
    exact hu
  · rw [hPc]
    exact hseam
  · rintro _ ⟨i, rfl⟩
    exact ⟨σ i, (huσ i).symm⟩
  · convert hgb using 2
    convert boundaryComplex_space_of_space_eq_spliceSquare Pc hPc using 3
  · have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    obtain ⟨hvi0, hvi1⟩ := hv i
    obtain ⟨hvj0, hvj1⟩ := hv (σe.symm i)
    have h1 := mul_nonneg (sub_nonneg.mpr ht1) (by linarith : (0 : ℝ) ≤ v i + 1)
    have h2 := mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ v (σe.symm i) + 1)
    have h3 := mul_nonneg (sub_nonneg.mpr ht1) (by linarith : (0 : ℝ) ≤ 1 - v i)
    have h4 := mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ 1 - v (σe.symm i))
    change (1 - (t : ℝ)) * v i + (t : ℝ) * v (σe.symm i) ∈ Icc (-1 : ℝ) 1
    constructor <;> nlinarith
  · have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    change (1 - (t : ℝ)) * v i + (t : ℝ) * v (σe.symm i) ≠ 0
    rcases lt_or_gt_of_ne (hvne i) with hneg | hpos
    · have hneg' : v (σe.symm i) < 0 := by
        rcases lt_or_gt_of_ne (hvne (σe.symm i)) with h | h
        · exact h
        · exact absurd ((hsign i).mpr h) (not_lt.mpr hneg.le)
      apply ne_of_lt
      rcases le_total (v i) (v (σe.symm i)) with hab | hab
      · have h5 : (t : ℝ) * (v (σe.symm i) - v i) ≤ v (σe.symm i) - v i := by nlinarith
        nlinarith
      · have h5 : (t : ℝ) * (v (σe.symm i) - v i) ≤ 0 := by nlinarith
        nlinarith
    · have hpos' : 0 < v (σe.symm i) := (hsign i).mp hpos
      apply ne_of_gt
      rcases le_total (v i) (v (σe.symm i)) with hab | hab
      · have h5 : 0 ≤ (t : ℝ) * (v (σe.symm i) - v i) := by nlinarith
        nlinarith
      · have h5 : v (σe.symm i) - v i ≤ (t : ℝ) * (v (σe.symm i) - v i) := by nlinarith
        nlinarith
  · change D (Γ i t : EuclideanSpace ℝ (Fin 2)) = _
    rw [hΓD]
    rfl
  · rcases ht with rfl | rfl
    · rw [ha0, hs0, Set.Icc.coe_zero]
      exact hray i
    · rw [ha1, hs1, Set.Icc.coe_one]
      have hj := hσe i
      set j := σe.symm i with hjdef
      have hseamj := hseam _ (hrmem j)
      rw [huσ, hj, hray j] at hseamj
      rw [← hseamj, (hmono j).1, hj]
  · rw [ha0, ha0] at hij
    rw [hs0, hs0] at hs
    have hA : α 0 ≠ α 1 := by
      rw [hα1]
      exact (hτfix _ (hαJ 0)).symm
    rcases fourSpokeIndexCases i with rfl | rfl | rfl | rfl <;>
      rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd hij (by rw [hα2, hα3]; exact hA)
      | exact absurd hij (by rw [hα2]; exact hA)
      | exact absurd hij (by rw [hα3]; exact hA)
      | exact absurd hij hA
      | exact absurd hij (by rw [hα2, hα3]; exact hA.symm)
      | exact absurd hij (by rw [hα2]; exact hA.symm)
      | exact absurd hij (by rw [hα3]; exact hA.symm)
      | exact absurd hij hA.symm
      | exact absurd (hs.mp hv0) (not_lt.mpr hv2.le)
      | exact absurd (hs.mpr hv0) (not_lt.mpr hv2.le)
      | exact absurd (hs.mp hv1) (not_lt.mpr hv3.le)
      | exact absurd (hs.mpr hv1) (not_lt.mpr hv3.le)
  · rw [ha0, ha0, hα2]
  · rw [ha0, ha0, hα3]
  · rw [ha0, ha0, hα1]
    exact (hτfix _ (hαJ 0)).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeRealisation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeAssembly.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isSourceTrackedBranchTube_of_markedCells {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {D : SingularTwoCell M}
    {BdM B : Set M} (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {ι : M → E} (hιc : Continuous ι) (hι : Function.Injective ι)
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsCombinatorialManifold 3 L)
    {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsPLSphere 1 J)
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hτ : hD.IsBranchDeckInvolution c J τ)
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {R Lc : Geometry.SimplicialComplex ℝ E} (hRfin : R.faces.Finite) (hRL : IsSubdivision R L)
    {m : ℕ} (hm : 2 ≤ m) {cc : ℕ → E}
    {K : ℕ → Geometry.SimplicialComplex ℝ E} (hKfin : ∀ k, (K k).faces.Finite)
    (hK : ∀ k, IsConeBase (cc k) (K k)) (hS : ∀ k, IsPLSphere 2 (K k).space)
    {y₀ y₁ : ℕ → E} {T : ℕ → Fin 4 → Set E} {γ : ℕ → Fin 4 → ℝ → E}
    {q₀ q₁ : ℕ → (Fin 3 → ℝ) → E} {D₀ D₁ : ℕ → Set E}
    (hγ : ∀ k i, IsPLHomeomorphOn (γ k i) (Icc 0 1) (T k i)) (hγzero : ∀ k i, γ k i 0 = y₀ k)
    (hγone : ∀ k i, γ k i 1 = y₁ k) (hTS : ∀ k i, T k i ⊆ (K k).space)
    (hTT : ∀ k i j, i ≠ j → T k i ∩ T k j = {y₀ k, y₁ k})
    (hsep : ∀ k, ∀ i : Fin 4, ∀ U ⊆ (K k).space \ (T k i ∪ T k (i + 2)), IsPreconnected U →
      (U ∩ T k (i + 1)).Nonempty → (U ∩ T k (i + 3)).Nonempty → False)
    (hq₀ : ∀ k, IsPLHomeomorphOn (q₀ k) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₀ k))
    (hq₁ : ∀ k, IsPLHomeomorphOn (q₁ k) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₁ k))
    (hD₀S : ∀ k, D₀ k ⊆ (K k).space) (hD₁S : ∀ k, D₁ k ⊆ (K k).space)
    (hdis : ∀ k, Disjoint (D₀ k) (D₁ k))
    (hb₀ : ∀ k i, q₀ k '' stdSimplexBoundary 2 ∩ T k i = {γ k i (1 / 4)})
    (hb₁ : ∀ k i, q₁ k '' stdSimplexBoundary 2 ∩ T k i = {γ k i (3 / 4)})
    (hy₀ : ∀ k, y₀ k ∈ D₀ k) (hy₁ : ∀ k, y₁ k ∈ D₁ k)
    (hcap : ∀ k < m, D₁ k = D₀ (k + 1)) (hcapc : D₁ m = D₀ 0)
    (harm : ∀ k < m, ∀ i, T k i ∩ D₁ k = T (k + 1) i ∩ D₀ (k + 1))
    (harmc : ∀ i, T m i ∩ D₁ m = T 0 (fourSpokeFlipPerm i) ∩ D₀ 0)
    (hpt : ∀ k < m, ∀ i, γ k i (3 / 4) = γ (k + 1) i (1 / 4))
    (hptc : ∀ i, γ m i (3 / 4) = γ 0 (fourSpokeFlipPerm i) (1 / 4))
    (hadj : ∀ k < m,
      coneSet (cc k) (K k).space ∩ coneSet (cc (k + 1)) (K (k + 1)).space = D₁ k)
    (hadjc : coneSet (cc m) (K m).space ∩ coneSet (cc 0) (K 0).space = D₀ 0)
    (hfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) →
      Disjoint (coneSet (cc j) (K j).space) (coneSet (cc k) (K k).space))
    (hN : ⋃ k ≤ m, coneSet (cc k) (K k).space = (derivedNeighborhood R Lc).space)
    (hcore : ⋃ k ≤ m, coneSet (cc k) {y₀ k, y₁ k} = ι '' hD.singularSet.branchCarrier c)
    {α : Fin 4 → EuclideanSpace ℝ (Fin 2)} {v : Fin 4 → ℝ} (hαJ : ∀ i, α i ∈ J)
    (hv : ∀ i, v i ∈ Icc (-1 : ℝ) 1) (hray : ∀ i, γ 0 i (1 / 2) = ι (D (ρ (α i, v i))))
    (hbase : cc 0 = ι (D (α 0))) (hα2 : α 2 = α 0) (hα1 : α 1 = τ (α 0))
    (hα3 : α 3 = α 1) (hv0 : 0 < v 0) (hv1 : 0 < v 1) (hv2 : v 2 < 0) (hv3 : v 3 < 0) :
    ∃ (Pc : Geometry.SimplicialComplex ℝ (ℝ × ℝ)) (_ : Finite Pc.faces) (φ : (ℝ × ℝ) × ℝ → E)
      (u : ℝ × ℝ → ℝ × ℝ),
      IsSourceTrackedBranchTube hD c ι L J ρ (derivedNeighborhood R Lc) Pc φ u
        fourSpokeModelLeaf := by
  obtain ⟨φ, u, hφcyl, hu, hseam, hu0, huσ, hφcore, hφray, hφ0⟩ :=
    exists_cylinder_of_markedCells hm hKfin hK hS hγ hγzero hγone hTS hTT hsep hq₀ hq₁ hD₀S
      hD₁S hdis hb₀ hb₁ hy₀ hy₁ hcap hcapc harm harmc hpt hptc hadj hadjc hfar
  rw [hN] at hφcyl
  obtain ⟨Pc, hPcfin, hPc⟩ := isHPolytope_spliceSquare.isPolyhedron.exists_simplicialComplex
  have : Finite Pc.faces := hPcfin.to_subtype
  have hττ : τ (τ (α 0)) = α 0 := hτ.2.2.2.2.2.2.1 _ (hαJ 0)
  refine ⟨Pc, this, φ, u, isSourceTrackedBranchTube_of_cylinder hD hιc hι hL hJ hτ hRfin hRL
    hPc hφcyl hu hseam hu0 huσ (hφcore.trans hcore) hαJ hv
    (fun i => (hφray i).trans (hray i)) (hφ0.trans hbase) hα2 hα1 hα3 hv0 hv1 hv2 hv3
    fun j => ?_⟩
  rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl
  · rw [fourSpokeFlipPerm_zero, hα1, hττ]
    exact ⟨rfl, iff_of_true hv0 hv1⟩
  · rw [fourSpokeFlipPerm_one, hα1]
    exact ⟨rfl, iff_of_true hv1 hv0⟩
  · rw [fourSpokeFlipPerm_two, hα3, hα1, hττ, hα2]
    exact ⟨rfl, iff_of_false (not_lt.mpr hv2.le) (not_lt.mpr hv3.le)⟩
  · rw [fourSpokeFlipPerm_three, hα2, hα3, hα1]
    exact ⟨rfl, iff_of_false (not_lt.mpr hv3.le) (not_lt.mpr hv2.le)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeAssembly.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCapMatching.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}
  {E : Type*} [TopologicalSpace E] [T2Space E]

theorem source_quarter_cap_eq_of_common_source_point
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {ι : M → E} (hιc : Continuous ι) (hι : Function.Injective ι)
    {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hρ : hD.IsTwoSidedBranchCollar c J Q C ρ)
    {A B : Bool → Set (EuclideanSpace ℝ (Fin 2))} {K : Set E}
    (hAc : ∀ b, IsCompact (A b)) (hBc : ∀ b, IsCompact (B b))
    (hAD : ∀ b, A b ⊆ D.domain) (hBD : ∀ b, B b ⊆ D.domain)
    (hAi : ∀ b, InjOn D (A b)) (hBi : ∀ b, InjOn D (B b))
    (hAA : Disjoint (A false) (A true)) (hBB : Disjoint (B false) (B true))
    (hpreA : ∀ x ∈ D.domain, ι (D x) ∈ K → x ∈ A false ∪ A true)
    (hpreB : ∀ x ∈ D.domain, ι (D x) ∈ K → x ∈ B false ∪ B true)
    (b d positive : Bool)
    (hconnA : IsPreconnected (K ∩ (ι ∘ D) '' (A b ∩ collarHalf J ρ positive)))
    (hconnB : IsPreconnected (K ∩ (ι ∘ D) '' (B d ∩ collarHalf J ρ positive)))
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ J) (haA : a ∈ A b) (haB : a ∈ B d)
    (hfa : ι (D a) ∈ K) :
    K ∩ (ι ∘ D) '' (A b ∩ collarHalf J ρ positive) =
      K ∩ (ι ∘ D) '' (B d ∩ collarHalf J ρ positive) := by
  have hAB : Disjoint (A b) (A (!b)) := by
    cases b
    · exact hAA
    · exact hAA.symm
  have hBD' : Disjoint (B d) (B (!d)) := by
    cases d
    · exact hBB
    · exact hBB.symm
  have hcoverA : ∀ x ∈ A b, (ι ∘ D) x ∈ K → x ∈ B d ∪ B (!d) := by
    intro x hx hfx
    have h := hpreB x (hAD b hx) hfx
    cases d
    · exact h
    · exact h.symm
  have hcoverB : ∀ x ∈ B d, (ι ∘ D) x ∈ K → x ∈ A b ∪ A (!b) := by
    intro x hx hfx
    have h := hpreA x (hBD d hx) hfx
    cases b
    · exact h
    · exact h.symm
  exact Covering.inter_image_source_side_eq_of_preconnected (hAc b) (hBc d)
    (hιc.comp_continuousOn (D.continuousOn.mono (hAD b)))
    (hιc.comp_continuousOn (D.continuousOn.mono (hBD d)))
    (fun x hx y hy hxy => hAi b hx hy (hι hxy))
    (fun x hx y hy hxy => hBi d hx hy (hι hxy))
    (hAc b).isClosed (hAc (!b)).isClosed (hBc d).isClosed (hBc (!d)).isClosed
    hAB hBD' hcoverA hcoverB hconnA hconnB haA haB (hD.subset_collarHalf hρ positive ha) hfa

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCapMatching.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FourSpokeSheetPermutation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

def fourSpokeSheetPerm (b : Bool) : Equiv.Perm (Fin 4) :=
  if b then fourSpokeFlipPerm else Equiv.refl _

theorem fourSpokeLabel_sheetPerm (b : Bool) (i : Fin 4) :
    fourSpokeLabel (fourSpokeSheetPerm b i) =
      (Bool.xor (fourSpokeLabel i).1 b, (fourSpokeLabel i).2) := by
  cases b <;> fin_cases i <;> rfl

theorem fourSpokeSheetPerm_add_two (b : Bool) (i : Fin 4) :
    fourSpokeSheetPerm b (i + 2) = fourSpokeSheetPerm b i + 2 := by
  cases b <;> fin_cases i <;> rfl

theorem fourSpoke_separated_sheetPerm {X : Type*} [TopologicalSpace X]
    {S : Set X} {T : Fin 4 → Set X}
    (hsep : ∀ i : Fin 4, ∀ U ⊆ S \ (T i ∪ T (i + 2)), IsPreconnected U →
      (U ∩ T (i + 1)).Nonempty → (U ∩ T (i + 3)).Nonempty → False) (b : Bool) :
    ∀ i : Fin 4,
      ∀ U ⊆ S \ (T (fourSpokeSheetPerm b i) ∪ T (fourSpokeSheetPerm b (i + 2))),
        IsPreconnected U → (U ∩ T (fourSpokeSheetPerm b (i + 1))).Nonempty →
        (U ∩ T (fourSpokeSheetPerm b (i + 3))).Nonempty → False := by
  cases b
  · exact hsep
  · have h₁ : ∀ i : Fin 4, fourSpokeFlipPerm (i + 1) = fourSpokeFlipPerm i + 3 := by decide
    have h₂ : ∀ i : Fin 4, fourSpokeFlipPerm (i + 2) = fourSpokeFlipPerm i + 2 := by decide
    have h₃ : ∀ i : Fin 4, fourSpokeFlipPerm (i + 3) = fourSpokeFlipPerm i + 1 := by decide
    intro i U hU hconn hp hn
    simp only [fourSpokeSheetPerm, ite_true, h₁, h₂, h₃] at hU hp hn
    exact hsep (fourSpokeFlipPerm i) U hU hconn hn hp

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FourSpokeSheetPermutation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedCellCore.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem derivedNeighborhoodCell_inter_eq_coneSet_of_poles
    (R Γ : Geometry.SimplicialComplex ℝ E) (hΓR : Γ.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ Γ.faces) {y₀ y₁ : E}
    (hpoles : Γ.space ∩ (derivedNeighborhoodCellBase R s).space = {y₀, y₁}) :
    (derivedNeighborhoodCell R s).space ∩ Γ.space = coneSet (s.centroid ℝ id) {y₀, y₁} := by
  rw [derivedNeighborhoodCell_inter_subcomplex R Γ hΓR hs,
    derivedNeighborhoodCell_space_eq_coneSet Γ hs]
  change coneSet (s.centroid ℝ id) (derivedNeighborhoodCellBase Γ s).space = _
  rw [← derivedNeighborhoodCellBase_inter_subcomplex R Γ hΓR hs, inter_comm, hpoles]

open Classical in
theorem ne_of_derivedNeighborhoodCell_inter_subset_base
    (R : Geometry.SimplicialComplex ℝ E) {s t : Finset E} (hs : s ∈ R.faces)
    (hsub : (derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R t).space ⊆
      (derivedNeighborhoodCellBase R s).space) : s ≠ t := by
  rintro rfl
  have hc : s.centroid ℝ id ∈ (derivedNeighborhoodCell R s).space := by
    rw [derivedNeighborhoodCell_space_eq_coneSet R hs]
    exact mem_coneSet_iff.mpr (Or.inl rfl)
  exact (isConeBase_centroid_upperLink R hs).notMem_space (hsub ⟨hc, hc⟩)

theorem inter_cap_eq_singleton_of_pair_inter
    {X : Type*} {Γ S D₀ D₁ : Set X} {y₀ y₁ : X}
    (hpoles : Γ ∩ S = {y₀, y₁}) (hD₀ : D₀ ⊆ S) (hD₁ : D₁ ⊆ S)
    (hdis : Disjoint D₀ D₁) (hy₀ : y₀ ∈ D₀) (hy₁ : y₁ ∈ D₁) :
    Γ ∩ D₀ = {y₀} ∧ Γ ∩ D₁ = {y₁} := by
  constructor
  · ext y
    constructor
    · rintro ⟨hyΓ, hyD⟩
      rcases hpoles.subset ⟨hyΓ, hD₀ hyD⟩ with h | rfl
      · exact h
      · exact (disjoint_left.mp hdis hyD hy₁).elim
    · rintro rfl
      exact ⟨(hpoles.symm.subset (Or.inl rfl)).1, hy₀⟩
  · ext y
    constructor
    · rintro ⟨hyΓ, hyD⟩
      rcases hpoles.subset ⟨hyΓ, hD₁ hyD⟩ with rfl | h
      · exact (disjoint_left.mp hdis hy₀ hyD).elim
      · exact h
    · rintro rfl
      exact ⟨(hpoles.symm.subset (Or.inr rfl)).1, hy₁⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedCellCore.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSourceCells.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isSourceTrackedBranchTube_of_sourceCells
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
    {D : SingularTwoCell M} {BdM B : Set M} (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {ι : M → E} (hιc : Continuous ι) (hι : Function.Injective ι)
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsCombinatorialManifold 3 L)
    {J Q C : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsPLSphere 1 J)
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hτ : hD.IsBranchDeckInvolution c J τ) (hρ : hD.IsTwoSidedBranchCollar c J Q C ρ)
    {R Γ : Geometry.SimplicialComplex ℝ E} (hRfin : R.faces.Finite) (hRL : IsSubdivision R L)
    {m : ℕ} (hm : 2 ≤ m) {cc : ℕ → E} {K : ℕ → Geometry.SimplicialComplex ℝ E}
    (hKfin : ∀ k, (K k).faces.Finite) (hK : ∀ k, IsConeBase (cc k) (K k))
    (hS : ∀ k, IsPLSphere 2 (K k).space)
    {y₀ y₁ : ℕ → E} {T : ℕ → Fin 4 → Set E} {γ : ℕ → Fin 4 → ℝ → E}
    (hγ : ∀ k i, IsPLHomeomorphOn (γ k i) (Icc 0 1) (T k i))
    (hγzero : ∀ k i, γ k i 0 = y₀ k) (hγone : ∀ k i, γ k i 1 = y₁ k)
    (hTT : ∀ k i j, i ≠ j → T k i ∩ T k j = {y₀ k, y₁ k})
    (hsep : ∀ k, ∀ i : Fin 4, ∀ U ⊆ (K k).space \ (T k i ∪ T k (i + 2)),
      IsPreconnected U → (U ∩ T k (i + 1)).Nonempty → (U ∩ T k (i + 3)).Nonempty → False)
    {q₀ q₁ : ℕ → (Fin 3 → ℝ) → E} {D₀ D₁ : ℕ → Set E}
    (hq₀ : ∀ k, IsPLHomeomorphOn (q₀ k) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₀ k))
    (hq₁ : ∀ k, IsPLHomeomorphOn (q₁ k) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₁ k))
    (hD₀S : ∀ k, D₀ k ⊆ (K k).space) (hD₁S : ∀ k, D₁ k ⊆ (K k).space)
    (hdis : ∀ k, Disjoint (D₀ k) (D₁ k)) (hy₀ : ∀ k, y₀ k ∈ D₀ k) (hy₁ : ∀ k, y₁ k ∈ D₁ k)
    (hcap : ∀ k < m, D₁ k = D₀ (k + 1)) (hcapc : D₁ m = D₀ 0)
    (hadj : ∀ k < m,
      coneSet (cc k) (K k).space ∩ coneSet (cc (k + 1)) (K (k + 1)).space = D₁ k)
    (hadjc : coneSet (cc m) (K m).space ∩ coneSet (cc 0) (K 0).space = D₀ 0)
    (hfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) →
      Disjoint (coneSet (cc j) (K j).space) (coneSet (cc k) (K k).space))
    (hN : ⋃ k ≤ m, coneSet (cc k) (K k).space = (derivedNeighborhood R Γ).space)
    (hcore : ⋃ k ≤ m, coneSet (cc k) {y₀ k, y₁ k} = ι '' hD.singularSet.branchCarrier c)
    (hpoles : ∀ k, (ι '' hD.singularSet.branchCarrier c) ∩ (K k).space = {y₀ k, y₁ k})
    {A : ℕ → Bool → Set (EuclideanSpace ℝ (Fin 2))}
    (hA : ∀ k b, IsCompact (A k b) ∧ A k b ⊆ C ∧ InjOn D (A k b))
    (hAA : ∀ k, Disjoint (A k false) (A k true))
    (hpre : ∀ k, ∀ x ∈ D.domain, ι (D x) ∈ coneSet (cc k) (K k).space →
      x ∈ A k false ∪ A k true)
    (hAc : ∀ k b, ∀ y ∈ hD.singularSet.branchCarrier c,
      ι y ∈ coneSet (cc k) (K k).space → y ∈ D '' (A k b ∩ J))
    (hread : ∀ k i, T k i = (K k).space ∩
      (ι ∘ D) '' (A k (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2))
    (htrace₀ : ∀ k i, ∃ x, q₀ k '' stdSimplexBoundary 2 ∩ T k i = {x} ∧
      T k i ∩ D₀ k = segment ℝ (y₀ k) x ∧ y₀ k ≠ x)
    (htrace₁ : ∀ k i, ∃ x, q₁ k '' stdSimplexBoundary 2 ∩ T k i = {x} ∧
      T k i ∩ D₁ k = segment ℝ (y₁ k) x ∧ y₁ k ≠ x)
    {α : Fin 4 → EuclideanSpace ℝ (Fin 2)} {v : Fin 4 → ℝ}
    (hαJ : ∀ i, α i ∈ J) (hv : ∀ i, v i ∈ Icc (-1 : ℝ) 1)
    (hray : ∀ i, ι (D (ρ (α i, v i))) ∈ T 0 i \ (D₀ 0 ∪ D₁ 0))
    (hbase : cc 0 = ι (D (α 0))) (hα2 : α 2 = α 0) (hα1 : α 1 = τ (α 0))
    (hα3 : α 3 = α 1) (hv0 : 0 < v 0) (hv1 : 0 < v 1) (hv2 : v 2 < 0) (hv3 : v 3 < 0) :
    ∃ (Pc : Geometry.SimplicialComplex ℝ (ℝ × ℝ)) (_ : Finite Pc.faces)
      (φ : (ℝ × ℝ) × ℝ → E) (u : ℝ × ℝ → ℝ × ℝ),
      IsSourceTrackedBranchTube hD c ι L J ρ (derivedNeighborhood R Γ) Pc φ u
        fourSpokeModelLeaf := by
  let H : ℕ → Set E := fun k => coneSet (cc k) (K k).space
  have hHclosed : ∀ k, IsClosed (H k) := by
    intro k
    let _ : Finite (K k).faces := (hKfin k).to_subtype
    change IsClosed (coneSet (cc k) (K k).space)
    rw [← coneComplex_space_eq_coneSet (hK k)]
    exact ((hK k).isPLBall_of_isPLSphere (hS k)).isPolyhedron.isClosed
  have hAdom : ∀ k b, A k b ⊆ D.domain :=
    fun k b => (hA k b).2.1.trans (hρ.2.2.1.trans interior_subset)
  have hΓcap : ∀ k, (ι '' hD.singularSet.branchCarrier c) ∩ D₀ k = {y₀ k} ∧
      (ι '' hD.singularSet.branchCarrier c) ∩ D₁ k = {y₁ k} :=
    fun k => inter_cap_eq_singleton_of_pair_inter (hpoles k) (hD₀S k) (hD₁S k)
      (hdis k) (hy₀ k) (hy₁ k)
  have hy₀Γ : ∀ k, y₀ k ∈ ι '' hD.singularSet.branchCarrier c :=
    fun k => ((hpoles k).symm.subset (Or.inl rfl)).1
  have hy₁Γ : ∀ k, y₁ k ∈ ι '' hD.singularSet.branchCarrier c :=
    fun k => ((hpoles k).symm.subset (Or.inr rfl)).1
  have hcover : ι '' hD.singularSet.branchCarrier c ⊆ ⋃ k ≤ m, H k := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hcore.symm ▸ hx)
    refine mem_iUnion₂.mpr ⟨k, hk, ?_⟩
    rcases mem_coneSet_iff.mp hxk with rfl | ⟨y, hy, t, ht, ht1, rfl⟩
    · exact mem_coneSet_iff.mpr (Or.inl rfl)
    · apply mem_coneSet_iff.mpr
      refine Or.inr ⟨y, ?_, t, ht, ht1, rfl⟩
      rcases hy with rfl | rfl
      · exact hD₀S k (hy₀ k)
      · exact hD₁S k (hy₁ k)
  have hcadj : ∀ k < m, (ι '' hD.singularSet.branchCarrier c) ∩ (H k ∩ H (k + 1)) =
      {y₁ k} := fun k hk => by rw [hadj k hk]; exact (hΓcap k).2
  have hcseam : (ι '' hD.singularSet.branchCarrier c) ∩ (H 0 ∩ H m) = {y₀ 0} := by
    rw [inter_comm (H 0), hadjc]
    exact (hΓcap 0).1
  let a₀ : hD.branchPreimage c := ⟨α 0, hτ.1.symm ▸ hαJ 0⟩
  obtain ⟨b, hb0, hb, hbc⟩ := hD.exists_source_sheet_labels_on_cyclic_cells hιc hι hJ hτ.1 a₀
    H A (fun k _ => hHclosed k) hcover (fun k u => (hA k u).1) hAdom
    (fun k u => (hA k u).2.2) hAA hpre hAc y₁ (fun k _ => hy₁Γ k) hcadj (hy₀Γ 0)
    hcseam hfar false
  let π : ℕ → Equiv.Perm (Fin 4) := fun k => fourSpokeSheetPerm (b k)
  have hπ0 : ∀ i, π 0 i = i := by
    intro i
    change fourSpokeSheetPerm (b 0) i = i
    rw [hb0]
    rfl
  let T' : ℕ → Fin 4 → Set E := fun k i => T k (π k i)
  have hcapread {Z : Set E} {k : ℕ} (hZ : Z ⊆ (K k).space) (i : Fin 4) :
      T k i ∩ Z = Z ∩ (ι ∘ D) ''
        (A k (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2) := by
    rw [hread]
    ext x
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hZ h.1, h.2⟩, h.1⟩⟩
  have hmatch {j k : ℕ} {i l : Fin 4} {Z : Set E}
      (hZ₁ : Z ⊆ (K j).space) (hZ₂ : Z ⊆ (K k).space)
      (hconn₁ : IsPreconnected (T j i ∩ Z)) (hconn₂ : IsPreconnected (T k l ∩ Z))
      (hside : (fourSpokeLabel i).2 = (fourSpokeLabel l).2)
      {a : EuclideanSpace ℝ (Fin 2)} (haJ : a ∈ J)
      (ha₁ : a ∈ A j (fourSpokeLabel i).1) (ha₂ : a ∈ A k (fourSpokeLabel l).1)
      (haZ : ι (D a) ∈ Z) : T j i ∩ Z = T k l ∩ Z := by
    rw [hcapread hZ₁ i, hcapread hZ₂ l]
    rw [hcapread hZ₁ i] at hconn₁
    rw [hcapread hZ₂ l] at hconn₂
    rw [← hside] at hconn₂ ⊢
    exact hD.source_quarter_cap_eq_of_common_source_point hιc hι hρ
      (fun u => (hA j u).1) (fun u => (hA k u).1) (hAdom j) (hAdom k)
      (fun u => (hA j u).2.2) (fun u => (hA k u).2.2) (hAA j) (hAA k)
      (fun x hx hxZ => hpre j x hx (subset_coneSet _ _ (hZ₁ hxZ)))
      (fun x hx hxZ => hpre k x hx (subset_coneSet _ _ (hZ₂ hxZ)))
      _ _ _ hconn₁ hconn₂ haJ ha₁ ha₂ haZ
  have hconn₀ : ∀ k i, IsPreconnected (T k i ∩ D₀ k) := by
    intro k i
    obtain ⟨x, -, hseg, -⟩ := htrace₀ k i
    rw [hseg]
    exact (convex_segment _ _).isPreconnected
  have hconn₁ : ∀ k i, IsPreconnected (T k i ∩ D₁ k) := by
    intro k i
    obtain ⟨x, -, hseg, -⟩ := htrace₁ k i
    rw [hseg]
    exact (convex_segment _ _).isPreconnected
  have harm : ∀ k < m, ∀ i, T' k i ∩ D₁ k = T' (k + 1) i ∩ D₀ (k + 1) := by
    intro k hk i
    obtain ⟨a, haJ, ha₁, ha₂, hay⟩ := hb k hk (fourSpokeLabel i).1
    change T k (π k i) ∩ D₁ k = T (k + 1) (π (k + 1) i) ∩ D₀ (k + 1)
    rw [← hcap k hk]
    refine hmatch (hD₁S k) (by rw [hcap k hk]; exact hD₀S (k + 1))
      (hconn₁ k _) (by rw [hcap k hk]; exact hconn₀ (k + 1) _)
      (by simp only [π, fourSpokeLabel_sheetPerm]) haJ ?_ ?_ ?_
    · simpa only [π, fourSpokeLabel_sheetPerm] using ha₁
    · simpa only [π, fourSpokeLabel_sheetPerm] using ha₂
    · rw [hay]
      exact hy₁ k
  have harmc : ∀ i, T' m i ∩ D₁ m = T' 0 (fourSpokeFlipPerm i) ∩ D₀ 0 := by
    intro i
    obtain ⟨a, haJ, ha₁, ha₂, haz⟩ := hbc (fourSpokeLabel i).1
    change T m (π m i) ∩ D₁ m = T 0 (π 0 (fourSpokeFlipPerm i)) ∩ D₀ 0
    rw [hcapc]
    refine hmatch (by rw [← hcapc]; exact hD₁S m) (hD₀S 0)
      (by rw [← hcapc]; exact hconn₁ m _) (hconn₀ 0 _)
      (by simp only [π, fourSpokeLabel_sheetPerm, fourSpokeLabel_flip]) haJ ?_ ?_ ?_
    · simpa only [π, fourSpokeLabel_sheetPerm] using ha₁
    · simpa only [π, fourSpokeLabel_sheetPerm, fourSpokeLabel_flip] using ha₂
    · rw [haz]
      exact hy₀ 0
  have hδexists : ∀ k i, ∃ δ : ℝ → E, IsPLHomeomorphOn δ (Icc 0 1) (T' k i) ∧
      δ 0 = y₀ k ∧ δ 1 = y₁ k ∧
      q₀ k '' stdSimplexBoundary 2 ∩ T' k i = {δ (1 / 4)} ∧
      q₁ k '' stdSimplexBoundary 2 ∩ T' k i = {δ (3 / 4)} ∧
      (k = 0 → δ (1 / 2) = ι (D (ρ (α i, v i)))) := by
    intro k i
    obtain ⟨x₀, hbd₀, hseg₀, hne₀⟩ := htrace₀ k (π k i)
    obtain ⟨x₁, hbd₁, hseg₁, hne₁⟩ := htrace₁ k (π k i)
    rw [← hγzero k (π k i)] at hseg₀ hne₀
    rw [← hγone k (π k i)] at hseg₁ hne₁
    by_cases hk : k = 0
    · subst k
      have hmid : ι (D (ρ (α i, v i))) ∈ T 0 (π 0 i) \ (D₀ 0 ∪ D₁ 0) := by
        rw [hπ0]
        exact hray i
      obtain ⟨δ, hδ, hδ0, hδa, hδb, hδc, hδ1⟩ :=
        (hγ 0 (π 0 i)).exists_parametrization_terminal_segments hseg₀ hseg₁ hne₀ hne₁ hmid
      exact ⟨δ, hδ, hδ0.trans (hγzero 0 _), hδ1.trans (hγone 0 _),
        hbd₀.trans (congrArg singleton hδa.symm), hbd₁.trans (congrArg singleton hδc.symm),
        fun _ => hδb⟩
    · obtain ⟨x, hx⟩ := (hγ k (π k i)).exists_mem_sdiff_of_disjoint_terminal_segments
        hseg₀ hseg₁ (hdis k)
      obtain ⟨δ, hδ, hδ0, hδa, -, hδc, hδ1⟩ :=
        (hγ k (π k i)).exists_parametrization_terminal_segments hseg₀ hseg₁ hne₀ hne₁ hx
      exact ⟨δ, hδ, hδ0.trans (hγzero k _), hδ1.trans (hγone k _),
        hbd₀.trans (congrArg singleton hδa.symm), hbd₁.trans (congrArg singleton hδc.symm),
        fun h => (hk h).elim⟩
  choose δ hδ hδ0 hδ1 hδcap0 hδcap1 hδmid using hδexists
  have hpt : ∀ k < m, ∀ i, δ k i (3 / 4) = δ (k + 1) i (1 / 4) := by
    intro k hk i
    have hq : IsPLHomeomorphOn (q₀ (k + 1)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₁ k) :=
      (hcap k hk).symm ▸ hq₀ (k + 1)
    exact eq_of_cap_boundary_singletons_of_inter_eq (hq₁ k) hq (hδcap1 k i) (hδcap0 (k + 1) i)
      (by simpa only [← hcap k hk] using harm k hk i)
  have hptc : ∀ i, δ m i (3 / 4) = δ 0 (fourSpokeFlipPerm i) (1 / 4) := by
    intro i
    exact eq_of_cap_boundary_singletons_of_inter_eq (hcapc ▸ hq₁ m) (hq₀ 0)
      (hδcap1 m i) (hδcap0 0 (fourSpokeFlipPerm i)) (by simpa only [hcapc] using harmc i)
  exact exists_isSourceTrackedBranchTube_of_markedCells hD hιc hι hL hJ hτ hRfin hRL hm
    hKfin hK hS hδ hδ0 hδ1
    (fun k i => by
      change T k (π k i) ⊆ (K k).space
      rw [hread]
      exact inter_subset_left)
    (fun k i j hij => hTT k (π k i) (π k j) ((π k).injective.ne hij))
    (fun k => fourSpoke_separated_sheetPerm (hsep k) (b k)) hq₀ hq₁ hD₀S hD₁S hdis
    hδcap0 hδcap1 hy₀ hy₁ hcap hcapc harm harmc hpt hptc hadj hadjc hfar hN hcore
    hαJ hv (fun i => hδmid 0 i rfl) hbase hα2 hα1 hα3 hv0 hv1 hv2 hv3

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSourceCells.lean ======
