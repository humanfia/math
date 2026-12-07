-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSectors.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeEdges.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSectorDisks.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeCrosscuts.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeCapFix.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeMarkedCell.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeChain.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CircleFourPoints
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscutExtension
import Submission.DG.Topology.PiecewiseLinear.FourArcSphere
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeModel

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSectors.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_param_of_sdiff_eq_inter_isOpen {S J W O : Set E} (hS : IsPLSphere 2 S)
    (hJ : IsPLSphere 1 J) (hJW : J ⊆ W) (hWS : W ⊆ S) (hWc : IsClosed W) (hO : IsOpen O)
    (hWO : W \ J = S ∩ O) (hne : (W \ J).Nonempty) (hne' : (S \ W).Nonempty) :
    ∃ r : (Fin 3 → ℝ) → E, IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) W ∧
      r '' stdSimplexBoundary 2 = J := by
  obtain ⟨D₁, D₂, hU, hI, f₁, f₂, hf₁, hf₂, hb₁, hb₂⟩ :=
    exists_disk_decomposition_of_isPLSphere_one_subset_two hS hJ (hJW.trans hWS)
  have hside : ∀ (D : Set E) (f : (Fin 3 → ℝ) → E), D ⊆ S →
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D → f '' stdSimplexBoundary 2 = J →
        D \ J ⊆ O ∨ D \ J ⊆ Wᶜ := by
    intro D f hDS hf hb
    have hc : IsPreconnected (D \ J) := by
      rw [← hb]
      exact hf.isConnected_sdiff_image_stdSimplexBoundary.isPreconnected
    refine isPreconnected_iff_subset_of_disjoint.mp hc O Wᶜ hO hWc.isOpen_compl ?_ ?_
    · intro x hx
      by_cases hxW : x ∈ W
      · have hxO : x ∈ S ∩ O := hWO ▸ ⟨hxW, hx.2⟩
        exact Or.inl hxO.2
      · exact Or.inr hxW
    · ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx hxO hxW
      have hxWJ : x ∈ W \ J := hWO ▸ ⟨hDS hx.1, hxO⟩
      exact hxW hxWJ.1
  have hD₁S : D₁ ⊆ S := hU ▸ subset_union_left
  have hD₂S : D₂ ⊆ S := hU ▸ subset_union_right
  have hJD₁ : J ⊆ D₁ := hI ▸ inter_subset_left
  have hJD₂ : J ⊆ D₂ := hI ▸ inter_subset_right
  obtain ⟨y, hyS, hyW⟩ := hne'
  obtain ⟨x, hxW, hxJ⟩ := hne
  have hyJ : y ∉ J := fun h => hyW (hJW h)
  have heq : ∀ (Da Db : Set E), Da ∪ Db = S → J ⊆ Da → Da \ J ⊆ O → Db \ J ⊆ Wᶜ →
      Da ⊆ S → W = Da := by
    intro Da Db hDab hJDa hDaO hDbW hDaS
    apply Subset.antisymm
    · intro z hzW
      by_cases hzJ : z ∈ J
      · exact hJDa hzJ
      · rcases (hDab.symm ▸ hWS hzW : z ∈ Da ∪ Db) with hz | hz
        · exact hz
        · exact absurd hzW (hDbW ⟨hz, hzJ⟩)
    · intro z hz
      by_cases hzJ : z ∈ J
      · exact hJW hzJ
      · have hzO : z ∈ S ∩ O := ⟨hDaS hz, hDaO ⟨hz, hzJ⟩⟩
        exact (hWO ▸ hzO : z ∈ W \ J).1
  rcases hside D₁ f₁ hD₁S hf₁ hb₁ with h₁ | h₁ <;> rcases hside D₂ f₂ hD₂S hf₂ hb₂ with h₂ | h₂
  · exfalso
    rcases (hU.symm ▸ hyS : y ∈ D₁ ∪ D₂) with hy | hy
    · exact hyW (hWO ▸ (⟨hyS, h₁ ⟨hy, hyJ⟩⟩ : y ∈ S ∩ O) : y ∈ W \ J).1
    · exact hyW (hWO ▸ (⟨hyS, h₂ ⟨hy, hyJ⟩⟩ : y ∈ S ∩ O) : y ∈ W \ J).1
  · exact ⟨f₁, heq D₁ D₂ hU hJD₁ h₁ h₂ hD₁S ▸ hf₁, hb₁⟩
  · exact ⟨f₂, heq D₂ D₁ ((union_comm _ _).trans hU) hJD₂ h₂ h₁ hD₂S ▸ hf₂, hb₂⟩
  · exfalso
    rcases (hU.symm ▸ hWS hxW : x ∈ D₁ ∪ D₂) with hx | hx
    · exact h₁ ⟨hx, hxJ⟩ hxW
    · exact h₂ ⟨hx, hxJ⟩ hxW

theorem exists_isPLHomeomorphOn_crosscut_move {W J β e : Set E} {u : (Fin 3 → ℝ) → E}
    (hu : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) W) (huJ : u '' stdSimplexBoundary 2 = J)
    {γ δ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) β) (hδ : IsPLHomeomorphOn δ (Icc 0 1) e)
    (hβW : β ⊆ W) (heW : e ⊆ W) (hβJ : β ∩ J = {γ 0, γ 1}) (heJ : e ∩ J = {γ 0, γ 1})
    (h0 : δ 0 = γ 0) (h1 : δ 1 = γ 1) :
    ∃ H : E → E, IsPLHomeomorphOn H W W ∧ EqOn H id J ∧ H '' β = e := by
  have hJ : IsPLSphere 1 J := huJ ▸ hu.isPLSphere_image_stdSimplexBoundary
  have hβ : IsPLBall 1 β := (isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hγ
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hk : IsPLHomeomorphOn (δ ∘ Function.invFunOn γ (Icc 0 1)) β e := hγ.symm.trans hδ
  have hk0 : (δ ∘ Function.invFunOn γ (Icc 0 1)) (γ 0) = γ 0 := by
    simp only [Function.comp_apply, hγ.bijOn.invOn_invFunOn.1 hmem0, h0]
  have hk1 : (δ ∘ Function.invFunOn γ (Icc 0 1)) (γ 1) = γ 1 := by
    simp only [Function.comp_apply, hγ.bijOn.invOn_invFunOn.1 hmem1, h1]
  obtain ⟨f, hf, hfJ, hfβ⟩ := exists_isPLHomeomorphOn_union hJ.isPolyhedron hβ.isPolyhedron
    hJ.isPolyhedron.isPLHomeomorphOn_id hk
    (by
      rw [inter_comm, hβJ]
      rintro x (rfl | rfl)
      · exact hk0.symm
      · exact hk1.symm)
    (by
      rw [inter_comm J β, hβJ, inter_comm J e, heJ]
      rintro y (rfl | rfl)
      · exact ⟨γ 0, Or.inl rfl, rfl⟩
      · exact ⟨γ 1, Or.inr rfl, rfl⟩)
  have hfJ' : f '' J = J := (hfJ.image_eq).trans (image_id J)
  have hfβ' : f '' β = e := hfβ.image_eq.trans hk.image_eq
  obtain ⟨G, hG, hGf⟩ := exists_isPLHomeomorphOn_eqOn_disk_crosscut hu huJ hu huJ hγ hβW
    (by rw [hβJ]) heW hf hfJ' hfβ'
  exact ⟨G, hG, fun x hx => (hGf (Or.inl hx)).trans (hfJ hx),
    (hGf.mono subset_union_right).image_eq.trans hfβ'⟩

end Generic

theorem fourSpokeModelLeaf_add_one (k : Fin 4) :
    fourSpokeModelLeaf (k + 1) = (-(fourSpokeModelLeaf k).2, (fourSpokeModelLeaf k).1) := by
  rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
  · change fourSpokeModelLeaf 1 = _
    simp [fourSpokeModelLeaf]
  · change fourSpokeModelLeaf 2 = _
    simp [fourSpokeModelLeaf]
  · change fourSpokeModelLeaf 3 = _
    simp [fourSpokeModelLeaf]
  · change fourSpokeModelLeaf 0 = _
    simp [fourSpokeModelLeaf]

theorem fourSpokeModelLeaf_add_two (k : Fin 4) :
    fourSpokeModelLeaf (k + 2) = -fourSpokeModelLeaf k := by
  rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
  · change fourSpokeModelLeaf 2 = _
    simp [fourSpokeModelLeaf]
  · change fourSpokeModelLeaf 3 = _
    simp [fourSpokeModelLeaf]
  · change fourSpokeModelLeaf 0 = _
    simp [fourSpokeModelLeaf]
  · change fourSpokeModelLeaf 1 = _
    simp [fourSpokeModelLeaf]

theorem fourSpokeModelLeaf_add_three (k : Fin 4) :
    fourSpokeModelLeaf (k + 3) = ((fourSpokeModelLeaf k).2, -(fourSpokeModelLeaf k).1) := by
  rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
  · change fourSpokeModelLeaf 3 = _
    simp [fourSpokeModelLeaf]
  · change fourSpokeModelLeaf 0 = _
    simp [fourSpokeModelLeaf]
  · change fourSpokeModelLeaf 1 = _
    simp [fourSpokeModelLeaf]
  · change fourSpokeModelLeaf 2 = _
    simp [fourSpokeModelLeaf]

theorem fourSpokeModelLeaf_norm (k : Fin 4) :
    (fourSpokeModelLeaf k).1 * (fourSpokeModelLeaf k).1 +
      (fourSpokeModelLeaf k).2 * (fourSpokeModelLeaf k).2 = 1 := by
  rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl <;> norm_num [fourSpokeModelLeaf]

theorem fin_four_ne_add_one (k : Fin 4) : k ≠ k + 1 := by
  rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl <;> decide

theorem fin_four_add_one_add_one (k : Fin 4) : k + 1 + 1 = k + 2 := by
  rw [add_assoc]
  rfl

def tubeLeafCoord (k : Fin 4) (p : ℝ × ℝ) : ℝ :=
  p.1 * (fourSpokeModelLeaf k).1 + p.2 * (fourSpokeModelLeaf k).2

theorem continuous_tubeLeafCoord (k : Fin 4) : Continuous (tubeLeafCoord k) :=
  (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)

theorem tubeLeafCoord_smul (k : Fin 4) (c : ℝ) (p : ℝ × ℝ) :
    tubeLeafCoord k (c • p) = c * tubeLeafCoord k p := by
  simp only [tubeLeafCoord, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem tubeLeafCoord_add (k : Fin 4) (p q : ℝ × ℝ) :
    tubeLeafCoord k (p + q) = tubeLeafCoord k p + tubeLeafCoord k q := by
  simp only [tubeLeafCoord, Prod.fst_add, Prod.snd_add]
  ring

theorem tubeLeafCoord_add_one (k : Fin 4) (p : ℝ × ℝ) :
    tubeLeafCoord (k + 1) p =
      -(p.1 * (fourSpokeModelLeaf k).2) + p.2 * (fourSpokeModelLeaf k).1 := by
  rw [tubeLeafCoord, fourSpokeModelLeaf_add_one]
  ring

theorem tubeLeafCoord_add_two (k : Fin 4) (p : ℝ × ℝ) :
    tubeLeafCoord (k + 2) p = -tubeLeafCoord k p := by
  rw [tubeLeafCoord, fourSpokeModelLeaf_add_two, tubeLeafCoord, Prod.fst_neg, Prod.snd_neg]
  ring

theorem tubeLeafCoord_self (k : Fin 4) : tubeLeafCoord k (fourSpokeModelLeaf k) = 1 :=
  fourSpokeModelLeaf_norm k

theorem tubeLeafCoord_add_one_self (k : Fin 4) :
    tubeLeafCoord (k + 1) (fourSpokeModelLeaf k) = 0 := by
  rw [tubeLeafCoord_add_one]
  ring

theorem tubeLeafCoord_self_add_one (k : Fin 4) :
    tubeLeafCoord k (fourSpokeModelLeaf (k + 1)) = 0 := by
  rw [tubeLeafCoord, fourSpokeModelLeaf_add_one]
  ring

theorem tubeLeafCoord_add_one_add_one (k : Fin 4) :
    tubeLeafCoord (k + 1) (fourSpokeModelLeaf (k + 1)) = 1 := by
  rw [tubeLeafCoord_add_one, fourSpokeModelLeaf_add_one]
  linear_combination fourSpokeModelLeaf_norm k

theorem eq_tubeLeafCoord_smul_add (k : Fin 4) (p : ℝ × ℝ) :
    p = tubeLeafCoord k p • fourSpokeModelLeaf k +
      tubeLeafCoord (k + 1) p • fourSpokeModelLeaf (k + 1) := by
  rw [tubeLeafCoord_add_one, fourSpokeModelLeaf_add_one]
  obtain ⟨x, y⟩ := p
  have hn := fourSpokeModelLeaf_norm k
  refine Prod.ext ?_ ?_
  · simp only [tubeLeafCoord, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination (-x) * hn
  · simp only [tubeLeafCoord, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination (-y) * hn

theorem smul_fourSpokeModelLeaf_mem_spliceSquare_iff (k : Fin 4) (c : ℝ) :
    c • fourSpokeModelLeaf k ∈ spliceSquare ↔ -1 ≤ c ∧ c ≤ 1 := by
  rw [mem_spliceSquare]
  rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl <;>
    simp only [fourSpokeModelLeaf, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, mul_neg] <;>
    constructor <;> intro h <;> first
      | exact ⟨by linarith [h.1.1, h.1.2, h.2.1, h.2.2], by linarith [h.1.1, h.1.2, h.2.1, h.2.2]⟩
      | exact ⟨⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩, by linarith [h.1, h.2],
          by linarith [h.1, h.2]⟩

theorem smul_fourSpokeModelLeaf_mem_spliceSquareBoundary_iff (k : Fin 4) {c : ℝ} (hc : 0 ≤ c) :
    c • fourSpokeModelLeaf k ∈ spliceSquareBoundary ↔ c = 1 := by
  rw [mem_spliceSquareBoundary, smul_fourSpokeModelLeaf_mem_spliceSquare_iff]
  rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl <;>
    simp only [fourSpokeModelLeaf, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, mul_neg] <;>
    constructor
  all_goals first
    | (rintro ⟨-, h⟩
       rcases h with h | h | h | h <;> linarith)
    | (rintro rfl
       norm_num)

theorem mem_tubeCellSphere_iff {p : (ℝ × ℝ) × ℝ} :
    p ∈ tubeCellSphere ↔ (p.1 ∈ spliceSquare ∧ (p.2 = 0 ∨ p.2 = 1)) ∨
      (p.1 ∈ spliceSquareBoundary ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) := by
  simp only [tubeCellSphere, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_Icc]

theorem mem_tubeCellArc_iff_tubeLeafCoord (k : Fin 4) {p : (ℝ × ℝ) × ℝ} :
    p ∈ tubeCellArc k ↔ p ∈ tubeCellSphere ∧ tubeLeafCoord (k + 1) p.1 = 0 ∧
      0 ≤ tubeLeafCoord k p.1 := by
  constructor
  · intro hp
    refine ⟨tubeCellArc_subset_tubeCellSphere k hp, ?_⟩
    obtain ⟨c, z, hc, -, -, rfl⟩ := mem_tubeMeridian_iff.mp hp
    rw [tubeLeafCoord_smul, tubeLeafCoord_smul, tubeLeafCoord_add_one_self, tubeLeafCoord_self]
    exact ⟨mul_zero c, by linarith [hc.1]⟩
  · rintro ⟨hS, h0, hc⟩
    have hp1 : p.1 = tubeLeafCoord k p.1 • fourSpokeModelLeaf k := by
      conv_lhs => rw [eq_tubeLeafCoord_smul_add k p.1, h0, zero_smul, add_zero]
    refine mem_tubeMeridian_iff.mpr ⟨tubeLeafCoord k p.1, p.2, ?_⟩
    rcases mem_tubeCellSphere_iff.mp hS with ⟨hsq, hz⟩ | ⟨hbd, hz0, hz1⟩
    · rw [hp1, smul_fourSpokeModelLeaf_mem_spliceSquare_iff] at hsq
      refine ⟨⟨hc, hsq.2⟩, ?_, Or.inr hz, Prod.ext hp1 rfl⟩
      rcases hz with h | h <;> rw [h] <;> norm_num
    · rw [hp1, smul_fourSpokeModelLeaf_mem_spliceSquareBoundary_iff k hc] at hbd
      refine ⟨⟨hc, hbd.le⟩, ⟨hz0, hz1⟩, Or.inl hbd, Prod.ext hp1 rfl⟩

def tubeSector (k : Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  tubeCellSphere ∩ {p | 0 ≤ tubeLeafCoord k p.1 ∧ 0 ≤ tubeLeafCoord (k + 1) p.1}

theorem isClosed_tubeCellSphere : IsClosed tubeCellSphere :=
  isPLSphere_tubeCellSphere.isPolyhedron.isCompact.isClosed

theorem isClosed_tubeSector (k : Fin 4) : IsClosed (tubeSector k) :=
  isClosed_tubeCellSphere.inter
    ((isClosed_le continuous_const ((continuous_tubeLeafCoord k).comp continuous_fst)).inter
      (isClosed_le continuous_const ((continuous_tubeLeafCoord (k + 1)).comp continuous_fst)))

theorem tubeCellArc_subset_tubeSector (k : Fin 4) : tubeCellArc k ⊆ tubeSector k := by
  intro p hp
  obtain ⟨hS, h0, hc⟩ := (mem_tubeCellArc_iff_tubeLeafCoord k).mp hp
  exact ⟨hS, hc, h0.ge⟩

theorem tubeCellArc_add_one_subset_tubeSector (k : Fin 4) :
    tubeCellArc (k + 1) ⊆ tubeSector k := by
  intro p hp
  obtain ⟨hS, h0, hc⟩ := (mem_tubeCellArc_iff_tubeLeafCoord (k + 1)).mp hp
  rw [fin_four_add_one_add_one, tubeLeafCoord_add_two, neg_eq_zero] at h0
  exact ⟨hS, h0.ge, hc⟩

theorem tubeSector_sdiff (k : Fin 4) :
    tubeSector k \ (tubeCellArc k ∪ tubeCellArc (k + 1)) =
      tubeCellSphere ∩ {p | 0 < tubeLeafCoord k p.1 ∧ 0 < tubeLeafCoord (k + 1) p.1} := by
  ext p
  constructor
  · rintro ⟨⟨hS, h1, h2⟩, hn⟩
    refine ⟨hS, lt_of_le_of_ne h1 fun h => hn (Or.inr ?_), lt_of_le_of_ne h2 fun h => hn
      (Or.inl ((mem_tubeCellArc_iff_tubeLeafCoord k).mpr ⟨hS, h.symm, h1⟩))⟩
    refine (mem_tubeCellArc_iff_tubeLeafCoord (k + 1)).mpr ⟨hS, ?_, h2⟩
    rw [fin_four_add_one_add_one, tubeLeafCoord_add_two, ← h, neg_zero]
  · rintro ⟨hS, h1, h2⟩
    refine ⟨⟨hS, h1.le, h2.le⟩, ?_⟩
    rintro (h | h)
    · exact h2.ne' ((mem_tubeCellArc_iff_tubeLeafCoord k).mp h).2.1
    · have h' := ((mem_tubeCellArc_iff_tubeLeafCoord (k + 1)).mp h).2.1
      rw [fin_four_add_one_add_one, tubeLeafCoord_add_two, neg_eq_zero] at h'
      exact h1.ne' h'

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSectors.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeEdges.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem tubeLeafCoord_zero (q : ℝ × ℝ) : tubeLeafCoord 0 q = q.1 := by
  simp [tubeLeafCoord, fourSpokeModelLeaf]

theorem tubeLeafCoord_one (q : ℝ × ℝ) : tubeLeafCoord 1 q = q.2 := by
  simp [tubeLeafCoord, fourSpokeModelLeaf]

theorem tubeLeafCoord_two (q : ℝ × ℝ) : tubeLeafCoord 2 q = -q.1 := by
  simp [tubeLeafCoord, fourSpokeModelLeaf]

theorem tubeLeafCoord_three (q : ℝ × ℝ) : tubeLeafCoord 3 q = -q.2 := by
  simp [tubeLeafCoord, fourSpokeModelLeaf]

theorem tubeLeafCoord_zero_add_one (q : ℝ × ℝ) : tubeLeafCoord (0 + 1) q = q.2 := by
  rw [tubeLeafCoord_add_one]
  simp [fourSpokeModelLeaf]

theorem tubeLeafCoord_one_add_one (q : ℝ × ℝ) : tubeLeafCoord (1 + 1) q = -q.1 := by
  rw [tubeLeafCoord_add_one]
  simp [fourSpokeModelLeaf]

theorem tubeLeafCoord_two_add_one (q : ℝ × ℝ) : tubeLeafCoord (2 + 1) q = -q.2 := by
  rw [tubeLeafCoord_add_one]
  simp [fourSpokeModelLeaf]

theorem tubeLeafCoord_three_add_one (q : ℝ × ℝ) : tubeLeafCoord (3 + 1) q = q.1 := by
  rw [tubeLeafCoord_add_one]
  simp [fourSpokeModelLeaf]

theorem exists_tubeLeafCoord_pos_of_notMem {p : (ℝ × ℝ) × ℝ} (hp : p ∈ tubeCellSphere)
    (hn : ∀ k, p ∉ tubeCellArc k) :
    ∃ j : Fin 4, 0 < tubeLeafCoord j p.1 ∧ 0 < tubeLeafCoord (j + 1) p.1 := by
  have hx : p.1.1 ≠ 0 := fun h => by
    rcases mem_tubeCellArc_union_of_fst_eq_zero hp h with h' | h'
    · exact hn 1 h'
    · exact hn 3 h'
  have hy : p.1.2 ≠ 0 := fun h => by
    rcases mem_tubeCellArc_union_of_snd_eq_zero hp h with h' | h'
    · exact hn 0 h'
    · exact hn 2 h'
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · exact ⟨2, by rw [tubeLeafCoord_two]; linarith, by rw [tubeLeafCoord_two_add_one]; linarith⟩
  · exact ⟨1, by rw [tubeLeafCoord_one]; linarith, by rw [tubeLeafCoord_one_add_one]; linarith⟩
  · exact ⟨3, by rw [tubeLeafCoord_three]; linarith,
      by rw [tubeLeafCoord_three_add_one]; linarith⟩
  · exact ⟨0, by rw [tubeLeafCoord_zero]; linarith, by rw [tubeLeafCoord_zero_add_one]; linarith⟩

theorem not_tubeLeafCoord_pos_pos_of_ne {j j' : Fin 4} (hjj : j ≠ j') (q : ℝ × ℝ) :
    ¬(0 < tubeLeafCoord j q ∧ 0 < tubeLeafCoord (j + 1) q ∧ 0 < tubeLeafCoord j' q ∧
      0 < tubeLeafCoord (j' + 1) q) := by
  rintro ⟨h1, h2, h3, h4⟩
  rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl <;>
    rcases fourSpokeIndexCases j' with rfl | rfl | rfl | rfl <;>
    simp only [tubeLeafCoord_zero, tubeLeafCoord_one, tubeLeafCoord_two, tubeLeafCoord_three,
      tubeLeafCoord_zero_add_one, tubeLeafCoord_one_add_one, tubeLeafCoord_two_add_one,
      tubeLeafCoord_three_add_one] at h1 h2 h3 h4 <;>
    first
    | exact absurd rfl hjj
    | linarith

theorem eq_or_eq_add_one_of_mem_tubeSector {m j : Fin 4} {h : ℝ}
    (hmem : (fourSpokeModelLeaf m, h) ∈ tubeSector j) : m = j ∨ m = j + 1 := by
  obtain ⟨-, h1, h2⟩ := hmem
  rcases fourSpokeIndexCases m with rfl | rfl | rfl | rfl <;>
    rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl <;>
    simp only [tubeLeafCoord_zero, tubeLeafCoord_one, tubeLeafCoord_two, tubeLeafCoord_three,
      tubeLeafCoord_zero_add_one, tubeLeafCoord_one_add_one, tubeLeafCoord_two_add_one,
      tubeLeafCoord_three_add_one, fourSpokeModelLeaf] at h1 h2 <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (exfalso; linarith)

noncomputable def tubeEdgeCoeffA (t : ℝ) : ℝ := if t ≤ 1 / 2 then 1 else 2 - 2 * t

noncomputable def tubeEdgeCoeffB (t : ℝ) : ℝ := if t ≤ 1 / 2 then 2 * t else 1

noncomputable def tubeEdgeParam (k : Fin 4) (h t : ℝ) : (ℝ × ℝ) × ℝ :=
  (tubeEdgeCoeffA t • fourSpokeModelLeaf k + tubeEdgeCoeffB t • fourSpokeModelLeaf (k + 1), h)

noncomputable def tubeEdge (k : Fin 4) (h : ℝ) : Set ((ℝ × ℝ) × ℝ) := tubeEdgeParam k h '' Icc 0 1

theorem tubeEdgeCoeff_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    tubeEdgeCoeffA t = 1 ∧ tubeEdgeCoeffB t = 2 * t :=
  ⟨ite_eq_left ht, ite_eq_left ht⟩

theorem tubeEdgeCoeff_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) :
    tubeEdgeCoeffA t = 2 - 2 * t ∧ tubeEdgeCoeffB t = 1 := by
  unfold tubeEdgeCoeffA tubeEdgeCoeffB
  split_ifs with h
  · constructor <;> linarith
  · exact ⟨rfl, rfl⟩

theorem tubeEdgeParam_zero (k : Fin 4) (h : ℝ) :
    tubeEdgeParam k h 0 = (fourSpokeModelLeaf k, h) := by
  obtain ⟨ha, hb⟩ := tubeEdgeCoeff_of_le (t := 0) (by norm_num)
  rw [tubeEdgeParam, ha, hb]
  simp

theorem tubeEdgeParam_one (k : Fin 4) (h : ℝ) :
    tubeEdgeParam k h 1 = (fourSpokeModelLeaf (k + 1), h) := by
  obtain ⟨ha, hb⟩ := tubeEdgeCoeff_of_ge (t := 1) (by norm_num)
  rw [tubeEdgeParam, ha, hb]
  simp

theorem tubeEdgeCoeff_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tubeEdgeCoeffA t ∈ Icc (0 : ℝ) 1 ∧ tubeEdgeCoeffB t ∈ Icc (0 : ℝ) 1 ∧
      (tubeEdgeCoeffA t = 1 ∨ tubeEdgeCoeffB t = 1) := by
  rcases le_total t (1 / 2) with h | h
  · obtain ⟨ha, hb⟩ := tubeEdgeCoeff_of_le h
    rw [ha, hb]
    exact ⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith [ht.1], by linarith⟩, Or.inl rfl⟩
  · obtain ⟨ha, hb⟩ := tubeEdgeCoeff_of_ge h
    rw [ha, hb]
    exact ⟨⟨by linarith [ht.2], by linarith⟩, ⟨zero_le_one, le_rfl⟩, Or.inr rfl⟩

theorem tubeLeafCoord_leaf_combination (k : Fin 4) (a b : ℝ) :
    tubeLeafCoord k (a • fourSpokeModelLeaf k + b • fourSpokeModelLeaf (k + 1)) = a ∧
      tubeLeafCoord (k + 1) (a • fourSpokeModelLeaf k + b • fourSpokeModelLeaf (k + 1)) = b := by
  rw [tubeLeafCoord_add, tubeLeafCoord_add, tubeLeafCoord_smul, tubeLeafCoord_smul,
    tubeLeafCoord_smul, tubeLeafCoord_smul, tubeLeafCoord_self, tubeLeafCoord_self_add_one,
    tubeLeafCoord_add_one_self, tubeLeafCoord_add_one_add_one]
  constructor <;> ring

theorem injOn_tubeEdgeParam (k : Fin 4) (h : ℝ) : InjOn (tubeEdgeParam k h) (Icc 0 1) := by
  intro t ht s hs hts
  have h1 := congrArg (fun p : (ℝ × ℝ) × ℝ => tubeLeafCoord k p.1) hts
  have h2 := congrArg (fun p : (ℝ × ℝ) × ℝ => tubeLeafCoord (k + 1) p.1) hts
  simp only [tubeEdgeParam, (tubeLeafCoord_leaf_combination k _ _).1,
    (tubeLeafCoord_leaf_combination k _ _).2] at h1 h2
  rcases le_total t (1 / 2) with ht' | ht' <;> rcases le_total s (1 / 2) with hs' | hs'
  · rw [(tubeEdgeCoeff_of_le ht').2, (tubeEdgeCoeff_of_le hs').2] at h2
    linarith
  · rw [(tubeEdgeCoeff_of_le ht').1, (tubeEdgeCoeff_of_ge hs').1] at h1
    rw [(tubeEdgeCoeff_of_le ht').2, (tubeEdgeCoeff_of_ge hs').2] at h2
    linarith
  · rw [(tubeEdgeCoeff_of_ge ht').1, (tubeEdgeCoeff_of_le hs').1] at h1
    rw [(tubeEdgeCoeff_of_ge ht').2, (tubeEdgeCoeff_of_le hs').2] at h2
    linarith
  · rw [(tubeEdgeCoeff_of_ge ht').1, (tubeEdgeCoeff_of_ge hs').1] at h1
    linarith

theorem isPiecewiseAffineOn_tubeEdgeParam (k : Fin 4) (h : ℝ) :
    IsPiecewiseAffineOn (tubeEdgeParam k h) (Icc 0 1) := by
  let r := fourSpokeModelLeaf k
  let r' := fourSpokeModelLeaf (k + 1)
  let A₁ : ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ := AffineMap.lineMap (r, h) (r + (2 : ℝ) • r', h)
  let A₂ : ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ := AffineMap.lineMap ((2 : ℝ) • r + r', h) (r', h)
  have h₁ : IsPiecewiseAffineOn (tubeEdgeParam k h) (Icc 0 (1 / 2)) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope A₁ isHPolytope_Icc).congr ?_
    intro t ht
    obtain ⟨ha, hb⟩ := tubeEdgeCoeff_of_le ht.2
    rw [tubeEdgeParam, ha, hb]
    simp only [A₁, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.mk_sub_mk, sub_self,
      Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add, add_sub_cancel_left, one_smul, r, r',
      smul_smul]
    rw [add_comm, mul_comm]
  have h₂ : IsPiecewiseAffineOn (tubeEdgeParam k h) (Icc (1 / 2) 1) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope A₂ isHPolytope_Icc).congr ?_
    intro t ht
    obtain ⟨ha, hb⟩ := tubeEdgeCoeff_of_ge ht.1
    rw [tubeEdgeParam, ha, hb]
    simp only [A₂, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.mk_sub_mk, sub_self,
      Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add, one_smul, r, r']
    congr 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] <;> ring
  have h12 := h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h12

theorem isPLHomeomorphOn_tubeEdgeParam (k : Fin 4) (h : ℝ) :
    IsPLHomeomorphOn (tubeEdgeParam k h) (Icc 0 1) (tubeEdge k h) :=
  isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    (isPiecewiseAffineOn_tubeEdgeParam k h) (injOn_tubeEdgeParam k h).bijOn_image

theorem mem_tubeEdge_iff {k : Fin 4} {h : ℝ} {p : (ℝ × ℝ) × ℝ} :
    p ∈ tubeEdge k h ↔ ∃ a b : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧ (a = 1 ∨ b = 1) ∧
      p = (a • fourSpokeModelLeaf k + b • fourSpokeModelLeaf (k + 1), h) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ha, hb, hab⟩ := tubeEdgeCoeff_mem ht
    exact ⟨_, _, ha, hb, hab, rfl⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    rcases hab with rfl | rfl
    · refine ⟨b / 2, ⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_⟩
      obtain ⟨h1, h2⟩ := tubeEdgeCoeff_of_le (t := b / 2) (by linarith [hb.2])
      rw [tubeEdgeParam, h1, h2]
      congr 3
      ring
    · refine ⟨1 - a / 2, ⟨by linarith [ha.2], by linarith [ha.1]⟩, ?_⟩
      obtain ⟨h1, h2⟩ := tubeEdgeCoeff_of_ge (t := 1 - a / 2) (by linarith [ha.2])
      rw [tubeEdgeParam, h1, h2]
      congr 3
      ring

theorem leaf_combination_mem_spliceSquareBoundary (k : Fin 4) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a = 1 ∨ b = 1) :
    a • fourSpokeModelLeaf k + b • fourSpokeModelLeaf (k + 1) ∈ spliceSquareBoundary := by
  rw [fourSpokeModelLeaf_add_one, mem_spliceSquareBoundary, mem_spliceSquare]
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl <;>
    simp only [fourSpokeModelLeaf, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_one, mul_zero,
      neg_zero, mul_neg, add_zero, zero_add] <;>
    refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩ <;>
    rcases hab with rfl | rfl <;> simp

theorem tubeEdge_subset_tubeSector (k : Fin 4) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    tubeEdge k h ⊆ tubeSector k := by
  intro p hp
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_tubeEdge_iff.mp hp
  refine ⟨Or.inr ⟨leaf_combination_mem_spliceSquareBoundary k ha hb hab, hh⟩, ?_, ?_⟩
  · rw [(tubeLeafCoord_leaf_combination k a b).1]
    exact ha.1
  · rw [(tubeLeafCoord_leaf_combination k a b).2]
    exact hb.1

theorem tubeEdge_subset_tubeCellSphere (k : Fin 4) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    tubeEdge k h ⊆ tubeCellSphere := fun _ hp => (tubeEdge_subset_tubeSector k hh hp).1

theorem fourSpokeModelLeaf_mem_tubeCellArc (k : Fin 4) {h : ℝ} (hh : h = 0 ∨ h = 1) :
    (fourSpokeModelLeaf k, h) ∈ tubeCellArc k :=
  mem_tubeMeridian_iff.mpr ⟨1, h, ⟨zero_le_one, le_rfl⟩, by rcases hh with rfl | rfl <;> norm_num,
    Or.inl rfl, by rw [one_smul]⟩

theorem tubeEdge_inter_tubeCellArc (k : Fin 4) {h : ℝ} (hh : h = 0 ∨ h = 1) :
    tubeEdge k h ∩ (tubeCellArc k ∪ tubeCellArc (k + 1)) =
      {(fourSpokeModelLeaf k, h), (fourSpokeModelLeaf (k + 1), h)} := by
  have hh' : h ∈ Icc (0 : ℝ) 1 := by rcases hh with rfl | rfl <;> norm_num
  ext p
  constructor
  · rintro ⟨hp, hA | hA⟩
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_tubeEdge_iff.mp hp
      have h0 := ((mem_tubeCellArc_iff_tubeLeafCoord k).mp hA).2.1
      rw [(tubeLeafCoord_leaf_combination k a b).2] at h0
      subst h0
      rcases hab with rfl | h1
      · left
        simp
      · norm_num at h1
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_tubeEdge_iff.mp hp
      have h0 := ((mem_tubeCellArc_iff_tubeLeafCoord (k + 1)).mp hA).2.1
      rw [fin_four_add_one_add_one, tubeLeafCoord_add_two,
        (tubeLeafCoord_leaf_combination k a b).1, neg_eq_zero] at h0
      subst h0
      rcases hab with h1 | rfl
      · norm_num at h1
      · right
        simp
  · rintro (rfl | rfl)
    · exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, tubeEdgeParam_zero k h⟩,
        Or.inl (fourSpokeModelLeaf_mem_tubeCellArc k hh)⟩
    · exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, tubeEdgeParam_one k h⟩,
        Or.inr (fourSpokeModelLeaf_mem_tubeCellArc (k + 1) hh)⟩

theorem mem_tubeEdge_of_mem_spliceSquareBoundary {k : Fin 4} {q : ℝ × ℝ} (h : ℝ)
    (hq : q ∈ spliceSquareBoundary) (h1 : 0 ≤ tubeLeafCoord k q)
    (h2 : 0 ≤ tubeLeafCoord (k + 1) q) : (q, h) ∈ tubeEdge k h := by
  rw [mem_spliceSquareBoundary, mem_spliceSquare] at hq
  obtain ⟨⟨⟨hx0, hx1⟩, hy0, hy1⟩, hb⟩ := hq
  refine mem_tubeEdge_iff.mpr ⟨tubeLeafCoord k q, tubeLeafCoord (k + 1) q, ?_, ?_, ?_,
    Prod.ext (eq_tubeLeafCoord_smul_add k q) rfl⟩
  · rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl <;>
      simp only [tubeLeafCoord_zero, tubeLeafCoord_one, tubeLeafCoord_two, tubeLeafCoord_three,
        mem_Icc] at h1 ⊢ <;>
      constructor <;> linarith
  · rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl <;>
      simp only [tubeLeafCoord_zero_add_one, tubeLeafCoord_one_add_one,
        tubeLeafCoord_two_add_one, tubeLeafCoord_three_add_one, mem_Icc] at h2 ⊢ <;>
      constructor <;> linarith
  · rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl <;>
      simp only [tubeLeafCoord_zero, tubeLeafCoord_one, tubeLeafCoord_two, tubeLeafCoord_three,
        tubeLeafCoord_zero_add_one, tubeLeafCoord_one_add_one, tubeLeafCoord_two_add_one,
        tubeLeafCoord_three_add_one] at h1 h2 ⊢ <;>
      rcases hb with hb | hb | hb | hb <;>
      first
      | (left; linarith)
      | (right; linarith)

theorem iUnion_tubeEdge (h : ℝ) :
    (⋃ k, tubeEdge k h) = spliceSquareBoundary ×ˢ ({h} : Set ℝ) := by
  apply Subset.antisymm
  · refine iUnion_subset fun k p hp => ?_
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_tubeEdge_iff.mp hp
    exact ⟨leaf_combination_mem_spliceSquareBoundary k ha hb hab, rfl⟩
  · rintro ⟨q, z⟩ ⟨hq, hz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    have hquad : ∃ k : Fin 4, 0 ≤ tubeLeafCoord k q ∧ 0 ≤ tubeLeafCoord (k + 1) q := by
      rcases le_total 0 q.1 with hx | hx <;> rcases le_total 0 q.2 with hy | hy
      · exact ⟨0, by rw [tubeLeafCoord_zero]; exact hx,
          by rw [tubeLeafCoord_zero_add_one]; exact hy⟩
      · exact ⟨3, by rw [tubeLeafCoord_three]; linarith,
          by rw [tubeLeafCoord_three_add_one]; exact hx⟩
      · exact ⟨1, by rw [tubeLeafCoord_one]; exact hy,
          by rw [tubeLeafCoord_one_add_one]; linarith⟩
      · exact ⟨2, by rw [tubeLeafCoord_two]; linarith,
          by rw [tubeLeafCoord_two_add_one]; linarith⟩
    obtain ⟨k, h1, h2⟩ := hquad
    exact mem_iUnion.mpr ⟨k, mem_tubeEdge_of_mem_spliceSquareBoundary z hq h1 h2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeEdges.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSectorDisks.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isPLSphere_one_tubeCellArc_union {i j : Fin 4} (hij : i ≠ j) :
    IsPLSphere 1 (tubeCellArc i ∪ tubeCellArc j) := by
  refine isPLSphere_one_union_of_isPLHomeomorphOn_Icc (isPLHomeomorphOn_tubeCellArc i)
    (isPLHomeomorphOn_tubeCellArc j) ?_ ?_ ?_
  · rw [tubeMeridianParam_zero, tubeMeridianParam_zero]
  · rw [tubeMeridianParam_one, tubeMeridianParam_one]
  · rw [tubeCellArc_inter hij, tubeMeridianParam_zero, tubeMeridianParam_one]

theorem tubeLeafCoord_add_two_self (k : Fin 4) :
    tubeLeafCoord k (fourSpokeModelLeaf (k + 2)) = -1 := by
  rw [fourSpokeModelLeaf_add_two, ← neg_one_smul ℝ (fourSpokeModelLeaf k), tubeLeafCoord_smul,
    tubeLeafCoord_self]
  norm_num

theorem notMem_tubeSector_of_add_two (k : Fin 4) (h : ℝ) :
    (fourSpokeModelLeaf (k + 2), h) ∉ tubeSector k := fun hp => by
  have h1 : 0 ≤ tubeLeafCoord k (fourSpokeModelLeaf (k + 2)) := hp.2.1
  rw [tubeLeafCoord_add_two_self] at h1
  norm_num at h1

theorem mem_tubeCellSphere_bounds {q : (ℝ × ℝ) × ℝ} (hq : q ∈ tubeCellSphere) :
    q.1 ∈ spliceSquare ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := by
  rcases mem_tubeCellSphere_iff.mp hq with ⟨hs, h | h⟩ | ⟨hb, h0, h1⟩
  · exact ⟨hs, by linarith, by linarith⟩
  · exact ⟨hs, by linarith, by linarith⟩
  · exact ⟨hb.1, h0, h1⟩

theorem tubeCellSphere_snd_eq_of_lt {q : (ℝ × ℝ) × ℝ} (hq : q ∈ tubeCellSphere)
    (h1 : -1 < q.1.1) (h2 : q.1.1 < 1) (h3 : -1 < q.1.2) (h4 : q.1.2 < 1) :
    q.2 = 0 ∨ q.2 = 1 := by
  rcases mem_tubeCellSphere_iff.mp hq with ⟨-, h⟩ | ⟨hb, -⟩
  · exact h
  · exfalso
    rcases hb.2 with h | h | h | h <;> linarith

theorem exists_tubeSector_param (k : Fin 4) :
    ∃ u : (Fin 3 → ℝ) → (ℝ × ℝ) × ℝ, IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (tubeSector k) ∧
      u '' stdSimplexBoundary 2 = tubeCellArc k ∪ tubeCellArc (k + 1) := by
  have hO : IsOpen {p : (ℝ × ℝ) × ℝ | 0 < tubeLeafCoord k p.1 ∧ 0 < tubeLeafCoord (k + 1) p.1} :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) ((continuous_tubeLeafCoord k).comp continuous_fst)).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ)))
        ((continuous_tubeLeafCoord (k + 1)).comp continuous_fst))
  have hc := tubeLeafCoord_leaf_combination k 1 (1 / 2)
  refine exists_param_of_sdiff_eq_inter_isOpen isPLSphere_tubeCellSphere
    (isPLSphere_one_tubeCellArc_union (fin_four_ne_add_one k))
    (union_subset (tubeCellArc_subset_tubeSector k) (tubeCellArc_add_one_subset_tubeSector k))
    (fun p hp => hp.1) (isClosed_tubeSector k) hO (tubeSector_sdiff k) ?_ ?_
  · rw [tubeSector_sdiff]
    refine ⟨((1 : ℝ) • fourSpokeModelLeaf k + (1 / 2 : ℝ) • fourSpokeModelLeaf (k + 1), 0),
      tubeEdge_subset_tubeCellSphere k (h := 0) (by norm_num)
        (mem_tubeEdge_iff.mpr ⟨1, 1 / 2, by norm_num, by norm_num, Or.inl rfl, rfl⟩), ?_, ?_⟩
    · change 0 < tubeLeafCoord k
        ((1 : ℝ) • fourSpokeModelLeaf k + (1 / 2 : ℝ) • fourSpokeModelLeaf (k + 1))
      rw [hc.1]
      norm_num
    · change 0 < tubeLeafCoord (k + 1)
        ((1 : ℝ) • fourSpokeModelLeaf k + (1 / 2 : ℝ) • fourSpokeModelLeaf (k + 1))
      rw [hc.2]
      norm_num
  · exact ⟨(fourSpokeModelLeaf (k + 2), 1 / 2),
      mem_tubeCellSphere_iff.mpr (Or.inr ⟨fourSpokeModelLeaf_mem_spliceSquareBoundary _,
        by norm_num, by norm_num⟩), notMem_tubeSector_of_add_two k _⟩

noncomputable def tubeUpperArc (k : Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  tubeMeridianParam (fourSpokeModelLeaf k) '' Icc (1 / 4) 1

noncomputable def tubeUpperArcParam (k : Fin 4) (t : ℝ) : (ℝ × ℝ) × ℝ :=
  tubeMeridianParam (fourSpokeModelLeaf k) ((1 - 1 / 4) * t + 1 / 4)

theorem isPLHomeomorphOn_tubeUpperArcParam (k : Fin 4) :
    IsPLHomeomorphOn (tubeUpperArcParam k) (Icc 0 1) (tubeUpperArc k) :=
  isPLHomeomorphOn_comp_mul_add_Icc (isPLHomeomorphOn_tubeCellArc k) (by norm_num) (by norm_num)
    le_rfl

theorem tubeUpperArcParam_zero (k : Fin 4) :
    tubeUpperArcParam k 0 = (fourSpokeModelLeaf k, 0) := by
  rw [tubeUpperArcParam, show (1 - 1 / 4 : ℝ) * 0 + 1 / 4 = 1 / 4 by norm_num,
    tubeMeridianParam_quarter]

theorem tubeUpperArcParam_one (k : Fin 4) :
    tubeUpperArcParam k 1 = ((0 : ℝ × ℝ), (1 : ℝ)) := by
  rw [tubeUpperArcParam, show (1 - 1 / 4 : ℝ) * 1 + 1 / 4 = 1 by norm_num, tubeMeridianParam_one]

theorem tubeUpperArc_subset_tubeCellArc (k : Fin 4) : tubeUpperArc k ⊆ tubeCellArc k :=
  image_mono (Icc_subset_Icc (by norm_num) le_rfl)

def tubeUpperPart : Set ((ℝ × ℝ) × ℝ) :=
  spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1 ∪ spliceSquare ×ˢ ({1} : Set ℝ)

theorem isClosed_tubeUpperPart : IsClosed tubeUpperPart := by
  have hb : IsClosed spliceSquareBoundary := by
    rw [spliceSquareBoundary_eq_frontier]
    exact isClosed_frontier
  exact (hb.prod isClosed_Icc).union (isHPolytope_spliceSquare.1.isClosed.prod isClosed_singleton)

theorem mem_tubeUpperPart_of_pos {p : (ℝ × ℝ) × ℝ} (hp : p ∈ tubeCellSphere) (hz : 0 < p.2) :
    p ∈ tubeUpperPart := by
  rcases mem_tubeCellSphere_iff.mp hp with ⟨hq, hz' | hz'⟩ | ⟨hq, h0, h1⟩
  · exact absurd hz' hz.ne'
  · exact Or.inr ⟨hq, hz'⟩
  · exact Or.inl ⟨hq, h0, h1⟩

theorem mem_tubeUpperArc_of_mem_tubeCellArc {k : Fin 4} {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ tubeCellArc k) (hu : p ∈ tubeUpperPart) : p ∈ tubeUpperArc k := by
  obtain ⟨t, ht, rfl⟩ := hp
  rcases le_or_gt (1 / 4) t with h | h
  · exact ⟨t, ⟨h, ht.2⟩, rfl⟩
  · exfalso
    rw [tubeMeridianParam, tubeMeridianCoeff_of_le h.le, tubeMeridianHeight_of_le h.le] at hu
    rcases hu with ⟨hb, -⟩ | ⟨-, h1⟩
    · have := (smul_fourSpokeModelLeaf_mem_spliceSquareBoundary_iff k
        (by linarith [ht.1] : (0 : ℝ) ≤ 4 * t)).mp hb
      linarith
    · norm_num at h1

theorem tubeUpperArc_subset_tubeUpperPart (k : Fin 4) : tubeUpperArc k ⊆ tubeUpperPart := by
  rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
  rcases le_total t (3 / 4) with h | h
  · rw [tubeMeridianParam, tubeMeridianCoeff_of_mem h1 h, tubeMeridianHeight_of_mem h1 h,
      one_smul]
    exact Or.inl ⟨fourSpokeModelLeaf_mem_spliceSquareBoundary k, by linarith, by linarith⟩
  · rw [tubeMeridianParam, tubeMeridianHeight_of_ge h]
    exact Or.inr ⟨smul_mem_spliceSquare (fourSpokeModelLeaf_mem_spliceSquareBoundary k).1
      (tubeMeridianCoeff_mem ⟨by linarith, h2⟩), mem_singleton _⟩

theorem tubeEdge_subset_tubeUpperPart (k : Fin 4) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    tubeEdge k h ⊆ tubeUpperPart := by
  intro p hp
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_tubeEdge_iff.mp hp
  exact Or.inl ⟨leaf_combination_mem_spliceSquareBoundary k ha hb hab, hh⟩

theorem tubeEdge_inter_tubeUpperArc_add_one (k : Fin 4) :
    tubeEdge k 0 ∩ tubeUpperArc (k + 1) = {(fourSpokeModelLeaf (k + 1), (0 : ℝ))} := by
  apply Subset.antisymm
  · rintro p ⟨hpe, hpa⟩
    have hmem : p ∈ tubeEdge k 0 ∩ (tubeCellArc k ∪ tubeCellArc (k + 1)) :=
      ⟨hpe, Or.inr (tubeUpperArc_subset_tubeCellArc (k + 1) hpa)⟩
    rw [tubeEdge_inter_tubeCellArc k (Or.inl rfl)] at hmem
    rcases hmem with rfl | rfl
    · exfalso
      have h0 := ((mem_tubeCellArc_iff_tubeLeafCoord (k + 1)).mp
        (tubeUpperArc_subset_tubeCellArc (k + 1) hpa)).2.1
      rw [fin_four_add_one_add_one, tubeLeafCoord_add_two] at h0
      change -tubeLeafCoord k (fourSpokeModelLeaf k) = 0 at h0
      rw [tubeLeafCoord_self] at h0
      norm_num at h0
    · rfl
  · rintro p rfl
    exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, tubeEdgeParam_one k 0⟩,
      ⟨1 / 4, ⟨le_rfl, by norm_num⟩, tubeMeridianParam_quarter _⟩⟩

theorem tubeUpperArc_inter_tubeEdge (k : Fin 4) :
    tubeUpperArc k ∩ tubeEdge k 0 = {(fourSpokeModelLeaf k, (0 : ℝ))} := by
  apply Subset.antisymm
  · rintro p ⟨hpa, hpe⟩
    have hmem : p ∈ tubeEdge k 0 ∩ (tubeCellArc k ∪ tubeCellArc (k + 1)) :=
      ⟨hpe, Or.inl (tubeUpperArc_subset_tubeCellArc k hpa)⟩
    rw [tubeEdge_inter_tubeCellArc k (Or.inl rfl)] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · exfalso
      have h0 := ((mem_tubeCellArc_iff_tubeLeafCoord k).mp
        (tubeUpperArc_subset_tubeCellArc k hpa)).2.1
      change tubeLeafCoord (k + 1) (fourSpokeModelLeaf (k + 1)) = 0 at h0
      rw [tubeLeafCoord_add_one_add_one] at h0
      norm_num at h0
  · rintro p rfl
    exact ⟨⟨1 / 4, ⟨le_rfl, by norm_num⟩, tubeMeridianParam_quarter _⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, tubeEdgeParam_zero k 0⟩⟩

theorem tubeUpperArc_inter_tubeUpperArc_add_one (k : Fin 4) :
    tubeUpperArc k ∩ tubeUpperArc (k + 1) = {((0 : ℝ × ℝ), (1 : ℝ))} := by
  apply Subset.antisymm
  · rintro p ⟨hp, hq⟩
    have hmem : p ∈ tubeCellArc k ∩ tubeCellArc (k + 1) :=
      ⟨tubeUpperArc_subset_tubeCellArc k hp, tubeUpperArc_subset_tubeCellArc (k + 1) hq⟩
    rw [tubeCellArc_inter (fin_four_ne_add_one k)] at hmem
    rcases hmem with rfl | rfl
    · exfalso
      obtain ⟨t, ht, hte⟩ := hp
      have h0 : tubeMeridianParam (fourSpokeModelLeaf k) t =
          tubeMeridianParam (fourSpokeModelLeaf k) 0 := by
        rw [hte, tubeMeridianParam_zero]
      have := injOn_tubeMeridianParam (fourSpokeModelLeaf_ne_zero k)
        ⟨by linarith [ht.1], ht.2⟩ ⟨le_rfl, zero_le_one⟩ h0
      linarith [ht.1]
    · exact mem_singleton _
  · rintro p rfl
    exact ⟨⟨1, ⟨by norm_num, le_rfl⟩, tubeMeridianParam_one _⟩,
      ⟨1, ⟨by norm_num, le_rfl⟩, tubeMeridianParam_one _⟩⟩

theorem exists_tubeSectorUpper_boundary_param (k : Fin 4) :
    ∃ l : ℝ → (ℝ × ℝ) × ℝ, IsPLHomeomorphOn l (Icc 0 1) (tubeEdge k 0 ∪ tubeUpperArc (k + 1)) ∧
      l 0 = (fourSpokeModelLeaf k, 0) ∧ l 1 = ((0 : ℝ × ℝ), (1 : ℝ)) := by
  obtain ⟨l, hl, hl0, -, hl1⟩ := exists_isPLHomeomorphOn_Icc_concat
    (isPLHomeomorphOn_tubeEdgeParam k 0) (isPLHomeomorphOn_tubeUpperArcParam (k + 1))
    (by rw [tubeUpperArcParam_zero, tubeEdgeParam_one])
    (by rw [tubeEdgeParam_one]; exact tubeEdge_inter_tubeUpperArc_add_one k)
  exact ⟨l, hl, hl0.trans (tubeEdgeParam_zero k 0), hl1.trans (tubeUpperArcParam_one (k + 1))⟩

theorem isPLSphere_one_tubeSectorUpper_boundary (k : Fin 4) :
    IsPLSphere 1 (tubeUpperArc k ∪ (tubeEdge k 0 ∪ tubeUpperArc (k + 1))) := by
  obtain ⟨l, hl, hl0, hl1⟩ := exists_tubeSectorUpper_boundary_param k
  refine isPLSphere_one_union_of_isPLHomeomorphOn_Icc (isPLHomeomorphOn_tubeUpperArcParam k) hl
    (by rw [hl0, tubeUpperArcParam_zero]) (by rw [hl1, tubeUpperArcParam_one]) ?_
  rw [tubeUpperArcParam_zero, tubeUpperArcParam_one, inter_union_distrib_left,
    tubeUpperArc_inter_tubeEdge, tubeUpperArc_inter_tubeUpperArc_add_one, singleton_union]

def tubeSectorUpper (k : Fin 4) : Set ((ℝ × ℝ) × ℝ) := tubeSector k ∩ tubeUpperPart

def tubeSectorLower (k : Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  tubeSector k ∩ spliceSquare ×ˢ ({0} : Set ℝ)

theorem tubeSectorUpper_sdiff (k : Fin 4) :
    tubeSectorUpper k \ (tubeUpperArc k ∪ (tubeEdge k 0 ∪ tubeUpperArc (k + 1))) =
      tubeCellSphere ∩
        {p | 0 < tubeLeafCoord k p.1 ∧ 0 < tubeLeafCoord (k + 1) p.1 ∧ 0 < p.2} := by
  ext p
  constructor
  · rintro ⟨⟨⟨hS, h1, h2⟩, hU⟩, hJ⟩
    refine ⟨hS, ?_, ?_, ?_⟩
    · rcases h1.lt_or_eq with h1' | h1'
      · exact h1'
      · exfalso
        refine hJ (Or.inr (Or.inr (mem_tubeUpperArc_of_mem_tubeCellArc ?_ hU)))
        refine (mem_tubeCellArc_iff_tubeLeafCoord (k + 1)).mpr ⟨hS, ?_, h2⟩
        rw [fin_four_add_one_add_one, tubeLeafCoord_add_two, ← h1', neg_zero]
    · rcases h2.lt_or_eq with h2' | h2'
      · exact h2'
      · exfalso
        exact hJ (Or.inl (mem_tubeUpperArc_of_mem_tubeCellArc
          ((mem_tubeCellArc_iff_tubeLeafCoord k).mpr ⟨hS, h2'.symm, h1⟩) hU))
    · rcases hU with ⟨hq, hz0, -⟩ | ⟨-, hz⟩
      · rcases hz0.lt_or_eq with hz0' | hz0'
        · exact hz0'
        · exfalso
          refine hJ (Or.inr (Or.inl ?_))
          have hpe : p = (p.1, 0) := Prod.ext rfl hz0'.symm
          rw [hpe]
          exact mem_tubeEdge_of_mem_spliceSquareBoundary 0 hq h1 h2
      · rw [mem_singleton_iff] at hz
        rw [hz]
        norm_num
  · rintro ⟨hS, h1, h2, hz⟩
    refine ⟨⟨⟨hS, h1.le, h2.le⟩, mem_tubeUpperPart_of_pos hS hz⟩, ?_⟩
    rintro (hp | hp | hp)
    · have := ((mem_tubeCellArc_iff_tubeLeafCoord k).mp
        (tubeUpperArc_subset_tubeCellArc k hp)).2.1
      linarith
    · obtain ⟨a, b, -, -, -, rfl⟩ := mem_tubeEdge_iff.mp hp
      exact lt_irrefl _ hz
    · have := ((mem_tubeCellArc_iff_tubeLeafCoord (k + 1)).mp
        (tubeUpperArc_subset_tubeCellArc (k + 1) hp)).2.1
      rw [fin_four_add_one_add_one, tubeLeafCoord_add_two] at this
      linarith

theorem exists_tubeSectorUpper_param (k : Fin 4) :
    ∃ u : (Fin 3 → ℝ) → (ℝ × ℝ) × ℝ,
      IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (tubeSectorUpper k) ∧
        u '' stdSimplexBoundary 2 = tubeUpperArc k ∪ (tubeEdge k 0 ∪ tubeUpperArc (k + 1)) := by
  have hO : IsOpen {p : (ℝ × ℝ) × ℝ |
      0 < tubeLeafCoord k p.1 ∧ 0 < tubeLeafCoord (k + 1) p.1 ∧ 0 < p.2} :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) ((continuous_tubeLeafCoord k).comp continuous_fst)).inter
      ((isOpen_lt (continuous_const (y := (0 : ℝ)))
        ((continuous_tubeLeafCoord (k + 1)).comp continuous_fst)).inter
        (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd))
  have hc := tubeLeafCoord_leaf_combination k 1 (1 / 2)
  have hJW : tubeUpperArc k ∪ (tubeEdge k 0 ∪ tubeUpperArc (k + 1)) ⊆ tubeSectorUpper k := by
    refine union_subset (fun p hp => ⟨tubeCellArc_subset_tubeSector k
      (tubeUpperArc_subset_tubeCellArc k hp), tubeUpperArc_subset_tubeUpperPart k hp⟩)
      (union_subset (fun p hp => ⟨tubeEdge_subset_tubeSector k (by norm_num) hp,
        tubeEdge_subset_tubeUpperPart k (by norm_num) hp⟩) (fun p hp =>
          ⟨tubeCellArc_add_one_subset_tubeSector k (tubeUpperArc_subset_tubeCellArc (k + 1) hp),
            tubeUpperArc_subset_tubeUpperPart (k + 1) hp⟩))
  refine exists_param_of_sdiff_eq_inter_isOpen isPLSphere_tubeCellSphere
    (isPLSphere_one_tubeSectorUpper_boundary k) hJW (fun p hp => hp.1.1)
    ((isClosed_tubeSector k).inter isClosed_tubeUpperPart) hO (tubeSectorUpper_sdiff k) ?_ ?_
  · rw [tubeSectorUpper_sdiff]
    refine ⟨((1 : ℝ) • fourSpokeModelLeaf k + (1 / 2 : ℝ) • fourSpokeModelLeaf (k + 1), 1 / 2),
      tubeEdge_subset_tubeCellSphere k (h := 1 / 2) (by norm_num)
        (mem_tubeEdge_iff.mpr ⟨1, 1 / 2, by norm_num, by norm_num, Or.inl rfl, rfl⟩), ?_, ?_,
          by norm_num⟩
    · change 0 < tubeLeafCoord k
        ((1 : ℝ) • fourSpokeModelLeaf k + (1 / 2 : ℝ) • fourSpokeModelLeaf (k + 1))
      rw [hc.1]
      norm_num
    · change 0 < tubeLeafCoord (k + 1)
        ((1 : ℝ) • fourSpokeModelLeaf k + (1 / 2 : ℝ) • fourSpokeModelLeaf (k + 1))
      rw [hc.2]
      norm_num
  · exact ⟨(fourSpokeModelLeaf (k + 2), 1 / 2),
      mem_tubeCellSphere_iff.mpr (Or.inr ⟨fourSpokeModelLeaf_mem_spliceSquareBoundary _,
        by norm_num, by norm_num⟩), fun hp => notMem_tubeSector_of_add_two k _ hp.1⟩

theorem tubeSectorLower_union_tubeSectorUpper (k : Fin 4) :
    tubeSectorLower k ∪ tubeSectorUpper k = tubeSector k := by
  apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
  intro p hp
  rcases mem_tubeCellSphere_iff.mp hp.1 with ⟨hq, hz | hz⟩ | ⟨hq, h0, h1⟩
  · exact Or.inl ⟨hp, hq, hz⟩
  · exact Or.inr ⟨hp, Or.inr ⟨hq, hz⟩⟩
  · exact Or.inr ⟨hp, Or.inl ⟨hq, h0, h1⟩⟩

theorem tubeSectorLower_inter_tubeSectorUpper (k : Fin 4) :
    tubeSectorLower k ∩ tubeSectorUpper k = tubeEdge k 0 := by
  apply Subset.antisymm
  · rintro p ⟨⟨hp, -, hz⟩, -, hU⟩
    rcases hU with ⟨hq, -⟩ | ⟨-, hz'⟩
    · have hpe : p = (p.1, 0) := Prod.ext rfl hz
      rw [hpe]
      exact mem_tubeEdge_of_mem_spliceSquareBoundary 0 hq hp.2.1 hp.2.2
    · exfalso
      rw [mem_singleton_iff] at hz hz'
      rw [hz] at hz'
      exact zero_ne_one hz'
  · intro p hp
    have hS := tubeEdge_subset_tubeSector k (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1) hp
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_tubeEdge_iff.mp hp
    have hq := leaf_combination_mem_spliceSquareBoundary k ha hb hab
    exact ⟨⟨hS, hq.1, mem_singleton _⟩, hS, Or.inl ⟨hq, le_rfl, zero_le_one⟩⟩

theorem isPolyhedron_tubeSector (k : Fin 4) : IsPolyhedron (tubeSector k) := by
  obtain ⟨u, hu, -⟩ := exists_tubeSector_param k
  exact IsPLBall.isPolyhedron ⟨u, hu⟩

theorem isPolyhedron_tubeSectorLower (k : Fin 4) : IsPolyhedron (tubeSectorLower k) := by
  have hP := isPolyhedron_tubeSector k
  have hC : IsHPolytope (spliceSquare ×ˢ ({0} : Set ℝ)) := by
    rw [← Icc_self (0 : ℝ)]
    exact isHPolytope_spliceSquare.prod isHPolytope_Icc
  have hcomp : IsCompact (tubeSector k ∩ id ⁻¹' (spliceSquare ×ˢ ({0} : Set ℝ))) := by
    rw [preimage_id]
    exact hP.isCompact.inter_right hC.1.isClosed
  have h := isPolyhedron_inter_preimage_of_isCompact
    hP.isPLHomeomorphOn_id.isPiecewiseAffineOn hC hcomp
  rwa [preimage_id] at h

theorem isPolyhedron_tubeSectorUpper (k : Fin 4) : IsPolyhedron (tubeSectorUpper k) := by
  obtain ⟨u, hu, -⟩ := exists_tubeSectorUpper_param k
  exact IsPLBall.isPolyhedron ⟨u, hu⟩

theorem tubeEdge_one_subset_tubeSectorUpper (k : Fin 4) : tubeEdge k 1 ⊆ tubeSectorUpper k :=
  fun _ hp => ⟨tubeEdge_subset_tubeSector k (by norm_num) hp,
    tubeEdge_subset_tubeUpperPart k (by norm_num) hp⟩

theorem tubeEdge_one_inter_tubeSectorUpper_boundary (k : Fin 4) :
    tubeEdge k 1 ∩ (tubeUpperArc k ∪ (tubeEdge k 0 ∪ tubeUpperArc (k + 1))) =
      {(fourSpokeModelLeaf k, 1), (fourSpokeModelLeaf (k + 1), 1)} := by
  apply Subset.antisymm
  · rintro p ⟨hp, hJ⟩
    rw [← tubeEdge_inter_tubeCellArc k (Or.inr rfl)]
    refine ⟨hp, ?_⟩
    rcases hJ with hJ | hJ | hJ
    · exact Or.inl (tubeUpperArc_subset_tubeCellArc k hJ)
    · exfalso
      obtain ⟨a, b, -, -, -, rfl⟩ := mem_tubeEdge_iff.mp hJ
      obtain ⟨a', b', -, -, -, h⟩ := mem_tubeEdge_iff.mp hp
      exact zero_ne_one (congrArg Prod.snd h)
    · exact Or.inr (tubeUpperArc_subset_tubeCellArc (k + 1) hJ)
  · rintro p (rfl | rfl)
    · exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, tubeEdgeParam_zero k 1⟩,
        Or.inl ⟨3 / 4, ⟨by norm_num, by norm_num⟩, tubeMeridianParam_threeQuarter _⟩⟩
    · exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, tubeEdgeParam_one k 1⟩,
        Or.inr (Or.inr ⟨3 / 4, ⟨by norm_num, by norm_num⟩, tubeMeridianParam_threeQuarter _⟩)⟩

theorem subset_tubeSectorUpper_of_isPreconnected {k : Fin 4} {U : Set ((ℝ × ℝ) × ℝ)}
    (hU : U ⊆ tubeSector k \ tubeEdge k 0) (hconn : IsPreconnected U) {p : (ℝ × ℝ) × ℝ}
    (hpU : p ∈ U) (hp : 0 < p.2) : U ⊆ tubeSectorUpper k := by
  have c1 : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 := continuous_fst.comp continuous_fst
  have c2 : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 := continuous_snd.comp continuous_fst
  have hO₂ : IsOpen {q : (ℝ × ℝ) × ℝ |
      -1 < q.1.1 ∧ q.1.1 < 1 ∧ -1 < q.1.2 ∧ q.1.2 < 1 ∧ q.2 < 1 / 2} :=
    (isOpen_lt (continuous_const (y := (-1 : ℝ))) c1).inter
      ((isOpen_lt c1 (continuous_const (y := (1 : ℝ)))).inter
      ((isOpen_lt (continuous_const (y := (-1 : ℝ))) c2).inter
        ((isOpen_lt c2 (continuous_const (y := (1 : ℝ)))).inter
        (isOpen_lt continuous_snd (continuous_const (y := (1 / 2 : ℝ)))))))
  have hcover : U ⊆ {q : (ℝ × ℝ) × ℝ | 0 < q.2} ∪
      {q : (ℝ × ℝ) × ℝ | -1 < q.1.1 ∧ q.1.1 < 1 ∧ -1 < q.1.2 ∧ q.1.2 < 1 ∧ q.2 < 1 / 2} := by
    intro q hq
    obtain ⟨hqs, hqe⟩ := hU hq
    obtain ⟨hsq, hz0, -⟩ := mem_tubeCellSphere_bounds hqs.1
    rcases hz0.lt_or_eq with hz | hz
    · exact Or.inl hz
    · right
      have hnb : q.1 ∉ spliceSquareBoundary := fun hb => by
        have hqe' : q = (q.1, 0) := Prod.ext rfl hz.symm
        rw [hqe'] at hqe
        exact hqe (mem_tubeEdge_of_mem_spliceSquareBoundary 0 hb hqs.2.1 hqs.2.2)
      have hsq' := hsq
      rw [mem_spliceSquare] at hsq'
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsq'
      have e1 : q.1.1 ≠ -1 := fun h => hnb ⟨hsq, Or.inl h⟩
      have e2 : q.1.1 ≠ 1 := fun h => hnb ⟨hsq, Or.inr (Or.inl h)⟩
      have e3 : q.1.2 ≠ -1 := fun h => hnb ⟨hsq, Or.inr (Or.inr (Or.inl h))⟩
      have e4 : q.1.2 ≠ 1 := fun h => hnb ⟨hsq, Or.inr (Or.inr (Or.inr h))⟩
      exact ⟨lt_of_le_of_ne h1 e1.symm, lt_of_le_of_ne h2 e2, lt_of_le_of_ne h3 e3.symm,
        lt_of_le_of_ne h4 e4, by linarith⟩
  have hdisj : U ∩ ({q : (ℝ × ℝ) × ℝ | 0 < q.2} ∩
      {q : (ℝ × ℝ) × ℝ | -1 < q.1.1 ∧ q.1.1 < 1 ∧ -1 < q.1.2 ∧ q.1.2 < 1 ∧ q.2 < 1 / 2}) =
        ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun q ⟨hq, hz, h1, h2, h3, h4, h5⟩ => ?_
    change 0 < q.2 at hz
    rcases tubeCellSphere_snd_eq_of_lt (hU hq).1.1 h1 h2 h3 h4 with h | h <;> linarith
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn _ _
    (isOpen_lt continuous_const continuous_snd) hO₂ hcover hdisj with h | h
  · intro q hq
    exact ⟨(hU hq).1, mem_tubeUpperPart_of_pos (hU hq).1.1 (h hq)⟩
  · exfalso
    obtain ⟨h1, h2, h3, h4, h5⟩ := h hpU
    rcases tubeCellSphere_snd_eq_of_lt (hU hpU).1.1 h1 h2 h3 h4 with h | h <;> linarith

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeSectorDisks.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeCrosscuts.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem tubeLeafCoord_neg_of_pos_pos {j m : Fin 4} (hjm : j ≠ m) {q : ℝ × ℝ}
    (h1 : 0 < tubeLeafCoord j q) (h2 : 0 < tubeLeafCoord (j + 1) q) :
    tubeLeafCoord m q < 0 ∨ tubeLeafCoord (m + 1) q < 0 := by
  rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl <;>
    rcases fourSpokeIndexCases m with rfl | rfl | rfl | rfl <;>
    simp only [tubeLeafCoord_zero, tubeLeafCoord_one, tubeLeafCoord_two, tubeLeafCoord_three,
      tubeLeafCoord_zero_add_one, tubeLeafCoord_one_add_one, tubeLeafCoord_two_add_one,
      tubeLeafCoord_three_add_one] at h1 h2 ⊢ <;>
    first
    | exact absurd rfl hjm
    | (left; linarith)
    | (right; linarith)

theorem exists_subset_tubeSector_of_isPreconnected {U : Set ((ℝ × ℝ) × ℝ)}
    (hU : U ⊆ tubeCellSphere) (hUa : ∀ k, Disjoint U (tubeCellArc k))
    (hconn : IsPreconnected U) (hne : U.Nonempty) : ∃ m, U ⊆ tubeSector m := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨m, hm1, hm2⟩ := exists_tubeLeafCoord_pos_of_notMem (hU hp)
    (fun k hk => disjoint_left.mp (hUa k) hp hk)
  have hu : IsOpen {q : (ℝ × ℝ) × ℝ | 0 < tubeLeafCoord m q.1 ∧ 0 < tubeLeafCoord (m + 1) q.1} :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) ((continuous_tubeLeafCoord m).comp continuous_fst)).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ)))
        ((continuous_tubeLeafCoord (m + 1)).comp continuous_fst))
  have hv : IsOpen {q : (ℝ × ℝ) × ℝ | tubeLeafCoord m q.1 < 0 ∨ tubeLeafCoord (m + 1) q.1 < 0} :=
    (isOpen_lt ((continuous_tubeLeafCoord m).comp continuous_fst) continuous_const).union
      (isOpen_lt ((continuous_tubeLeafCoord (m + 1)).comp continuous_fst) continuous_const)
  have hdisj : Disjoint
      {q : (ℝ × ℝ) × ℝ | 0 < tubeLeafCoord m q.1 ∧ 0 < tubeLeafCoord (m + 1) q.1}
      {q : (ℝ × ℝ) × ℝ | tubeLeafCoord m q.1 < 0 ∨ tubeLeafCoord (m + 1) q.1 < 0} := by
    rw [disjoint_left]
    rintro q ⟨h1, h2⟩ (h | h) <;> linarith
  have hcover : U ⊆
      {q : (ℝ × ℝ) × ℝ | 0 < tubeLeafCoord m q.1 ∧ 0 < tubeLeafCoord (m + 1) q.1} ∪
        {q : (ℝ × ℝ) × ℝ | tubeLeafCoord m q.1 < 0 ∨ tubeLeafCoord (m + 1) q.1 < 0} := by
    intro q hq
    obtain ⟨j, hj1, hj2⟩ := exists_tubeLeafCoord_pos_of_notMem (hU hq)
      (fun k hk => disjoint_left.mp (hUa k) hq hk)
    by_cases hjm : j = m
    · rw [hjm] at hj1 hj2
      exact Or.inl ⟨hj1, hj2⟩
    · exact Or.inr (tubeLeafCoord_neg_of_pos_pos hjm hj1 hj2)
  have hsub := hconn.subset_left_of_subset_union hu hv hdisj hcover ⟨p, hp, hm1, hm2⟩
  exact ⟨m, fun q hq => ⟨hU hq, (hsub hq).1.le, (hsub hq).2.le⟩⟩

theorem exists_subset_tubeSector_of_arc {P : Set ((ℝ × ℝ) × ℝ)} {π : ℝ → (ℝ × ℝ) × ℝ}
    (hπ : IsPLHomeomorphOn π (Icc 0 1) P) (hPS : P ⊆ tubeCellSphere)
    (hPa : ∀ k, P ∩ tubeCellArc k ⊆ {π 0, π 1}) : ∃ m, P ⊆ tubeSector m := by
  have himg : π '' Icc 0 1 = P := hπ.image_eq
  have hsubP : π '' Ioo 0 1 ⊆ P := by
    rw [← himg]
    exact image_mono Ioo_subset_Icc_self
  have hdis : ∀ k, Disjoint (π '' Ioo 0 1) (tubeCellArc k) := by
    intro k
    rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hk
    rcases hPa k ⟨hsubP ⟨t, ht, rfl⟩, hk⟩ with h | h
    · have := hπ.bijOn.injOn (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ h
      linarith [ht.1]
    · have := hπ.bijOn.injOn (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ h
      linarith [ht.2]
  have hcont : ContinuousOn π (Icc 0 1) := hπ.isPiecewiseAffineOn.continuousOn
  obtain ⟨m, hm⟩ := exists_subset_tubeSector_of_isPreconnected (hsubP.trans hPS) hdis
    (isPreconnected_Ioo.image π (hcont.mono Ioo_subset_Icc_self))
    ⟨π (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨m, ?_⟩
  have hcl : π '' closure (Ioo 0 1) ⊆ closure (π '' Ioo 0 1) :=
    ContinuousOn.image_closure (by rwa [closure_Ioo zero_ne_one])
  rw [closure_Ioo zero_ne_one, himg] at hcl
  exact hcl.trans (closure_minimal hm (isClosed_tubeSector m))

theorem mem_tubeCellArc_of_inter_eq {C : Set ((ℝ × ℝ) × ℝ)} {c : ℝ} {k : Fin 4}
    (hCa : C ∩ tubeCellArc k = {(fourSpokeModelLeaf k, c)}) :
    (fourSpokeModelLeaf k, c) ∈ C ∧ (fourSpokeModelLeaf k, c) ∈ tubeCellArc k := by
  have h' : (fourSpokeModelLeaf k, c) ∈ C ∩ tubeCellArc k := by
    rw [hCa]
    exact mem_singleton _
  exact h'

theorem eq_of_mem_inter_eq {C : Set ((ℝ × ℝ) × ℝ)} {c : ℝ} {k : Fin 4}
    (hCa : C ∩ tubeCellArc k = {(fourSpokeModelLeaf k, c)}) {p : (ℝ × ℝ) × ℝ} (hp : p ∈ C)
    (hk : p ∈ tubeCellArc k) : p = (fourSpokeModelLeaf k, c) := by
  have h' : p ∈ C ∩ tubeCellArc k := ⟨hp, hk⟩
  rw [hCa] at h'
  exact h'

theorem tubeCrosscut_piece {C P : Set ((ℝ × ℝ) × ℝ)} {c : ℝ}
    (hCa : ∀ k, C ∩ tubeCellArc k = {(fourSpokeModelLeaf k, c)}) (hCS : C ⊆ tubeCellSphere)
    (hPC : P ⊆ C) {π : ℝ → (ℝ × ℝ) × ℝ} (hπ : IsPLHomeomorphOn π (Icc 0 1) P) {i : Fin 4}
    (h0 : π 0 = (fourSpokeModelLeaf i, c)) (h1 : π 1 = (fourSpokeModelLeaf (i + 1), c))
    (hno : ∀ j, (fourSpokeModelLeaf j, c) ∈ P → j = i ∨ j = i + 1) :
    P ⊆ tubeSector i ∧ P ∩ (tubeCellArc i ∪ tubeCellArc (i + 1)) = {π 0, π 1} := by
  have hmem0 : π 0 ∈ P := hπ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hmem1 : π 1 ∈ P := hπ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  obtain ⟨m, hm⟩ := exists_subset_tubeSector_of_arc hπ (hPC.trans hCS) (fun k p hp => by
    have hpk := eq_of_mem_inter_eq (hCa k) (hPC hp.1) hp.2
    have hwP : (fourSpokeModelLeaf k, c) ∈ P := hpk ▸ hp.1
    rcases hno k hwP with hk | hk
    · rw [hk] at hpk
      exact Or.inl (hpk.trans h0.symm)
    · rw [hk] at hpk
      exact Or.inr (hpk.trans h1.symm))
  have hmi : m = i := by
    have ha := eq_or_eq_add_one_of_mem_tubeSector (hm (h0 ▸ hmem0))
    have hb := eq_or_eq_add_one_of_mem_tubeSector (hm (h1 ▸ hmem1))
    have key : ∀ a b : Fin 4, (a = b ∨ a = b + 1) → (a + 1 = b ∨ a + 1 = b + 1) → b = a := by
      decide
    exact key i m ha hb
  rw [hmi] at hm
  refine ⟨hm, Subset.antisymm ?_ ?_⟩
  · rintro p ⟨hp, hk | hk⟩
    · exact Or.inl ((eq_of_mem_inter_eq (hCa i) (hPC hp) hk).trans h0.symm)
    · exact Or.inr ((eq_of_mem_inter_eq (hCa (i + 1)) (hPC hp) hk).trans h1.symm)
  · rintro p (rfl | rfl)
    · refine ⟨hmem0, Or.inl ?_⟩
      rw [h0]
      exact (mem_tubeCellArc_of_inter_eq (hCa i)).2
    · refine ⟨hmem1, Or.inr ?_⟩
      rw [h1]
      exact (mem_tubeCellArc_of_inter_eq (hCa (i + 1))).2

theorem false_of_tubeArc_zero_two {C P : Set ((ℝ × ℝ) × ℝ)} {c : ℝ}
    (hCa : ∀ k, C ∩ tubeCellArc k = {(fourSpokeModelLeaf k, c)}) (hCS : C ⊆ tubeCellSphere)
    (hPC : P ⊆ C) {π : ℝ → (ℝ × ℝ) × ℝ} (hπ : IsPLHomeomorphOn π (Icc 0 1) P)
    (h0 : π 0 = (fourSpokeModelLeaf 0, c)) (h1 : π 1 = (fourSpokeModelLeaf 2, c))
    (hn1 : (fourSpokeModelLeaf 1, c) ∉ P) (hn3 : (fourSpokeModelLeaf 3, c) ∉ P) : False := by
  have hmem0 : π 0 ∈ P := hπ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hmem1 : π 1 ∈ P := hπ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  obtain ⟨m, hm⟩ := exists_subset_tubeSector_of_arc hπ (hPC.trans hCS) (fun k p hp => by
    have hpk := eq_of_mem_inter_eq (hCa k) (hPC hp.1) hp.2
    have hwP : (fourSpokeModelLeaf k, c) ∈ P := hpk ▸ hp.1
    rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
    · exact Or.inl (hpk.trans h0.symm)
    · exact absurd hwP hn1
    · exact Or.inr (hpk.trans h1.symm)
    · exact absurd hwP hn3)
  have ha := eq_or_eq_add_one_of_mem_tubeSector (hm (h0 ▸ hmem0))
  have hb := eq_or_eq_add_one_of_mem_tubeSector (hm (h1 ▸ hmem1))
  have key : ∀ b : Fin 4, ((0 : Fin 4) = b ∨ (0 : Fin 4) = b + 1) →
      ((2 : Fin 4) = b ∨ (2 : Fin 4) = b + 1) → False := by
    decide
  exact key m ha hb

theorem exists_tubeCrosscuts_of_split {C A B' : Set ((ℝ × ℝ) × ℝ)} {c : ℝ}
    (hCa : ∀ k, C ∩ tubeCellArc k = {(fourSpokeModelLeaf k, c)}) (hCS : C ⊆ tubeCellSphere)
    {α β' : ℝ → (ℝ × ℝ) × ℝ} (hα : IsPLHomeomorphOn α (Icc 0 1) A)
    (hβ' : IsPLHomeomorphOn β' (Icc 0 1) B') (hα0 : α 0 = (fourSpokeModelLeaf 0, c))
    (hα1 : α 1 = (fourSpokeModelLeaf 2, c)) (hβ'0 : β' 0 = (fourSpokeModelLeaf 0, c))
    (hβ'1 : β' 1 = (fourSpokeModelLeaf 2, c)) (hU : A ∪ B' = C)
    (hI : A ∩ B' = {(fourSpokeModelLeaf 0, c), (fourSpokeModelLeaf 2, c)}) {s r : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (hαs : α s = (fourSpokeModelLeaf 1, c))
    (hβr : β' r = (fourSpokeModelLeaf 3, c)) :
    ∃ (B : Fin 4 → Set ((ℝ × ℝ) × ℝ)) (β : Fin 4 → ℝ → (ℝ × ℝ) × ℝ),
      (∀ k, IsPLHomeomorphOn (β k) (Icc 0 1) (B k)) ∧
        (∀ k, β k 0 = (fourSpokeModelLeaf k, c)) ∧
          (∀ k, β k 1 = (fourSpokeModelLeaf (k + 1), c)) ∧ (∀ k, B k ⊆ tubeSector k) ∧
            (∀ k, B k ∩ (tubeCellArc k ∪ tubeCellArc (k + 1)) = {β k 0, β k 1}) ∧
              (∀ k, B k ⊆ C) ∧ C ⊆ ⋃ k, B k := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hr0, hr1⟩ := hr
  have hwinj : ∀ i j : Fin 4, ((fourSpokeModelLeaf i, c) : (ℝ × ℝ) × ℝ) =
      (fourSpokeModelLeaf j, c) → i = j :=
    fun i j h => fourSpokeModelLeaf_injective (congrArg Prod.fst h)
  have hAC : A ⊆ C := hU ▸ subset_union_left
  have hBC : B' ⊆ C := hU ▸ subset_union_right
  have hmemA : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ A := fun t ht => hα.bijOn.mapsTo ht
  have hmemB : ∀ t ∈ Icc (0 : ℝ) 1, β' t ∈ B' := fun t ht => hβ'.bijOn.mapsTo ht
  have hw3A : (fourSpokeModelLeaf 3, c) ∉ A := fun h => by
    have hmem : (fourSpokeModelLeaf 3, c) ∈ A ∩ B' :=
      ⟨h, hβr ▸ hmemB r ⟨hr0.le, hr1.le⟩⟩
    rw [hI] at hmem
    rcases hmem with h' | h'
    · exact absurd (hwinj 3 0 h') (by decide)
    · exact absurd (hwinj 3 2 h') (by decide)
  have hw1B : (fourSpokeModelLeaf 1, c) ∉ B' := fun h => by
    have hmem : (fourSpokeModelLeaf 1, c) ∈ A ∩ B' :=
      ⟨hαs ▸ hmemA s ⟨hs0.le, hs1.le⟩, h⟩
    rw [hI] at hmem
    rcases hmem with h' | h'
    · exact absurd (hwinj 1 0 h') (by decide)
    · exact absurd (hwinj 1 2 h') (by decide)
  have notMem_image {γ : ℝ → (ℝ × ℝ) × ℝ} {X : Set ((ℝ × ℝ) × ℝ)}
      (hγ : IsPLHomeomorphOn γ (Icc 0 1) X) {a b t : ℝ} (hab : Icc a b ⊆ Icc 0 1)
      (ht : t ∈ Icc (0 : ℝ) 1) (hnt : t ∉ Icc a b) : γ t ∉ γ '' Icc a b := by
    rintro ⟨x, hx, hxt⟩
    exact hnt (hγ.bijOn.injOn (hab hx) ht hxt ▸ hx)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp0 := isPLHomeomorphOn_comp_mul_add_Icc hα le_rfl hs0 hs1.le
  have hp1 := isPLHomeomorphOn_comp_mul_add_Icc hα hs0.le hs1 le_rfl
  have hp2 := isPLHomeomorphOn_comp_one_sub
    (isPLHomeomorphOn_comp_mul_add_Icc hβ' hr0.le hr1 le_rfl)
  have hp3 := isPLHomeomorphOn_comp_one_sub
    (isPLHomeomorphOn_comp_mul_add_Icc hβ' le_rfl hr0 hr1.le)
  have hsub0 : α '' Icc 0 s ⊆ A := fun _ ⟨t, ht, hte⟩ => hte ▸ hmemA t ⟨ht.1, ht.2.trans hs1.le⟩
  have hsub1 : α '' Icc s 1 ⊆ A := fun _ ⟨t, ht, hte⟩ => hte ▸ hmemA t ⟨hs0.le.trans ht.1, ht.2⟩
  have hsub2 : β' '' Icc r 1 ⊆ B' :=
    fun _ ⟨t, ht, hte⟩ => hte ▸ hmemB t ⟨hr0.le.trans ht.1, ht.2⟩
  have hsub3 : β' '' Icc 0 r ⊆ B' := fun _ ⟨t, ht, hte⟩ => hte ▸ hmemB t ⟨ht.1, ht.2.trans hr1.le⟩
  have hn2in0 : (fourSpokeModelLeaf 2, c) ∉ α '' Icc 0 s := by
    rw [← hα1]
    exact notMem_image hα (Icc_subset_Icc le_rfl hs1.le) h1I (fun h => by linarith [h.2])
  have hn0in1 : (fourSpokeModelLeaf 0, c) ∉ α '' Icc s 1 := by
    rw [← hα0]
    exact notMem_image hα (Icc_subset_Icc hs0.le le_rfl) h0I (fun h => by linarith [h.1])
  have hn0in2 : (fourSpokeModelLeaf 0, c) ∉ β' '' Icc r 1 := by
    rw [← hβ'0]
    exact notMem_image hβ' (Icc_subset_Icc hr0.le le_rfl) h0I (fun h => by linarith [h.1])
  have hn2in3 : (fourSpokeModelLeaf 2, c) ∉ β' '' Icc 0 r := by
    rw [← hβ'1]
    exact notMem_image hβ' (Icc_subset_Icc le_rfl hr1.le) h1I (fun h => by linarith [h.2])
  obtain ⟨hS0, hI0⟩ := tubeCrosscut_piece hCa hCS (hsub0.trans hAC) hp0 (i := 0)
    (by simp only [sub_zero, mul_zero, add_zero]; exact hα0)
    (by simp only [sub_zero, mul_one, add_zero]; exact hαs)
    (fun j hj => by
      rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hj hn2in0
      · exact absurd (hsub0 hj) hw3A)
  obtain ⟨hS1, hI1⟩ := tubeCrosscut_piece hCa hCS (hsub1.trans hAC) hp1 (i := 1)
    (by simp only [mul_zero, zero_add]; exact hαs)
    (by simp only [mul_one, sub_add_cancel]; exact hα1)
    (fun j hj => by
      rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl
      · exact absurd hj hn0in1
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (hsub1 hj) hw3A)
  obtain ⟨hS2, hI2⟩ := tubeCrosscut_piece hCa hCS (hsub2.trans hBC) hp2 (i := 2)
    (by simp only [sub_zero, mul_one, sub_add_cancel]; exact hβ'1)
    (by simp only [sub_self, mul_zero, zero_add]; exact hβr)
    (fun j hj => by
      rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl
      · exact absurd hj hn0in2
      · exact absurd (hsub2 hj) hw1B
      · exact Or.inl rfl
      · exact Or.inr rfl)
  obtain ⟨hS3, hI3⟩ := tubeCrosscut_piece hCa hCS (hsub3.trans hBC) hp3 (i := 3)
    (by simp only [sub_zero, mul_one, add_zero]; exact hβr)
    (by simp only [sub_zero, sub_self, mul_zero, add_zero]; exact hβ'0)
    (fun j hj => by
      rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd (hsub3 hj) hw1B
      · exact absurd hj hn2in3
      · exact Or.inl rfl)
  refine ⟨![α '' Icc 0 s, α '' Icc s 1, β' '' Icc r 1, β' '' Icc 0 r],
    ![fun x => α ((s - 0) * x + 0), fun x => α ((1 - s) * x + s),
      fun x => β' ((1 - r) * (1 - x) + r), fun x => β' ((r - 0) * (1 - x) + 0)],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
  · intro k
    rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
    · change α ((s - 0) * 0 + 0) = _
      simp only [sub_zero, mul_zero, add_zero]
      exact hα0
    · change α ((1 - s) * 0 + s) = _
      simp only [mul_zero, zero_add]
      exact hαs
    · change β' ((1 - r) * (1 - 0) + r) = _
      simp only [sub_zero, mul_one, sub_add_cancel]
      exact hβ'1
    · change β' ((r - 0) * (1 - 0) + 0) = _
      simp only [sub_zero, mul_one, add_zero]
      exact hβr
  · intro k
    rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
    · change α ((s - 0) * 1 + 0) = _
      simp only [sub_zero, mul_one, add_zero]
      exact hαs
    · change α ((1 - s) * 1 + s) = _
      simp only [mul_one, sub_add_cancel]
      exact hα1
    · change β' ((1 - r) * (1 - 1) + r) = _
      simp only [sub_self, mul_zero, zero_add]
      exact hβr
    · change β' ((r - 0) * (1 - 1) + 0) = _
      simp only [sub_zero, sub_self, mul_zero, add_zero]
      exact hβ'0
  · intro k
    rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
    · exact hS0
    · exact hS1
    · exact hS2
    · exact hS3
  · intro k
    rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
    · exact hI0
    · exact hI1
    · exact hI2
    · exact hI3
  · intro k
    rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
    · exact hsub0.trans hAC
    · exact hsub1.trans hAC
    · exact hsub2.trans hBC
    · exact hsub3.trans hBC
  · have hA' : A = α '' Icc 0 s ∪ α '' Icc s 1 := by
      rw [← image_union, Icc_union_Icc_eq_Icc hs0.le hs1.le, hα.image_eq]
    have hB' : B' = β' '' Icc 0 r ∪ β' '' Icc r 1 := by
      rw [← image_union, Icc_union_Icc_eq_Icc hr0.le hr1.le, hβ'.image_eq]
    rw [← hU, hA', hB']
    rintro p ((hp | hp) | (hp | hp))
    · exact mem_iUnion.mpr ⟨0, hp⟩
    · exact mem_iUnion.mpr ⟨1, hp⟩
    · exact mem_iUnion.mpr ⟨3, hp⟩
    · exact mem_iUnion.mpr ⟨2, hp⟩

theorem exists_tubeCrosscuts {C : Set ((ℝ × ℝ) × ℝ)} (hC : IsPLSphere 1 C)
    (hCS : C ⊆ tubeCellSphere) {c : ℝ}
    (hCa : ∀ k, C ∩ tubeCellArc k = {(fourSpokeModelLeaf k, c)}) :
    ∃ (B : Fin 4 → Set ((ℝ × ℝ) × ℝ)) (β : Fin 4 → ℝ → (ℝ × ℝ) × ℝ),
      (∀ k, IsPLHomeomorphOn (β k) (Icc 0 1) (B k)) ∧
        (∀ k, β k 0 = (fourSpokeModelLeaf k, c)) ∧
          (∀ k, β k 1 = (fourSpokeModelLeaf (k + 1), c)) ∧ (∀ k, B k ⊆ tubeSector k) ∧
            (∀ k, B k ∩ (tubeCellArc k ∪ tubeCellArc (k + 1)) = {β k 0, β k 1}) ∧
              (∀ k, B k ⊆ C) ∧ C ⊆ ⋃ k, B k := by
  have hwC : ∀ k, (fourSpokeModelLeaf k, c) ∈ C := fun k => (mem_tubeCellArc_of_inter_eq (hCa k)).1
  have hwinj : ∀ i j : Fin 4, ((fourSpokeModelLeaf i, c) : (ℝ × ℝ) × ℝ) =
      (fourSpokeModelLeaf j, c) → i = j :=
    fun i j h => fourSpokeModelLeaf_injective (congrArg Prod.fst h)
  obtain ⟨A, B', α, β', hα, hβ', hα0, hα1, hβ'0, hβ'1, hU, hI⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hC (hwC 0) (hwC 2)
      (fun h => absurd (hwinj 0 2 h) (by decide))
  have hAC : A ⊆ C := hU ▸ subset_union_left
  have hBC : B' ⊆ C := hU ▸ subset_union_right
  have hmid : ∀ {X : Set ((ℝ × ℝ) × ℝ)} {γ : ℝ → (ℝ × ℝ) × ℝ},
      IsPLHomeomorphOn γ (Icc 0 1) X → γ 0 = (fourSpokeModelLeaf 0, c) →
        γ 1 = (fourSpokeModelLeaf 2, c) → ∀ j : Fin 4, j ≠ 0 → j ≠ 2 →
          (fourSpokeModelLeaf j, c) ∈ X → ∃ t ∈ Ioo (0 : ℝ) 1, γ t = (fourSpokeModelLeaf j, c) := by
    intro X γ hγ hγ0 hγ1 j hj0 hj2 hjX
    rw [← hγ.image_eq] at hjX
    obtain ⟨t, ht, hte⟩ := hjX
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩, hte⟩
    · rw [← h, hγ0] at hte
      exact hj0 (hwinj _ _ hte.symm)
    · rw [h, hγ1] at hte
      exact hj2 (hwinj _ _ hte.symm)
  have hnotboth : ∀ j : Fin 4, j ≠ 0 → j ≠ 2 → (fourSpokeModelLeaf j, c) ∈ A →
      (fourSpokeModelLeaf j, c) ∉ B' := fun j hj0 hj2 hA hB => by
    have hmem : (fourSpokeModelLeaf j, c) ∈ A ∩ B' := ⟨hA, hB⟩
    rw [hI] at hmem
    rcases hmem with h | h
    · exact hj0 (hwinj _ _ h)
    · exact hj2 (hwinj _ _ h)
  have h1 : (fourSpokeModelLeaf 1, c) ∈ A ∪ B' := hU.symm ▸ hwC 1
  have h3 : (fourSpokeModelLeaf 3, c) ∈ A ∪ B' := hU.symm ▸ hwC 3
  rcases h1 with h1A | h1B <;> rcases h3 with h3A | h3B
  · exact (false_of_tubeArc_zero_two hCa hCS hBC hβ' hβ'0 hβ'1
      (hnotboth 1 (by decide) (by decide) h1A) (hnotboth 3 (by decide) (by decide) h3A)).elim
  · obtain ⟨s, hs, hαs⟩ := hmid hα hα0 hα1 1 (by decide) (by decide) h1A
    obtain ⟨r, hr, hβr⟩ := hmid hβ' hβ'0 hβ'1 3 (by decide) (by decide) h3B
    exact exists_tubeCrosscuts_of_split hCa hCS hα hβ' hα0 hα1 hβ'0 hβ'1 hU hI hs hr hαs hβr
  · obtain ⟨s, hs, hβs⟩ := hmid hβ' hβ'0 hβ'1 1 (by decide) (by decide) h1B
    obtain ⟨r, hr, hαr⟩ := hmid hα hα0 hα1 3 (by decide) (by decide) h3A
    exact exists_tubeCrosscuts_of_split hCa hCS hβ' hα hβ'0 hβ'1 hα0 hα1
      ((union_comm B' A).trans hU) ((inter_comm B' A).trans hI) hs hr hβs hαr
  · have hn1 : (fourSpokeModelLeaf 1, c) ∉ A := fun h =>
      hnotboth 1 (by decide) (by decide) h h1B
    have hn3 : (fourSpokeModelLeaf 3, c) ∉ A := fun h =>
      hnotboth 3 (by decide) (by decide) h h3B
    exact (false_of_tubeArc_zero_two hCa hCS hAC hα hα0 hα1 hn1 hn3).elim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeCrosscuts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeCapFix.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_union_of_eqOn_id {P Q X : Set E} (hP : IsPolyhedron P)
    (hQ : IsPolyhedron Q) {f g : E → E} (hf : IsPLHomeomorphOn f P P)
    (hg : IsPLHomeomorphOn g Q Q) (hPQ : P ∩ Q ⊆ X) (hfX : EqOn f id (P ∩ X))
    (hgX : EqOn g id (Q ∩ X)) :
    ∃ h : E → E, IsPLHomeomorphOn h (P ∪ Q) (P ∪ Q) ∧ EqOn h f P ∧ EqOn h g Q ∧
      EqOn h id ((P ∪ Q) ∩ X) := by
  obtain ⟨h, hh, hhf, hhg⟩ := exists_isPLHomeomorphOn_union hP hQ hf hg
    (fun p hp => (hfX ⟨hp.1, hPQ hp⟩).trans (hgX ⟨hp.2, hPQ hp⟩).symm)
    (fun p hp => ⟨p, hp, hfX ⟨hp.1, hPQ hp⟩⟩)
  refine ⟨h, hh, hhf, hhg, ?_⟩
  rintro p ⟨hp | hp, hpX⟩
  · exact (hhf hp).trans (hfX ⟨hp, hpX⟩)
  · exact (hhg hp).trans (hgX ⟨hp, hpX⟩)

theorem eq_of_isPLHomeomorphOn_of_separated {S X F J U₁ U₂ : Set E} (hS : IsPLSphere 2 S)
    {q : (Fin 3 → ℝ) → E} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) X) (hXS : X ⊆ S)
    (hqJ : q '' stdSimplexBoundary 2 = J) (hJF : J ⊆ F) (hFS : F ⊆ S) (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (hcover : S \ J ⊆ U₁ ∪ U₂) (hdisj : S ∩ (U₁ ∩ U₂) = ∅)
    (hF₁ : F \ J ⊆ U₁) (hF₂ : S \ F ⊆ U₂) {a b : E} (ha : a ∈ X \ J) (haU : a ∈ U₁)
    (hb : b ∈ S \ X) (hbU : b ∈ U₂) : X = F := by
  have hJX : J ⊆ X := by
    rw [← hqJ, ← hq.image_eq]
    exact image_mono fun x hx => hx.1
  have hnot : ∀ x ∈ S, x ∈ U₁ → x ∈ U₂ → False := fun x hx h1 h2 => by
    have hmem : x ∈ S ∩ (U₁ ∩ U₂) := ⟨hx, h1, h2⟩
    rw [hdisj] at hmem
    exact hmem
  have hconnX : IsPreconnected (X \ J) := by
    have h := hq.isConnected_sdiff_image_stdSimplexBoundary
    rw [hqJ] at h
    exact h.isPreconnected
  have hXJ : X \ J ⊆ U₁ := by
    have hsub : X \ J ⊆ U₁ ∪ U₂ := fun x hx => hcover ⟨hXS hx.1, hx.2⟩
    have hd : (X \ J) ∩ (U₁ ∩ U₂) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => hnot x (hXS hx.1.1) hx.2.1 hx.2.2
    rcases isPreconnected_iff_subset_of_disjoint.mp hconnX U₁ U₂ hU₁ hU₂ hsub hd with h | h
    · exact h
    · exact (hnot a (hXS ha.1) haU (h ha)).elim
  have hconnC : IsPreconnected (S \ X) :=
    (hS.isConnected_sdiff_of_isPLBall_two ⟨q, hq⟩ hXS).isPreconnected
  have hCX : S \ X ⊆ U₂ := by
    have hsub : S \ X ⊆ U₁ ∪ U₂ := fun x hx => hcover ⟨hx.1, fun h => hx.2 (hJX h)⟩
    have hd : (S \ X) ∩ (U₁ ∩ U₂) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => hnot x hx.1.1 hx.2.1 hx.2.2
    rcases isPreconnected_iff_subset_of_disjoint.mp hconnC U₁ U₂ hU₁ hU₂ hsub hd with h | h
    · exact (hnot b hb.1 (h hb) hbU).elim
    · exact h
  apply Subset.antisymm
  · intro x hx
    by_cases hxJ : x ∈ J
    · exact hJF hxJ
    · by_contra hxF
      exact hnot x (hXS hx) (hXJ ⟨hx, hxJ⟩) (hF₂ ⟨hXS hx, hxF⟩)
  · intro x hx
    by_contra hxX
    exact hnot x (hFS hx) (hF₁ ⟨hx, fun h => hxX (hJX h)⟩) (hCX ⟨hFS hx, hxX⟩)

end Generic

theorem lt_of_mem_spliceSquare_of_notMem {q : ℝ × ℝ} (hq : q ∈ spliceSquare)
    (hb : q ∉ spliceSquareBoundary) : -1 < q.1 ∧ q.1 < 1 ∧ -1 < q.2 ∧ q.2 < 1 := by
  have hq' := hq
  rw [mem_spliceSquare] at hq'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq'
  exact ⟨lt_of_le_of_ne h1 fun h => hb ⟨hq, Or.inl h.symm⟩,
    lt_of_le_of_ne h2 fun h => hb ⟨hq, Or.inr (Or.inl h)⟩,
    lt_of_le_of_ne h3 fun h => hb ⟨hq, Or.inr (Or.inr (Or.inl h.symm))⟩,
    lt_of_le_of_ne h4 fun h => hb ⟨hq, Or.inr (Or.inr (Or.inr h))⟩⟩

theorem zero_notMem_spliceSquareBoundary : (0 : ℝ × ℝ) ∉ spliceSquareBoundary := fun h => by
  rcases h.2 with h | h | h | h <;> norm_num at h

theorem zero_mem_spliceSquare : (0 : ℝ × ℝ) ∈ spliceSquare := by
  rw [mem_spliceSquare]
  norm_num

theorem tubeCellPole_mem_tubeCellSphere {z : ℝ} (hz : z = 0 ∨ z = 1) :
    ((0 : ℝ × ℝ), z) ∈ tubeCellSphere :=
  mem_tubeCellSphere_iff.mpr (Or.inl ⟨zero_mem_spliceSquare, hz⟩)

theorem tubeCellPole_zero_mem_tubeCellArc (k : Fin 4) :
    ((0 : ℝ × ℝ), (0 : ℝ)) ∈ tubeCellArc k :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, tubeMeridianParam_zero _⟩

theorem tubeCellPole_one_mem_tubeCellArc (k : Fin 4) :
    ((0 : ℝ × ℝ), (1 : ℝ)) ∈ tubeCellArc k :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, tubeMeridianParam_one _⟩

theorem isOpen_tubeCellOpenSquare (P : ℝ → Prop) (hP : IsOpen {z : ℝ | P z}) :
    IsOpen {q : (ℝ × ℝ) × ℝ | -1 < q.1.1 ∧ q.1.1 < 1 ∧ -1 < q.1.2 ∧ q.1.2 < 1 ∧ P q.2} := by
  have c1 : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 := continuous_fst.comp continuous_fst
  have c2 : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 := continuous_snd.comp continuous_fst
  exact (isOpen_lt (continuous_const (y := (-1 : ℝ))) c1).inter
    ((isOpen_lt c1 (continuous_const (y := (1 : ℝ)))).inter
    ((isOpen_lt (continuous_const (y := (-1 : ℝ))) c2).inter
      ((isOpen_lt c2 (continuous_const (y := (1 : ℝ)))).inter
      (hP.preimage continuous_snd))))

theorem eq_bottom_face_of_isPLHomeomorphOn {X : Set ((ℝ × ℝ) × ℝ)}
    {q : (Fin 3 → ℝ) → (ℝ × ℝ) × ℝ} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) X)
    (hXS : X ⊆ tubeCellSphere)
    (hqJ : q '' stdSimplexBoundary 2 = spliceSquareBoundary ×ˢ ({0} : Set ℝ))
    (h0 : ((0 : ℝ × ℝ), (0 : ℝ)) ∈ X) (h1 : ((0 : ℝ × ℝ), (1 : ℝ)) ∉ X) :
    X = spliceSquare ×ˢ ({0} : Set ℝ) := by
  refine eq_of_isPLHomeomorphOn_of_separated (a := ((0 : ℝ × ℝ), (0 : ℝ)))
    (b := ((0 : ℝ × ℝ), (1 : ℝ))) isPLSphere_tubeCellSphere hq hXS hqJ
    (prod_mono (fun x hx => hx.1) subset_rfl)
    (fun p hp => mem_tubeCellSphere_iff.mpr (Or.inl ⟨hp.1, Or.inl hp.2⟩))
    (isOpen_tubeCellOpenSquare (fun z => z < 1 / 2) (isOpen_lt continuous_id continuous_const))
    (U₂ := {q : (ℝ × ℝ) × ℝ | 0 < q.2}) (isOpen_lt continuous_const continuous_snd) ?_ ?_ ?_ ?_
    ⟨h0, fun h => zero_notMem_spliceSquareBoundary h.1⟩ (by norm_num)
    ⟨tubeCellPole_mem_tubeCellSphere (Or.inr rfl), h1⟩ (by norm_num)
  · rintro p ⟨hpS, hpJ⟩
    obtain ⟨hsq, hz0, -⟩ := mem_tubeCellSphere_bounds hpS
    rcases hz0.lt_or_eq with hz | hz
    · exact Or.inr hz
    · have hnb : p.1 ∉ spliceSquareBoundary := fun hb => hpJ ⟨hb, hz.symm⟩
      obtain ⟨a1, a2, a3, a4⟩ := lt_of_mem_spliceSquare_of_notMem hsq hnb
      exact Or.inl ⟨a1, a2, a3, a4, by linarith⟩
  · refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hpS, ⟨a1, a2, a3, a4, a5⟩, hz⟩ := hp
    change 0 < p.2 at hz
    rcases tubeCellSphere_snd_eq_of_lt hpS a1 a2 a3 a4 with h | h <;> linarith
  · rintro p ⟨⟨hsq, hz⟩, hpJ⟩
    have hnb : p.1 ∉ spliceSquareBoundary := fun hb => hpJ ⟨hb, hz⟩
    obtain ⟨a1, a2, a3, a4⟩ := lt_of_mem_spliceSquare_of_notMem hsq hnb
    have hz' : p.2 = 0 := hz
    exact ⟨a1, a2, a3, a4, by linarith⟩
  · rintro p ⟨hpS, hpF⟩
    obtain ⟨hsq, hz0, -⟩ := mem_tubeCellSphere_bounds hpS
    rcases hz0.lt_or_eq with hz | hz
    · exact hz
    · exact absurd ⟨hsq, hz.symm⟩ hpF

theorem eq_top_face_of_isPLHomeomorphOn {X : Set ((ℝ × ℝ) × ℝ)}
    {q : (Fin 3 → ℝ) → (ℝ × ℝ) × ℝ} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) X)
    (hXS : X ⊆ tubeCellSphere)
    (hqJ : q '' stdSimplexBoundary 2 = spliceSquareBoundary ×ˢ ({1} : Set ℝ))
    (h1 : ((0 : ℝ × ℝ), (1 : ℝ)) ∈ X) (h0 : ((0 : ℝ × ℝ), (0 : ℝ)) ∉ X) :
    X = spliceSquare ×ˢ ({1} : Set ℝ) := by
  refine eq_of_isPLHomeomorphOn_of_separated (a := ((0 : ℝ × ℝ), (1 : ℝ)))
    (b := ((0 : ℝ × ℝ), (0 : ℝ))) isPLSphere_tubeCellSphere hq hXS hqJ
    (prod_mono (fun x hx => hx.1) subset_rfl)
    (fun p hp => mem_tubeCellSphere_iff.mpr (Or.inl ⟨hp.1, Or.inr hp.2⟩))
    (isOpen_tubeCellOpenSquare (fun z => 1 / 2 < z) (isOpen_lt continuous_const continuous_id))
    (U₂ := {q : (ℝ × ℝ) × ℝ | q.2 < 1}) (isOpen_lt continuous_snd continuous_const) ?_ ?_ ?_ ?_
    ⟨h1, fun h => zero_notMem_spliceSquareBoundary h.1⟩ (by norm_num)
    ⟨tubeCellPole_mem_tubeCellSphere (Or.inl rfl), h0⟩ (by norm_num)
  · rintro p ⟨hpS, hpJ⟩
    obtain ⟨hsq, -, hz1⟩ := mem_tubeCellSphere_bounds hpS
    rcases hz1.lt_or_eq with hz | hz
    · exact Or.inr hz
    · have hnb : p.1 ∉ spliceSquareBoundary := fun hb => hpJ ⟨hb, hz⟩
      obtain ⟨a1, a2, a3, a4⟩ := lt_of_mem_spliceSquare_of_notMem hsq hnb
      exact Or.inl ⟨a1, a2, a3, a4, by linarith⟩
  · refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hpS, ⟨a1, a2, a3, a4, a5⟩, hz⟩ := hp
    change p.2 < 1 at hz
    change 1 / 2 < p.2 at a5
    rcases tubeCellSphere_snd_eq_of_lt hpS a1 a2 a3 a4 with h | h <;> linarith
  · rintro p ⟨⟨hsq, hz⟩, hpJ⟩
    have hnb : p.1 ∉ spliceSquareBoundary := fun hb => hpJ ⟨hb, hz⟩
    obtain ⟨a1, a2, a3, a4⟩ := lt_of_mem_spliceSquare_of_notMem hsq hnb
    have hz' : p.2 = 1 := hz
    exact ⟨a1, a2, a3, a4, by linarith⟩
  · rintro p ⟨hpS, hpF⟩
    obtain ⟨hsq, -, hz1⟩ := mem_tubeCellSphere_bounds hpS
    rcases hz1.lt_or_eq with hz | hz
    · exact hz
    · exact absurd ⟨hsq, hz⟩ hpF

theorem exists_tubeSector_double_move {k : Fin 4} {B₀ B₁ : Set ((ℝ × ℝ) × ℝ)}
    {γ₀ γ₁ : ℝ → (ℝ × ℝ) × ℝ} (hγ₀ : IsPLHomeomorphOn γ₀ (Icc 0 1) B₀)
    (hγ₁ : IsPLHomeomorphOn γ₁ (Icc 0 1) B₁)
    (h00 : γ₀ 0 = (fourSpokeModelLeaf k, 0)) (h01 : γ₀ 1 = (fourSpokeModelLeaf (k + 1), 0))
    (h10 : γ₁ 0 = (fourSpokeModelLeaf k, 1)) (h11 : γ₁ 1 = (fourSpokeModelLeaf (k + 1), 1))
    (hB₀ : B₀ ⊆ tubeSector k) (hB₁ : B₁ ⊆ tubeSector k)
    (hB₀J : B₀ ∩ (tubeCellArc k ∪ tubeCellArc (k + 1)) = {γ₀ 0, γ₀ 1})
    (hB₁J : B₁ ∩ (tubeCellArc k ∪ tubeCellArc (k + 1)) = {γ₁ 0, γ₁ 1})
    (hdis : Disjoint B₀ B₁) :
    ∃ M : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ, IsPLHomeomorphOn M (tubeSector k) (tubeSector k) ∧
      EqOn M id (tubeCellArc k ∪ tubeCellArc (k + 1)) ∧ M '' B₀ = tubeEdge k 0 ∧
        M '' B₁ = tubeEdge k 1 := by
  obtain ⟨u, hu, huJ⟩ := exists_tubeSector_param k
  obtain ⟨H₁, hH₁, hH₁J, hH₁B⟩ := exists_isPLHomeomorphOn_crosscut_move hu huJ hγ₀
    (isPLHomeomorphOn_tubeEdgeParam k 0) hB₀ (tubeEdge_subset_tubeSector k (by norm_num)) hB₀J
    (by rw [h00, h01]; exact tubeEdge_inter_tubeCellArc k (Or.inl rfl))
    (by rw [h00, tubeEdgeParam_zero]) (by rw [h01, tubeEdgeParam_one])
  have hB₁poly : IsPolyhedron B₁ :=
    ((isPLBall_Icc (zero_lt_one' ℝ)).of_isPLHomeomorphOn hγ₁).isPolyhedron
  have hγ₁' : IsPLHomeomorphOn (H₁ ∘ γ₁) (Icc 0 1) (H₁ '' B₁) :=
    hγ₁.trans (hH₁.restrict hB₁poly hB₁)
  have hends : γ₁ 0 ∈ B₁ ∩ (tubeCellArc k ∪ tubeCellArc (k + 1)) ∧
      γ₁ 1 ∈ B₁ ∩ (tubeCellArc k ∪ tubeCellArc (k + 1)) := by
    rw [hB₁J]
    exact ⟨Or.inl rfl, Or.inr rfl⟩
  have hH₁γ₁0 : H₁ (γ₁ 0) = γ₁ 0 := hH₁J hends.1.2
  have hH₁γ₁1 : H₁ (γ₁ 1) = γ₁ 1 := hH₁J hends.2.2
  have hB₁'S : H₁ '' B₁ ⊆ tubeSector k := (image_mono hB₁).trans hH₁.image_eq.subset
  have hB₁'e : Disjoint (H₁ '' B₁) (tubeEdge k 0) := by
    rw [← hH₁B, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy := hH₁.bijOn.injOn (hB₀ hy) (hB₁ hx) hyx
    exact disjoint_left.mp hdis (hxy ▸ hy) hx
  have hB₁'U : H₁ '' B₁ ⊆ tubeSectorUpper k :=
    subset_tubeSectorUpper_of_isPreconnected
      (fun p hp => ⟨hB₁'S hp, disjoint_left.mp hB₁'e hp⟩)
      (hγ₁'.image_eq ▸ isPreconnected_Icc.image _ hγ₁'.isPiecewiseAffineOn.continuousOn)
      ⟨γ₁ 0, hends.1.1, hH₁γ₁0⟩ (by rw [h10]; norm_num)
  obtain ⟨u', hu', hu'J⟩ := exists_tubeSectorUpper_param k
  have hB₁'J : H₁ '' B₁ ∩ (tubeUpperArc k ∪ (tubeEdge k 0 ∪ tubeUpperArc (k + 1))) =
      {(H₁ ∘ γ₁) 0, (H₁ ∘ γ₁) 1} := by
    apply Subset.antisymm
    · rintro p ⟨⟨x, hx, rfl⟩, hJ⟩
      have hxJ : H₁ x ∈ tubeCellArc k ∪ tubeCellArc (k + 1) := by
        rcases hJ with hJ | hJ | hJ
        · exact Or.inl (tubeUpperArc_subset_tubeCellArc k hJ)
        · exact absurd hJ (disjoint_left.mp hB₁'e ⟨x, hx, rfl⟩)
        · exact Or.inr (tubeUpperArc_subset_tubeCellArc (k + 1) hJ)
      have hHx : H₁ (H₁ x) = H₁ x := hH₁J hxJ
      have hxeq : x = H₁ x := hH₁.bijOn.injOn (hB₁ hx) (hB₁'S ⟨x, hx, rfl⟩) hHx.symm
      have hxB : x ∈ B₁ ∩ (tubeCellArc k ∪ tubeCellArc (k + 1)) := by
        refine ⟨hx, ?_⟩
        rw [hxeq]
        exact hxJ
      rw [hB₁J] at hxB
      rcases hxB with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro p (rfl | rfl)
      · refine ⟨⟨γ₁ 0, hends.1.1, rfl⟩, Or.inl ?_⟩
        change H₁ (γ₁ 0) ∈ tubeUpperArc k
        rw [hH₁γ₁0, h10]
        exact ⟨3 / 4, ⟨by norm_num, by norm_num⟩, tubeMeridianParam_threeQuarter _⟩
      · refine ⟨⟨γ₁ 1, hends.2.1, rfl⟩, Or.inr (Or.inr ?_)⟩
        change H₁ (γ₁ 1) ∈ tubeUpperArc (k + 1)
        rw [hH₁γ₁1, h11]
        exact ⟨3 / 4, ⟨by norm_num, by norm_num⟩, tubeMeridianParam_threeQuarter _⟩
  obtain ⟨H₂, hH₂, hH₂J, hH₂B⟩ := exists_isPLHomeomorphOn_crosscut_move hu' hu'J hγ₁'
    (isPLHomeomorphOn_tubeEdgeParam k 1) hB₁'U (tubeEdge_one_subset_tubeSectorUpper k) hB₁'J
    (by
      rw [tubeEdge_one_inter_tubeSectorUpper_boundary, Function.comp_apply, Function.comp_apply,
        hH₁γ₁0, hH₁γ₁1, h10, h11])
    (by rw [Function.comp_apply, hH₁γ₁0, h10, tubeEdgeParam_zero])
    (by rw [Function.comp_apply, hH₁γ₁1, h11, tubeEdgeParam_one])
  have hL := isPolyhedron_tubeSectorLower k
  obtain ⟨H₃, hH₃, hH₃L, hH₃U⟩ := exists_isPLHomeomorphOn_union hL
    (isPolyhedron_tubeSectorUpper k) hL.isPLHomeomorphOn_id hH₂
    (fun p hp => by
      rw [tubeSectorLower_inter_tubeSectorUpper] at hp
      exact (hH₂J (Or.inr (Or.inl hp))).symm)
    (fun p hp => ⟨p, hp, rfl⟩)
  rw [tubeSectorLower_union_tubeSectorUpper] at hH₃
  refine ⟨H₃ ∘ H₁, hH₁.trans hH₃, ?_, ?_, ?_⟩
  · intro p hp
    have hH₁p : H₁ p = p := hH₁J hp
    change H₃ (H₁ p) = p
    rw [hH₁p]
    have hpS : p ∈ tubeSector k :=
      union_subset (tubeCellArc_subset_tubeSector k) (tubeCellArc_add_one_subset_tubeSector k) hp
    rw [← tubeSectorLower_union_tubeSectorUpper] at hpS
    rcases hpS with hpL | hpU
    · exact hH₃L hpL
    · rw [hH₃U hpU]
      apply hH₂J
      rcases hp with hp | hp
      · exact Or.inl (mem_tubeUpperArc_of_mem_tubeCellArc hp hpU.2)
      · exact Or.inr (Or.inr (mem_tubeUpperArc_of_mem_tubeCellArc hp hpU.2))
  · have he : tubeEdge k 0 ⊆ tubeSectorLower k := by
      rw [← tubeSectorLower_inter_tubeSectorUpper]
      exact inter_subset_left
    rw [image_comp, hH₁B, (hH₃L.mono he).image_eq, image_id]
  · rw [image_comp, (hH₃U.mono hB₁'U).image_eq, hH₂B]

theorem tubeSector_inter_tubeCellArc_subset (i j : Fin 4) :
    tubeSector j ∩ tubeCellArc i ⊆ tubeCellArc j ∪ tubeCellArc (j + 1) := by
  rintro p ⟨hpS, hpA⟩
  by_contra hn
  have hO : p ∈ tubeSector j \ (tubeCellArc j ∪ tubeCellArc (j + 1)) := ⟨hpS, hn⟩
  rw [tubeSector_sdiff] at hO
  obtain ⟨-, h1, h2⟩ := hO
  obtain ⟨-, h3, h4⟩ := (mem_tubeCellArc_iff_tubeLeafCoord i).mp hpA
  rcases fourSpokeIndexCases i with rfl | rfl | rfl | rfl <;>
    rcases fourSpokeIndexCases j with rfl | rfl | rfl | rfl <;>
    simp only [tubeLeafCoord_zero, tubeLeafCoord_one, tubeLeafCoord_two, tubeLeafCoord_three,
      tubeLeafCoord_zero_add_one, tubeLeafCoord_one_add_one, tubeLeafCoord_two_add_one,
      tubeLeafCoord_three_add_one] at h1 h2 h3 h4 <;>
    linarith

theorem exists_mem_tubeSector {p : (ℝ × ℝ) × ℝ} (hp : p ∈ tubeCellSphere) :
    ∃ k, p ∈ tubeSector k := by
  rcases le_total 0 p.1.1 with hx | hx <;> rcases le_total 0 p.1.2 with hy | hy
  · exact ⟨0, hp, by rw [tubeLeafCoord_zero]; exact hx,
      by rw [tubeLeafCoord_zero_add_one]; exact hy⟩
  · exact ⟨3, hp, by rw [tubeLeafCoord_three]; linarith,
      by rw [tubeLeafCoord_three_add_one]; exact hx⟩
  · exact ⟨1, hp, by rw [tubeLeafCoord_one]; exact hy,
      by rw [tubeLeafCoord_one_add_one]; linarith⟩
  · exact ⟨2, hp, by rw [tubeLeafCoord_two]; linarith,
      by rw [tubeLeafCoord_two_add_one]; linarith⟩

theorem exists_tubeCellSphere_glue {M : Fin 4 → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hM : ∀ k, IsPLHomeomorphOn (M k) (tubeSector k) (tubeSector k))
    (hMid : ∀ k, EqOn (M k) id (tubeCellArc k ∪ tubeCellArc (k + 1))) :
    ∃ h : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ, IsPLHomeomorphOn h tubeCellSphere tubeCellSphere ∧
      (∀ k, EqOn h (M k) (tubeSector k)) ∧ ∀ k, EqOn h id (tubeCellArc k) := by
  have hfix : ∀ k, EqOn (M k) id (tubeSector k ∩ ⋃ i, tubeCellArc i) := by
    rintro k p ⟨hpS, hpX⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hpX
    exact hMid k (tubeSector_inter_tubeCellArc_subset i k ⟨hpS, hi⟩)
  have hinter : ∀ j k : Fin 4, j ≠ k → tubeSector j ∩ tubeSector k ⊆ ⋃ i, tubeCellArc i := by
    rintro j k hjk p ⟨hj, hk⟩
    by_contra hn
    have hj' : p ∈ tubeSector j \ (tubeCellArc j ∪ tubeCellArc (j + 1)) :=
      ⟨hj, fun h => hn (h.elim (fun h => mem_iUnion.mpr ⟨j, h⟩)
        fun h => mem_iUnion.mpr ⟨j + 1, h⟩)⟩
    have hk' : p ∈ tubeSector k \ (tubeCellArc k ∪ tubeCellArc (k + 1)) :=
      ⟨hk, fun h => hn (h.elim (fun h => mem_iUnion.mpr ⟨k, h⟩)
        fun h => mem_iUnion.mpr ⟨k + 1, h⟩)⟩
    rw [tubeSector_sdiff] at hj' hk'
    exact not_tubeLeafCoord_pos_pos_of_ne hjk p.1 ⟨hj'.2.1, hj'.2.2, hk'.2.1, hk'.2.2⟩
  have hP := isPolyhedron_tubeSector
  obtain ⟨h₁, hh₁, hh₁0, hh₁1, hh₁X⟩ := exists_isPLHomeomorphOn_union_of_eqOn_id (hP 0) (hP 1)
    (hM 0) (hM 1) (hinter 0 1 (by decide)) (hfix 0) (hfix 1)
  obtain ⟨h₂, hh₂, hh₂01, hh₂2, hh₂X⟩ := exists_isPLHomeomorphOn_union_of_eqOn_id
    ((hP 0).union (hP 1)) (hP 2) hh₁ (hM 2)
    (by
      rw [union_inter_distrib_right]
      exact union_subset (hinter 0 2 (by decide)) (hinter 1 2 (by decide)))
    hh₁X (hfix 2)
  obtain ⟨h₃, hh₃, hh₃012, hh₃3, hh₃X⟩ := exists_isPLHomeomorphOn_union_of_eqOn_id
    (((hP 0).union (hP 1)).union (hP 2)) (hP 3) hh₂ (hM 3)
    (by
      rw [union_inter_distrib_right, union_inter_distrib_right]
      exact union_subset (union_subset (hinter 0 3 (by decide)) (hinter 1 3 (by decide)))
        (hinter 2 3 (by decide)))
    hh₂X (hfix 3)
  have hcover : tubeSector 0 ∪ tubeSector 1 ∪ tubeSector 2 ∪ tubeSector 3 = tubeCellSphere := by
    apply Subset.antisymm
    · exact union_subset (union_subset (union_subset (fun p hp => hp.1) fun p hp => hp.1)
        fun p hp => hp.1) fun p hp => hp.1
    · intro p hp
      obtain ⟨k, hk⟩ := exists_mem_tubeSector hp
      rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl hk))
      · exact Or.inl (Or.inl (Or.inr hk))
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk
  rw [hcover] at hh₃
  refine ⟨h₃, hh₃, ?_, ?_⟩
  · intro k
    rcases fourSpokeIndexCases k with rfl | rfl | rfl | rfl
    · exact fun p hp =>
        (hh₃012 (Or.inl (Or.inl hp))).trans ((hh₂01 (Or.inl hp)).trans (hh₁0 hp))
    · exact fun p hp =>
        (hh₃012 (Or.inl (Or.inr hp))).trans ((hh₂01 (Or.inr hp)).trans (hh₁1 hp))
    · exact fun p hp => (hh₃012 (Or.inr hp)).trans (hh₂2 hp)
    · exact hh₃3
  · intro k p hp
    have hpS := tubeCellArc_subset_tubeCellSphere k hp
    rw [← hcover] at hpS
    exact hh₃X ⟨hpS, mem_iUnion.mpr ⟨k, hp⟩⟩

theorem exists_tubeCellSphere_capFix {Δ₀ Δ₁ : Set ((ℝ × ℝ) × ℝ)}
    {q₀ q₁ : (Fin 3 → ℝ) → (ℝ × ℝ) × ℝ}
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ₀)
    (hq₁ : IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ₁)
    (hΔ₀ : Δ₀ ⊆ tubeCellSphere) (hΔ₁ : Δ₁ ⊆ tubeCellSphere) (hdis : Disjoint Δ₀ Δ₁)
    (hb₀ : ∀ k, q₀ '' stdSimplexBoundary 2 ∩ tubeCellArc k = {(fourSpokeModelLeaf k, 0)})
    (hb₁ : ∀ k, q₁ '' stdSimplexBoundary 2 ∩ tubeCellArc k = {(fourSpokeModelLeaf k, 1)})
    (hp₀ : ((0 : ℝ × ℝ), (0 : ℝ)) ∈ Δ₀) (hp₁ : ((0 : ℝ × ℝ), (1 : ℝ)) ∈ Δ₁) :
    ∃ h : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ, IsPLHomeomorphOn h tubeCellSphere tubeCellSphere ∧
      (∀ k, EqOn h id (tubeCellArc k)) ∧ h '' Δ₀ = spliceSquare ×ˢ ({0} : Set ℝ) ∧
        h '' Δ₁ = spliceSquare ×ˢ ({1} : Set ℝ) := by
  have hsub : ∀ {q : (Fin 3 → ℝ) → (ℝ × ℝ) × ℝ} {Δ : Set ((ℝ × ℝ) × ℝ)},
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ → q '' stdSimplexBoundary 2 ⊆ Δ := by
    intro q Δ hq
    rw [← hq.image_eq]
    exact image_mono fun x hx => hx.1
  obtain ⟨B₀, β₀, hβ₀, hβ₀0, hβ₀1, hB₀S, hB₀J, hB₀C, hC₀B⟩ :=
    exists_tubeCrosscuts hq₀.isPLSphere_image_stdSimplexBoundary ((hsub hq₀).trans hΔ₀) hb₀
  obtain ⟨B₁, β₁, hβ₁, hβ₁0, hβ₁1, hB₁S, hB₁J, hB₁C, hC₁B⟩ :=
    exists_tubeCrosscuts hq₁.isPLSphere_image_stdSimplexBoundary ((hsub hq₁).trans hΔ₁) hb₁
  have hM : ∀ k, ∃ M : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ,
      IsPLHomeomorphOn M (tubeSector k) (tubeSector k) ∧
        EqOn M id (tubeCellArc k ∪ tubeCellArc (k + 1)) ∧ M '' B₀ k = tubeEdge k 0 ∧
          M '' B₁ k = tubeEdge k 1 := fun k =>
    exists_tubeSector_double_move (hβ₀ k) (hβ₁ k) (hβ₀0 k) (hβ₀1 k) (hβ₁0 k) (hβ₁1 k)
      (hB₀S k) (hB₁S k) (hB₀J k) (hB₁J k)
      (disjoint_of_subset ((hB₀C k).trans (hsub hq₀)) ((hB₁C k).trans (hsub hq₁)) hdis)
  choose M hMpl hMid hM0 hM1 using hM
  obtain ⟨h, hh, hhM, hhid⟩ := exists_tubeCellSphere_glue hMpl hMid
  have hfix0 : h ((0 : ℝ × ℝ), (0 : ℝ)) = ((0 : ℝ × ℝ), (0 : ℝ)) :=
    hhid 0 (tubeCellPole_zero_mem_tubeCellArc 0)
  have hfix1 : h ((0 : ℝ × ℝ), (1 : ℝ)) = ((0 : ℝ × ℝ), (1 : ℝ)) :=
    hhid 0 (tubeCellPole_one_mem_tubeCellArc 0)
  have himage : ∀ {C : Set ((ℝ × ℝ) × ℝ)} {B : Fin 4 → Set ((ℝ × ℝ) × ℝ)} {c : ℝ},
      (∀ k, B k ⊆ tubeSector k) → (∀ k, M k '' B k = tubeEdge k c) → (∀ k, B k ⊆ C) →
        C ⊆ ⋃ k, B k → h '' C = spliceSquareBoundary ×ˢ ({c} : Set ℝ) := by
    intro C B c hBS hMB hBC hCB
    rw [← iUnion_tubeEdge c]
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hCB hp)
      rw [hhM k (hBS k hk)]
      exact mem_iUnion.mpr ⟨k, hMB k ▸ mem_image_of_mem (M k) hk⟩
    · refine iUnion_subset fun k => ?_
      rw [← hMB k, ← ((hhM k).mono (hBS k)).image_eq]
      exact image_mono (hBC k)
  have hpoly : ∀ {q : (Fin 3 → ℝ) → (ℝ × ℝ) × ℝ} {Δ : Set ((ℝ × ℝ) × ℝ)},
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ → Δ ⊆ tubeCellSphere →
        IsPLHomeomorphOn (h ∘ q) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (h '' Δ) := fun hq hΔ =>
    hq.trans (hh.restrict (IsPLBall.isPolyhedron ⟨_, hq⟩) hΔ)
  have hsphere : ∀ {Δ : Set ((ℝ × ℝ) × ℝ)}, Δ ⊆ tubeCellSphere → h '' Δ ⊆ tubeCellSphere :=
    fun hΔ => (image_mono hΔ).trans hh.image_eq.subset
  refine ⟨h, hh, hhid, ?_, ?_⟩
  · refine eq_bottom_face_of_isPLHomeomorphOn (hpoly hq₀ hΔ₀) (hsphere hΔ₀)
      (by rw [image_comp]; exact himage hB₀S hM0 hB₀C hC₀B) ⟨_, hp₀, hfix0⟩ ?_
    rintro ⟨x, hx, hxe⟩
    have hxp := hh.bijOn.injOn (hΔ₀ hx) (hΔ₁ hp₁) (hxe.trans hfix1.symm)
    rw [hxp] at hx
    exact disjoint_left.mp hdis hx hp₁
  · refine eq_top_face_of_isPLHomeomorphOn (hpoly hq₁ hΔ₁) (hsphere hΔ₁)
      (by rw [image_comp]; exact himage hB₁S hM1 hB₁C hC₁B) ⟨_, hp₁, hfix1⟩ ?_
    rintro ⟨x, hx, hxe⟩
    have hxp := hh.bijOn.injOn (hΔ₁ hx) (hΔ₀ hp₀) (hxe.trans hfix0.symm)
    rw [hxp] at hx
    exact disjoint_left.mp hdis hp₀ hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeCapFix.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeMarkedCell.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_tubeCellSphere_of_marked {S D₀ D₁ : Set E} {y₀ y₁ : E}
    {T : Fin 4 → Set E} {γ : Fin 4 → ℝ → E} {q₀ q₁ : (Fin 3 → ℝ) → E} (hS : IsPLSphere 2 S)
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (T i)) (hγzero : ∀ i, γ i 0 = y₀)
    (hγone : ∀ i, γ i 1 = y₁) (hTS : ∀ i, T i ⊆ S)
    (hTT : ∀ i j, i ≠ j → T i ∩ T j = {y₀, y₁})
    (hsep : ∀ i : Fin 4, ∀ U ⊆ S \ (T i ∪ T (i + 2)), IsPreconnected U →
      (U ∩ T (i + 1)).Nonempty → (U ∩ T (i + 3)).Nonempty → False)
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hq₁ : IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hD₀S : D₀ ⊆ S) (hD₁S : D₁ ⊆ S)
    (hdis : Disjoint D₀ D₁) (hb₀ : ∀ i, q₀ '' stdSimplexBoundary 2 ∩ T i = {γ i (1 / 4)})
    (hb₁ : ∀ i, q₁ '' stdSimplexBoundary 2 ∩ T i = {γ i (3 / 4)}) (hy₀ : y₀ ∈ D₀)
    (hy₁ : y₁ ∈ D₁) :
    ∃ g : E → (ℝ × ℝ) × ℝ, IsPLHomeomorphOn g S tubeCellSphere ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, g (γ i t) = tubeMeridianParam (fourSpokeModelLeaf i) t) ∧
        g '' D₀ = spliceSquare ×ˢ ({0} : Set ℝ) ∧ g '' D₁ = spliceSquare ×ˢ ({1} : Set ℝ) := by
  have hinv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Function.invFunOn (γ i) (Icc 0 1) (γ i t) = t :=
    fun i t ht => (hγ i).bijOn.invOn_invFunOn.1 ht
  obtain ⟨g₁, hg₁, -, -, hg₁t, hg₁T⟩ := exists_isPLHomeomorphOn_of_fourArcSphere hS
    isPLSphere_tubeCellSphere hγ hγzero hγone hTS tubeCellArc_subset_tubeCellSphere hTT
    (fun i j hij => tubeCellArc_inter hij) hsep tubeCellArc_sep (π := Equiv.refl (Fin 4))
    (fun _ => rfl)
    (t := fun i => tubeMeridianParam (fourSpokeModelLeaf i) ∘ Function.invFunOn (γ i) (Icc 0 1))
    (fun i => (hγ i).symm.trans (isPLHomeomorphOn_tubeCellArc i))
    (fun i => by
      rw [← hγzero i, Function.comp_apply, hinv i 0 ⟨le_rfl, zero_le_one⟩,
        tubeMeridianParam_zero])
    (fun i => by
      rw [← hγone i, Function.comp_apply, hinv i 1 ⟨zero_le_one, le_rfl⟩,
        tubeMeridianParam_one])
  have hg₁T' : ∀ k, g₁ '' T k = tubeCellArc k := hg₁T
  have hg₁γ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      g₁ (γ i t) = tubeMeridianParam (fourSpokeModelLeaf i) t := by
    intro i t ht
    rw [hg₁t i ((hγ i).bijOn.mapsTo ht)]
    simp only [Function.comp_apply, hinv i t ht]
  have hpolyD : ∀ {q : (Fin 3 → ℝ) → E} {D : Set E},
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D → D ⊆ S →
        IsPLHomeomorphOn (g₁ ∘ q) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g₁ '' D) := fun hq hD =>
    hq.trans (hg₁.restrict (IsPLBall.isPolyhedron ⟨_, hq⟩) hD)
  have hbd : ∀ {q : (Fin 3 → ℝ) → E} {D : Set E},
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D → D ⊆ S → ∀ s ∈ Icc (0 : ℝ) 1,
        (∀ i, q '' stdSimplexBoundary 2 ∩ T i = {γ i s}) → ∀ k,
          (g₁ ∘ q) '' stdSimplexBoundary 2 ∩ tubeCellArc k =
            {tubeMeridianParam (fourSpokeModelLeaf k) s} := by
    intro q D hq hD s hs hb k
    have hsub : q '' stdSimplexBoundary 2 ⊆ S := by
      refine subset_trans ?_ hD
      rw [← hq.image_eq]
      exact image_mono fun x hx => hx.1
    rw [image_comp, ← hg₁T' k, ← hg₁.bijOn.injOn.image_inter hsub (hTS k), hb k,
      image_singleton, hg₁γ k s hs]
  have hΔdis : Disjoint (g₁ '' D₀) (g₁ '' D₁) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hyx' := hg₁.bijOn.injOn (hD₁S hy) (hD₀S hx) hyx
    rw [hyx'] at hy
    exact disjoint_left.mp hdis hx hy
  have hy₀' : g₁ y₀ = ((0 : ℝ × ℝ), (0 : ℝ)) := by
    rw [← hγzero 0, hg₁γ 0 0 ⟨le_rfl, zero_le_one⟩, tubeMeridianParam_zero]
  have hy₁' : g₁ y₁ = ((0 : ℝ × ℝ), (1 : ℝ)) := by
    rw [← hγone 0, hg₁γ 0 1 ⟨zero_le_one, le_rfl⟩, tubeMeridianParam_one]
  obtain ⟨h, hh, hhid, hh₀, hh₁⟩ := exists_tubeCellSphere_capFix (hpolyD hq₀ hD₀S)
    (hpolyD hq₁ hD₁S) ((image_mono hD₀S).trans hg₁.image_eq.subset)
    ((image_mono hD₁S).trans hg₁.image_eq.subset) hΔdis
    (fun k => by
      rw [hbd hq₀ hD₀S (1 / 4) ⟨by norm_num, by norm_num⟩ hb₀ k, tubeMeridianParam_quarter])
    (fun k => by
      rw [hbd hq₁ hD₁S (3 / 4) ⟨by norm_num, by norm_num⟩ hb₁ k,
        tubeMeridianParam_threeQuarter])
    ⟨y₀, hy₀, hy₀'⟩ ⟨y₁, hy₁, hy₁'⟩
  refine ⟨h ∘ g₁, hg₁.trans hh, ?_, ?_, ?_⟩
  · intro i t ht
    change h (g₁ (γ i t)) = _
    rw [hg₁γ i t ht]
    exact hhid i ⟨t, ht, rfl⟩
  · rw [image_comp, hh₀]
  · rw [image_comp, hh₁]

theorem exists_isPLHomeomorphOn_spliceCylinder_of_marked {c : E}
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] (hK : IsConeBase c K)
    {D₀ D₁ : Set E} {y₀ y₁ : E} {T : Fin 4 → Set E} {γ : Fin 4 → ℝ → E}
    {q₀ q₁ : (Fin 3 → ℝ) → E} (hS : IsPLSphere 2 K.space)
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (T i)) (hγzero : ∀ i, γ i 0 = y₀)
    (hγone : ∀ i, γ i 1 = y₁) (hTS : ∀ i, T i ⊆ K.space)
    (hTT : ∀ i j, i ≠ j → T i ∩ T j = {y₀, y₁})
    (hsep : ∀ i : Fin 4, ∀ U ⊆ K.space \ (T i ∪ T (i + 2)), IsPreconnected U →
      (U ∩ T (i + 1)).Nonempty → (U ∩ T (i + 3)).Nonempty → False)
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hq₁ : IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hD₀S : D₀ ⊆ K.space)
    (hD₁S : D₁ ⊆ K.space) (hdis : Disjoint D₀ D₁)
    (hb₀ : ∀ i, q₀ '' stdSimplexBoundary 2 ∩ T i = {γ i (1 / 4)})
    (hb₁ : ∀ i, q₁ '' stdSimplexBoundary 2 ∩ T i = {γ i (3 / 4)}) (hy₀ : y₀ ∈ D₀)
    (hy₁ : y₁ ∈ D₁) :
    ∃ G : (ℝ × ℝ) × ℝ → E, IsPLHomeomorphOn G spliceCylinder (coneSet c K.space) ∧
      G ((0 : ℝ × ℝ), (1 / 2 : ℝ)) = c ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G (tubeMeridianParam (fourSpokeModelLeaf i) t) = γ i t) ∧
      (∀ i, G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        coneSet c (T i)) ∧
      G '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) = coneSet c {y₀, y₁} ∧
      G '' (spliceSquare ×ˢ ({0} : Set ℝ)) = D₀ ∧
      G '' (spliceSquare ×ˢ ({1} : Set ℝ)) = D₁ ∧ G '' tubeCellSphere = K.space := by
  classical
  obtain ⟨g, hg, hgγ, hg₀, hg₁⟩ := exists_isPLHomeomorphOn_tubeCellSphere_of_marked hS hγ
    hγzero hγone hTS hTT hsep hq₀ hq₁ hD₀S hD₁S hdis hb₀ hb₁ hy₀ hy₁
  obtain ⟨K₀, hK₀fin, hK₀S, hK₀, hK₀C⟩ := exists_tubeCellSphere_coneBase
  have : Finite K₀.faces := hK₀fin.to_subtype
  have hginv : IsPLHomeomorphOn (Function.invFunOn g K.space) K₀.space K.space := by
    rw [hK₀S]
    exact hg.symm
  obtain ⟨G, hG, hGg, hGc, -, hGcone⟩ := exists_isPLHomeomorphOn_coneComplex_pair hK₀ hK hginv
  rw [hK₀C, coneComplex_space_eq_coneSet] at hG
  have hleft : LeftInvOn (Function.invFunOn g K.space) g K.space :=
    hg.bijOn.invOn_invFunOn.1
  have hgT : ∀ i, g '' T i = tubeCellArc i := by
    intro i
    rw [← (hγ i).image_eq, image_image]
    exact image_congr (hgγ i)
  have hginvT : ∀ i, Function.invFunOn g K.space '' tubeCellArc i = T i := by
    intro i
    rw [← hgT i]
    exact (hleft.mono (hTS i)).image_image
  have hsphere : ∀ {X : Set ((ℝ × ℝ) × ℝ)}, X ⊆ tubeCellSphere → X ⊆ K₀.space := by
    intro X hX
    rw [hK₀S]
    exact hX
  have hgy₀ : g y₀ = ((0 : ℝ × ℝ), (0 : ℝ)) := by
    rw [← hγzero 0, hgγ 0 0 ⟨le_rfl, zero_le_one⟩, tubeMeridianParam_zero]
  have hgy₁ : g y₁ = ((0 : ℝ × ℝ), (1 : ℝ)) := by
    rw [← hγone 0, hgγ 0 1 ⟨zero_le_one, le_rfl⟩, tubeMeridianParam_one]
  have hy₀S : y₀ ∈ K.space := hγzero 0 ▸ hTS 0 ((hγ 0).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩)
  have hy₁S : y₁ ∈ K.space := hγone 0 ▸ hTS 0 ((hγ 0).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩)
  have hface : ∀ {z : ℝ}, z = 0 ∨ z = 1 → spliceSquare ×ˢ ({z} : Set ℝ) ⊆ K₀.space :=
    fun hz => hsphere fun p hp => mem_tubeCellSphere_iff.mpr (Or.inl ⟨hp.1, by
      rcases hz with rfl | rfl
      · exact Or.inl hp.2
      · exact Or.inr hp.2⟩)
  refine ⟨G, hG, hGc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t ht
    rw [hGg (hsphere (tubeCellArc_subset_tubeCellSphere i) ⟨t, ht, rfl⟩), ← hgγ i t ht,
      hleft ((hTS i) ((hγ i).bijOn.mapsTo ht))]
  · intro i
    rw [← coneSet_tubeMeridian]
    exact (hGcone (tubeCellArc i) (hsphere (tubeCellArc_subset_tubeCellSphere i))).trans
      (congrArg (coneSet c) (hginvT i))
  · rw [← coneSet_tubeCellPoles, hGcone _ (hsphere fun p hp => by
      rcases hp with rfl | rfl
      · exact tubeCellPole_mem_tubeCellSphere (Or.inl rfl)
      · exact tubeCellPole_mem_tubeCellSphere (Or.inr rfl)), image_pair, ← hgy₀, ← hgy₁,
      hleft hy₀S, hleft hy₁S]
  · rw [(hGg.mono (hface (Or.inl rfl))).image_eq, ← hg₀, (hleft.mono hD₀S).image_image]
  · rw [(hGg.mono (hface (Or.inr rfl))).image_eq, ← hg₁, (hleft.mono hD₁S).image_image]
  · rw [← hK₀S, hGg.image_eq, hginv.image_eq]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeMarkedCell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeChain.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem segment_fourSpokeModelLeaf_subset_spliceSquare (i : Fin 4) :
    segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ⊆ spliceSquare :=
  isHPolytope_spliceSquare.convex.segment_subset zero_mem_spliceSquare
    (fourSpokeModelLeaf_mem_spliceSquareBoundary i).1

theorem segment_fourSpokeModelLeaf_zero_inter_one :
    segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 0) ∩ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 1) =
      {0} := by
  apply Subset.antisymm
  · rintro p ⟨h0, h1⟩
    obtain ⟨a, -, rfl⟩ := mem_segment_zero_iff_smul.mp h0
    obtain ⟨b, -, hb⟩ := mem_segment_zero_iff_smul.mp h1
    have ha : a = 0 := by
      have h := congrArg Prod.fst hb
      simpa [fourSpokeModelLeaf] using h
    rw [ha, zero_smul]
    exact mem_singleton _
  · rintro p rfl
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

theorem eq_zero_of_image_segment_fourSpokeModelLeaf {h : ℝ × ℝ → ℝ × ℝ}
    (hseg : ∀ i, h '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i)) : h 0 = 0 := by
  have h0 : h 0 ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 0) := by
    rw [← hseg 0]
    exact mem_image_of_mem h (left_mem_segment ℝ _ _)
  have h1 : h 0 ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 1) := by
    rw [← hseg 1]
    exact mem_image_of_mem h (left_mem_segment ℝ _ _)
  have hmem : h 0 ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 0) ∩
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 1) := ⟨h0, h1⟩
  rw [segment_fourSpokeModelLeaf_zero_inter_one] at hmem
  exact hmem

theorem image_comp_prodMap_id_right {F : Type*} (Φ : (ℝ × ℝ) × ℝ → F) (s : ℝ → ℝ)
    (X : Set (ℝ × ℝ)) (Y : Set ℝ) : (Φ ∘ Prod.map id s) '' (X ×ˢ Y) = Φ '' (X ×ˢ (s '' Y)) := by
  rw [image_comp, prodMap_image_prod, image_id]

theorem image_comp_prodMap_id_left {F : Type*} (Φ : (ℝ × ℝ) × ℝ → F) (h : ℝ × ℝ → ℝ × ℝ)
    (X : Set (ℝ × ℝ)) (Y : Set ℝ) : (Φ ∘ Prod.map h id) '' (X ×ˢ Y) = Φ '' ((h '' X) ×ˢ Y) := by
  rw [image_comp, prodMap_image_prod, image_id]

theorem exists_spliceSquare_transition {G G' : (ℝ × ℝ) × ℝ → E} {B B' : Set E}
    (hG : IsPLHomeomorphOn G (spliceSquare ×ˢ Icc (0 : ℝ) 1) B)
    (hG' : IsPLHomeomorphOn G' (spliceSquare ×ˢ Icc (0 : ℝ) 1) B')
    (hcap : G '' (spliceSquare ×ˢ ({1} : Set ℝ)) = G' '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (harm : ∀ i, G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
      G' '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ)))
    (hpt : ∀ i, G (fourSpokeModelLeaf i, 1) = G' (fourSpokeModelLeaf i, 0)) :
    ∃ h : ℝ × ℝ → ℝ × ℝ, IsPLHomeomorphOn h spliceSquare spliceSquare ∧
      (∀ x ∈ spliceSquare, G' (h x, 0) = G (x, 1)) ∧
      (∀ i, h '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
        segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i)) ∧
      ∀ i, h (fourSpokeModelLeaf i) = fourSpokeModelLeaf i := by
  have hsq : IsPolyhedron spliceSquare := isHPolytope_spliceSquare.isPolyhedron
  have hsub : ∀ a ∈ Icc (0 : ℝ) 1,
      spliceSquare ×ˢ ({a} : Set ℝ) ⊆ spliceSquare ×ˢ Icc (0 : ℝ) 1 :=
    fun a ha => prod_mono subset_rfl (singleton_subset_iff.mpr ha)
  have htop : IsPLHomeomorphOn G (spliceSquare ×ˢ ({1} : Set ℝ))
      (G '' (spliceSquare ×ˢ ({1} : Set ℝ))) :=
    hG.restrict (isPolyhedron_prod_singleton hsq 1) (hsub 1 ⟨zero_le_one, le_rfl⟩)
  have hbot : IsPLHomeomorphOn G' (spliceSquare ×ˢ ({0} : Set ℝ))
      (G' '' (spliceSquare ×ˢ ({0} : Set ℝ))) :=
    hG'.restrict (isPolyhedron_prod_singleton hsq 0) (hsub 0 ⟨le_rfl, zero_le_one⟩)
  have hbot' : IsPLHomeomorphOn (Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)))
      (G '' (spliceSquare ×ˢ ({1} : Set ℝ))) (spliceSquare ×ˢ ({0} : Set ℝ)) := by
    rw [hcap]
    exact hbot.symm
  obtain ⟨h, hh, hhG, hhseg⟩ : ∃ h : ℝ × ℝ → ℝ × ℝ,
      IsPLHomeomorphOn h spliceSquare spliceSquare ∧
        (∀ x ∈ spliceSquare, G' (h x, 0) = G (x, 1)) ∧
        ∀ i, h '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
          segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) := by
    refine ⟨Prod.fst ∘ Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) ∘ G ∘
      fun x => (x, (1 : ℝ)), (((hsq.isPLHomeomorphOn_prod_const 1).trans htop).trans
        hbot').trans (hsq.isPLHomeomorphOn_fst_prod_const 0), fun x hx => ?_, fun i => ?_⟩
    · have hmem : G (x, 1) ∈ G' '' (spliceSquare ×ˢ ({0} : Set ℝ)) := by
        rw [← hcap]
        exact mem_image_of_mem G ⟨hx, mem_singleton _⟩
      have hw := hbot.bijOn.invOn_invFunOn.2 hmem
      have hw2 : (Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1))).2 = 0 :=
        (hbot.symm.bijOn.mapsTo hmem).2
      have hpair : ((Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1))).1,
          (0 : ℝ)) = Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1)) :=
        Prod.ext rfl hw2.symm
      change G' ((Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1))).1, 0) =
        G (x, 1)
      rw [hpair]
      exact hw
    · rw [image_comp, image_comp, image_comp, ← prod_singleton, harm i,
        ((hbot.bijOn.invOn_invFunOn.1).mono
          (prod_mono (segment_fourSpokeModelLeaf_subset_spliceSquare i) subset_rfl)).image_image,
        fst_image_prod _ (singleton_nonempty 0)]
  refine ⟨h, hh, hhG, hhseg, fun i => ?_⟩
  have hri : fourSpokeModelLeaf i ∈ spliceSquare :=
    (fourSpokeModelLeaf_mem_spliceSquareBoundary i).1
  have heq := hhG _ hri
  rw [hpt i] at heq
  have hsame := hG'.bijOn.injOn ⟨hh.bijOn.mapsTo hri, le_rfl, zero_le_one⟩
    ⟨hri, le_rfl, zero_le_one⟩ heq
  exact congrArg Prod.fst hsame

theorem exists_spliceCylinder_stack {Φ Ψ : (ℝ × ℝ) × ℝ → E} {A B : Set E}
    (hΦ : IsPLHomeomorphOn Φ (spliceSquare ×ˢ Icc (0 : ℝ) 1) A)
    (hΨ : IsPLHomeomorphOn Ψ (spliceSquare ×ˢ Icc (0 : ℝ) 1) B)
    (hΦΨ : ∀ x ∈ spliceSquare, Φ (x, 1) = Ψ (x, 0))
    (hAB : A ∩ B = Φ '' (spliceSquare ×ˢ ({1} : Set ℝ))) :
    ∃ Θ : (ℝ × ℝ) × ℝ → E, IsPLHomeomorphOn Θ (spliceSquare ×ˢ Icc (0 : ℝ) 1) (A ∪ B) ∧
      (∀ x ∈ spliceSquare, Θ (x, 0) = Φ (x, 0)) ∧ (∀ x ∈ spliceSquare, Θ (x, 1) = Ψ (x, 1)) ∧
      ∀ X ⊆ spliceSquare, Θ '' (X ×ˢ Icc (0 : ℝ) 1) =
        Φ '' (X ×ˢ Icc (0 : ℝ) 1) ∪ Ψ '' (X ×ˢ Icc (0 : ℝ) 1) := by
  have hsq : IsPolyhedron spliceSquare := isHPolytope_spliceSquare.isPolyhedron
  have hs₀ : IsPLHomeomorphOn (fun t : ℝ => 2 * t + 0) (Icc 0 (1 / 2)) (Icc 0 1) :=
    isPLHomeomorphOn_mul_add_Icc two_pos (by norm_num) (by norm_num)
  have hs₁ : IsPLHomeomorphOn (fun t : ℝ => 2 * t + -1) (Icc (1 / 2) 1) (Icc 0 1) :=
    isPLHomeomorphOn_mul_add_Icc two_pos (by norm_num) (by norm_num)
  have hf := (hsq.isPLHomeomorphOn_id.prodMap hs₀).trans hΦ
  have hg := (hsq.isPLHomeomorphOn_id.prodMap hs₁).trans hΨ
  obtain ⟨Θ, hΘ, hΘf, hΘg⟩ := exists_isPLHomeomorphOn_union
    (hsq.prod isHPolytope_Icc.isPolyhedron) (hsq.prod isHPolytope_Icc.isPolyhedron) hf hg
    (by
      rintro ⟨x, t⟩ ⟨⟨hx, -, ht1⟩, -, ht2, -⟩
      obtain rfl : t = 1 / 2 := le_antisymm ht1 ht2
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      rw [show (2 : ℝ) * (1 / 2) + 0 = 1 by norm_num, show (2 : ℝ) * (1 / 2) + -1 = 0 by norm_num]
      exact hΦΨ x hx)
    (by
      rintro y ⟨hyA, hyB⟩
      have hy : y ∈ Φ '' (spliceSquare ×ˢ ({1} : Set ℝ)) := by
        rw [← hAB]
        exact ⟨hyA, hyB⟩
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hy
      obtain rfl : t = 1 := ht
      refine ⟨(x, 1 / 2), ⟨⟨hx, by norm_num, le_rfl⟩, hx, le_rfl, by norm_num⟩, ?_⟩
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      rw [show (2 : ℝ) * (1 / 2) + 0 = 1 by norm_num])
  have hPQ : spliceSquare ×ˢ Icc (0 : ℝ) (1 / 2) ∪ spliceSquare ×ˢ Icc (1 / 2 : ℝ) 1 =
      spliceSquare ×ˢ Icc (0 : ℝ) 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hPQ] at hΘ
  refine ⟨Θ, hΘ, fun x hx => ?_, fun x hx => ?_, fun X hX => ?_⟩
  · rw [hΘf ⟨hx, le_rfl, by norm_num⟩]
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [show (2 : ℝ) * 0 + 0 = 0 by norm_num]
  · rw [hΘg ⟨hx, by norm_num, le_rfl⟩]
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [show (2 : ℝ) * 1 + -1 = 1 by norm_num]
  · have hXs : X ×ˢ Icc (0 : ℝ) 1 = X ×ˢ Icc (0 : ℝ) (1 / 2) ∪ X ×ˢ Icc (1 / 2 : ℝ) 1 := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    conv_lhs => rw [hXs, image_union]
    rw [(hΘf.mono (prod_mono hX subset_rfl)).image_eq,
      (hΘg.mono (prod_mono hX subset_rfl)).image_eq, image_comp_prodMap_id_right,
      image_comp_prodMap_id_right, hs₀.image_eq, hs₁.image_eq]

theorem iUnion_le_zero_eq_of_nat {α : Type*} (u : ℕ → Set α) : ⋃ k ≤ 0, u k = u 0 := by
  ext x
  simp only [mem_iUnion, exists_prop, Nat.le_zero, exists_eq_left]

theorem exists_spliceCylinder_chain {G : ℕ → (ℝ × ℝ) × ℝ → E} {B : ℕ → Set E} (m : ℕ)
    (hG : ∀ k ≤ m, IsPLHomeomorphOn (G k) (spliceSquare ×ˢ Icc (0 : ℝ) 1) (B k))
    (hcap : ∀ k < m, G k '' (spliceSquare ×ˢ ({1} : Set ℝ)) =
      G (k + 1) '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (harm : ∀ k < m, ∀ i,
      G k '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
        G (k + 1) '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ)))
    (hpt : ∀ k < m, ∀ i, G k (fourSpokeModelLeaf i, 1) = G (k + 1) (fourSpokeModelLeaf i, 0))
    (hadj : ∀ k < m, B k ∩ B (k + 1) = G k '' (spliceSquare ×ˢ ({1} : Set ℝ)))
    (hfar : ∀ j k, j + 1 < k → k ≤ m → Disjoint (B j) (B k)) :
    ∃ Φ : (ℝ × ℝ) × ℝ → E,
      IsPLHomeomorphOn Φ (spliceSquare ×ˢ Icc (0 : ℝ) 1) (⋃ k ≤ m, B k) ∧
      (∀ x ∈ spliceSquare, Φ (x, 0) = G 0 (x, 0)) ∧
      Φ '' (spliceSquare ×ˢ ({1} : Set ℝ)) = G m '' (spliceSquare ×ˢ ({1} : Set ℝ)) ∧
      (∀ i, Φ '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
        G m '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ))) ∧
      (∀ i, Φ (fourSpokeModelLeaf i, 1) = G m (fourSpokeModelLeaf i, 1)) ∧
      (∀ i, Φ '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        ⋃ k ≤ m, G k '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1)) ∧
      Φ '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) =
        ⋃ k ≤ m, G k '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) := by
  induction m with
  | zero =>
    refine ⟨G 0, ?_, fun x _ => rfl, rfl, fun i => rfl, fun i => rfl, fun i => ?_, ?_⟩
    · rw [iUnion_le_zero_eq_of_nat]
      exact hG 0 le_rfl
    · rw [iUnion_le_zero_eq_of_nat (fun k => G k '' _)]
    · rw [iUnion_le_zero_eq_of_nat (fun k => G k '' _)]
  | succ m ih =>
    obtain ⟨Φ, hΦ, hΦ0, hΦtop, hΦarm, hΦpt, hΦstrip, hΦcore⟩ := ih
      (fun k hk => hG k (hk.trans (Nat.le_succ m)))
      (fun k hk => hcap k (hk.trans (Nat.lt_succ_self m)))
      (fun k hk => harm k (hk.trans (Nat.lt_succ_self m)))
      (fun k hk => hpt k (hk.trans (Nat.lt_succ_self m)))
      (fun k hk => hadj k (hk.trans (Nat.lt_succ_self m)))
      (fun j k hjk hk => hfar j k hjk (hk.trans (Nat.le_succ m)))
    have hGm := hG (m + 1) le_rfl
    obtain ⟨h, hh, hhG, hhseg, hhr⟩ := exists_spliceSquare_transition hΦ hGm
      (hΦtop.trans (hcap m (Nat.lt_succ_self m)))
      (fun i => (hΦarm i).trans (harm m (Nat.lt_succ_self m) i))
      (fun i => (hΦpt i).trans (hpt m (Nat.lt_succ_self m) i))
    have hΨ : IsPLHomeomorphOn (G (m + 1) ∘ Prod.map h id) (spliceSquare ×ˢ Icc (0 : ℝ) 1)
        (B (m + 1)) :=
      (hh.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hGm
    have hAB : (⋃ k ≤ m, B k) ∩ B (m + 1) = Φ '' (spliceSquare ×ˢ ({1} : Set ℝ)) := by
      rw [hΦtop, ← hadj m (Nat.lt_succ_self m)]
      apply Subset.antisymm
      · rintro x ⟨hx, hx'⟩
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
        rcases hk.lt_or_eq with hk | rfl
        · exact absurd hx' (disjoint_left.mp (hfar k (m + 1) (by omega) le_rfl) hxk)
        · exact ⟨hxk, hx'⟩
      · rintro x ⟨hx, hx'⟩
        exact ⟨mem_iUnion₂.mpr ⟨m, le_rfl, hx⟩, hx'⟩
    obtain ⟨Θ, hΘ, hΘ0, hΘ1, hΘimg⟩ := exists_spliceCylinder_stack hΦ hΨ
      (fun x hx => (hhG x hx).symm) hAB
    have hΘtop : EqOn Θ (G (m + 1) ∘ Prod.map h id) (spliceSquare ×ˢ ({1} : Set ℝ)) := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      obtain rfl : t = 1 := ht
      exact hΘ1 x hx
    have h0 : h 0 = 0 := eq_zero_of_image_segment_fourSpokeModelLeaf hhseg
    refine ⟨Θ, ?_, fun x hx => (hΘ0 x hx).trans (hΦ0 x hx), ?_, fun i => ?_, fun i => ?_,
      fun i => ?_, ?_⟩
    · rw [biUnion_le_succ]
      exact hΘ
    · rw [hΘtop.image_eq, image_comp_prodMap_id_left, hh.image_eq]
    · rw [(hΘtop.mono (prod_mono (segment_fourSpokeModelLeaf_subset_spliceSquare i)
        subset_rfl)).image_eq, image_comp_prodMap_id_left, hhseg i]
    · rw [hΘ1 _ (fourSpokeModelLeaf_mem_spliceSquareBoundary i).1]
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      rw [hhr i]
    · rw [hΘimg _ (segment_fourSpokeModelLeaf_subset_spliceSquare i), hΦstrip i,
        image_comp_prodMap_id_left, hhseg i,
        biUnion_le_succ (fun k => G k '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ
          Icc (0 : ℝ) 1))]
    · rw [hΘimg _ (singleton_subset_iff.mpr zero_mem_spliceSquare), hΦcore,
        image_comp_prodMap_id_left, image_singleton, h0,
        biUnion_le_succ (fun k => G k '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1))]

theorem exists_isCylindricalDiagram_spliceSquare_of_chain {G : ℕ → (ℝ × ℝ) × ℝ → E}
    {B : ℕ → Set E} (m : ℕ)
    (hG : ∀ k ≤ m + 1, IsPLHomeomorphOn (G k) (spliceSquare ×ˢ Icc (0 : ℝ) 1) (B k))
    (hcap : ∀ k ≤ m, G k '' (spliceSquare ×ˢ ({1} : Set ℝ)) =
      G (k + 1) '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (harm : ∀ k ≤ m, ∀ i,
      G k '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
        G (k + 1) '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ)))
    (hpt : ∀ k ≤ m, ∀ i, G k (fourSpokeModelLeaf i, 1) = G (k + 1) (fourSpokeModelLeaf i, 0))
    (hadj : ∀ k < m, B k ∩ B (k + 1) = G k '' (spliceSquare ×ˢ ({1} : Set ℝ)))
    (hfar : ∀ j k, j + 1 < k → k ≤ m → Disjoint (B j) (B k))
    (hlast : (⋃ k ≤ m, B k) ∩ B (m + 1) =
      G 0 '' (spliceSquare ×ˢ ({0} : Set ℝ)) ∪ G m '' (spliceSquare ×ˢ ({1} : Set ℝ)))
    (hclose : G (m + 1) '' (spliceSquare ×ˢ ({1} : Set ℝ)) =
      G 0 '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    {σ : Fin 4 → Fin 4}
    (hσ : ∀ i, G (m + 1) (fourSpokeModelLeaf (σ i), 1) = G 0 (fourSpokeModelLeaf i, 0)) :
    ∃ (φ : (ℝ × ℝ) × ℝ → E) (u : ℝ × ℝ → ℝ × ℝ),
      IsCylindricalDiagram φ spliceSquare (⋃ k ≤ m + 1, B k) ∧
      IsPLHomeomorphOn u spliceSquare spliceSquare ∧
      (∀ x ∈ spliceSquare, φ (x, 0) = φ (u x, 1)) ∧
      (∀ i, u (fourSpokeModelLeaf i) = fourSpokeModelLeaf (σ i)) ∧
      (∀ x ∈ spliceSquare, φ (x, 0) = G 0 (x, 0)) ∧
      (∀ i, φ (fourSpokeModelLeaf i, 1) = G (m + 1) (fourSpokeModelLeaf i, 1)) ∧
      φ (0, 1) = G (m + 1) (0, 1) ∧
      (∀ i, φ '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        ⋃ k ≤ m + 1, G k '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) =
        ⋃ k ≤ m + 1, G k '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) := by
  have hsq : IsPolyhedron spliceSquare := isHPolytope_spliceSquare.isPolyhedron
  obtain ⟨Φ, hΦ, hΦ0, hΦtop, hΦarm, hΦpt, hΦstrip, hΦcore⟩ := exists_spliceCylinder_chain m
    (fun k hk => hG k (hk.trans (Nat.le_succ m))) (fun k hk => hcap k hk.le)
    (fun k hk => harm k hk.le) (fun k hk => hpt k hk.le) hadj hfar
  have hGm := hG (m + 1) le_rfl
  obtain ⟨h, hh, hhG, hhseg, hhr⟩ := exists_spliceSquare_transition hΦ hGm
    (hΦtop.trans (hcap m le_rfl)) (fun i => (hΦarm i).trans (harm m le_rfl i))
    (fun i => (hΦpt i).trans (hpt m le_rfl i))
  have hΨ : IsPLHomeomorphOn (G (m + 1) ∘ Prod.map h id) (spliceSquare ×ˢ Icc (0 : ℝ) 1)
      (B (m + 1)) :=
    (hh.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hGm
  have hs₀ : IsPLHomeomorphOn (fun t : ℝ => 2 * t + 0) (Icc 0 (1 / 2)) (Icc 0 1) :=
    isPLHomeomorphOn_mul_add_Icc two_pos (by norm_num) (by norm_num)
  have hs₁ : IsPLHomeomorphOn (fun t : ℝ => 2 * t + -1) (Icc (1 / 2) 1) (Icc 0 1) :=
    isPLHomeomorphOn_mul_add_Icc two_pos (by norm_num) (by norm_num)
  have hf := (hsq.isPLHomeomorphOn_id.prodMap hs₀).trans hΦ
  have hg := (hsq.isPLHomeomorphOn_id.prodMap hs₁).trans hΨ
  have hf₀ : (Φ ∘ Prod.map id fun t : ℝ => 2 * t + 0) '' (spliceSquare ×ˢ ({0} : Set ℝ)) =
      G 0 '' (spliceSquare ×ˢ ({0} : Set ℝ)) := by
    rw [image_comp_prodMap_id_right, image_singleton, show (2 : ℝ) * 0 + 0 = 0 by norm_num]
    refine image_congr ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain rfl : t = 0 := ht
    exact hΦ0 x hx
  have hg₁ : ((G (m + 1) ∘ Prod.map h id) ∘ Prod.map id fun t : ℝ => 2 * t + -1) ''
      (spliceSquare ×ˢ ({1} : Set ℝ)) = G 0 '' (spliceSquare ×ˢ ({0} : Set ℝ)) := by
    rw [image_comp_prodMap_id_right, image_singleton, show (2 : ℝ) * 1 + -1 = 1 by norm_num,
      image_comp_prodMap_id_left, hh.image_eq, hclose]
  have hfm : (Φ ∘ Prod.map id fun t : ℝ => 2 * t + 0) '' (spliceSquare ×ˢ ({1 / 2} : Set ℝ)) =
      G m '' (spliceSquare ×ˢ ({1} : Set ℝ)) := by
    rw [image_comp_prodMap_id_right, image_singleton,
      show (2 : ℝ) * (1 / 2) + 0 = 1 by norm_num, hΦtop]
  have hfg : EqOn (Φ ∘ Prod.map id fun t : ℝ => 2 * t + 0)
      ((G (m + 1) ∘ Prod.map h id) ∘ Prod.map id fun t : ℝ => 2 * t + -1)
      (spliceSquare ×ˢ ({1 / 2} : Set ℝ)) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain rfl : t = 1 / 2 := ht
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [show (2 : ℝ) * (1 / 2) + 0 = 1 by norm_num, show (2 : ℝ) * (1 / 2) + -1 = 0 by norm_num]
    exact (hhG x hx).symm
  have hinter : (⋃ k ≤ m, B k) ∩ B (m + 1) =
      G 0 '' (spliceSquare ×ˢ ({0} : Set ℝ)) ∪ G m '' (spliceSquare ×ˢ ({1} : Set ℝ)) := hlast
  have hcyl := isCylindricalDiagram_piecewise hsq hf hg hf₀ hg₁ hfm hfg hinter
  obtain ⟨φ, hφcyl, hφf, hφg⟩ : ∃ φ : (ℝ × ℝ) × ℝ → E,
      IsCylindricalDiagram φ spliceSquare ((⋃ k ≤ m, B k) ∪ B (m + 1)) ∧
        EqOn φ (Φ ∘ Prod.map id fun t : ℝ => 2 * t + 0) (spliceSquare ×ˢ Icc (0 : ℝ) (1 / 2)) ∧
        EqOn φ ((G (m + 1) ∘ Prod.map h id) ∘ Prod.map id fun t : ℝ => 2 * t + -1)
          (spliceSquare ×ˢ Icc (1 / 2 : ℝ) 1) := by
    classical
    refine ⟨_, hcyl, piecewise_eqOn _ _ _, fun p hp => ?_⟩
    by_cases hpP : p ∈ spliceSquare ×ˢ Icc (0 : ℝ) (1 / 2)
    · rw [piecewise_eq_of_mem _ _ _ hpP]
      exact hfg ⟨hpP.1, le_antisymm hpP.2.2 hp.2.1⟩
    · exact piecewise_eq_of_notMem _ _ _ hpP
  rw [← biUnion_le_succ] at hφcyl
  obtain ⟨u, hu, hφu⟩ := hφcyl.exists_isPLHomeomorphOn_endMap hsq
  have hφ0 : ∀ x ∈ spliceSquare, φ (x, 0) = G 0 (x, 0) := by
    intro x hx
    rw [hφf ⟨hx, le_rfl, by norm_num⟩]
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [show (2 : ℝ) * 0 + 0 = 0 by norm_num]
    exact hΦ0 x hx
  have hφ1 : ∀ x ∈ spliceSquare, φ (x, 1) = G (m + 1) (h x, 1) := by
    intro x hx
    rw [hφg ⟨hx, by norm_num, le_rfl⟩]
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [show (2 : ℝ) * 1 + -1 = 1 by norm_num]
  have hstrip : ∀ X ⊆ spliceSquare, φ '' (X ×ˢ Icc (0 : ℝ) 1) =
      Φ '' (X ×ˢ Icc (0 : ℝ) 1) ∪ G (m + 1) '' ((h '' X) ×ˢ Icc (0 : ℝ) 1) := by
    intro X hX
    have hX' : X ×ˢ Icc (0 : ℝ) 1 = X ×ˢ Icc (0 : ℝ) (1 / 2) ∪ X ×ˢ Icc (1 / 2 : ℝ) 1 := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    conv_lhs => rw [hX', image_union]
    rw [(hφf.mono (prod_mono hX subset_rfl)).image_eq,
      (hφg.mono (prod_mono hX subset_rfl)).image_eq, image_comp_prodMap_id_right,
      image_comp_prodMap_id_right, hs₀.image_eq, hs₁.image_eq, image_comp_prodMap_id_left]
  refine ⟨φ, u, hφcyl, hu, hφu, fun i => ?_, hφ0, fun i => ?_, ?_, fun i => ?_, ?_⟩
  · have hri : fourSpokeModelLeaf i ∈ spliceSquare :=
      (fourSpokeModelLeaf_mem_spliceSquareBoundary i).1
    have hrσ : fourSpokeModelLeaf (σ i) ∈ spliceSquare :=
      (fourSpokeModelLeaf_mem_spliceSquareBoundary (σ i)).1
    refine hφcyl.eq_of_eq_top (hu.bijOn.mapsTo hri) hrσ ?_
    rw [← hφu _ hri, hφ0 _ hri, hφ1 _ hrσ, hhr (σ i), hσ i]
  · rw [hφ1 _ (fourSpokeModelLeaf_mem_spliceSquareBoundary i).1, hhr i]
  · rw [hφ1 _ zero_mem_spliceSquare, eq_zero_of_image_segment_fourSpokeModelLeaf hhseg]
  · rw [hstrip _ (segment_fourSpokeModelLeaf_subset_spliceSquare i), hΦstrip i, hhseg i,
      biUnion_le_succ (fun k => G k '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ
        Icc (0 : ℝ) 1))]
  · rw [hstrip _ (singleton_subset_iff.mpr zero_mem_spliceSquare), hΦcore, image_singleton,
      eq_zero_of_image_segment_fourSpokeModelLeaf hhseg,
      biUnion_le_succ (fun k => G k '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1))]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchTubeChain.lean ======
