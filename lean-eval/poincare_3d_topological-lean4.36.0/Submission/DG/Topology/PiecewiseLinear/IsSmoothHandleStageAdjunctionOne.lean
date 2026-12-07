-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/OneHandleModelAttachment.lean, DifferentialGeometry/Topology/PiecewiseLinear/SmoothDiskPairCollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/TwoHandleAlignment.lean, DifferentialGeometry/Topology/PiecewiseLinear/OneHandleAlignment.lean, DifferentialGeometry/Topology/PiecewiseLinear/IsSmoothHandleStageAdjunctionOne.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.TwoHandleModelAttachment
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Submission.DG.Topology.Manifold.Boundary.DefiningCollar
import Submission.DG.Topology.Manifold.BoundaryCollar.Diffeomorph
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Topology.PiecewiseLinear.CylinderSideExtension
import Submission.DG.Topology.PiecewiseLinear.PrismAnnulusChart
import Submission.DG.Topology.PiecewiseLinear.CylinderEndExtension
import Submission.DG.Topology.Embedding.Diffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/OneHandleModelAttachment.lean ======
section


open Set Complex Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

def oneHandleCollar (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | ‖p.1‖ < 3 / 2 ∧ ((-1 - a < p.2 ∧ p.2 ≤ -1) ∨ (1 ≤ p.2 ∧ p.2 < 1 + a))}

def oneHandleInterior (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | (‖p.1‖ < 1 ∧ |p.2| < 1 + a) ∨ (‖p.1‖ < 3 / 2 ∧ 1 < |p.2| ∧ |p.2| < 1 + a)}

noncomputable def oneHandleCornerDomain (a : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-(3 / 4)) (a / 2) ×ˢ Ioo (-(1 / 4)) (1 / 4)

noncomputable def oneHandleBottomL (q : ℝ × ℝ) : ℝ × ℝ := ((-1 - q.2) / 2, (1 - q.1) / 2)

def oneHandleBottomLinv (q : ℝ × ℝ) : ℝ × ℝ := (1 - 2 * q.2, -1 - 2 * q.1)

noncomputable def oneHandleTopL (q : ℝ × ℝ) : ℝ × ℝ := ((q.2 - 1) / 2, (1 - q.1) / 2)

def oneHandleTopLinv (q : ℝ × ℝ) : ℝ × ℝ := (1 - 2 * q.2, 1 + 2 * q.1)

noncomputable def oneHandleRimIndex (p : EuclideanSpace ℝ (Fin 2) × ℝ) : Fin 3 :=
  if p.2 < 0 then 1 else 2

noncomputable def oneHandleChartSource (a : ℝ) : Fin 3 → Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  ![oneHandleInterior a, cornerModelSource oneHandleBottomL (oneHandleCornerDomain a),
    cornerModelSource oneHandleTopL (oneHandleCornerDomain a)]

noncomputable def oneHandleChartTarget (a : ℝ) : Fin 3 → Set (EuclideanHalfSpace 3) :=
  ![slabChartTarget 1 2 (oneHandleInterior a), cornerModelTarget (oneHandleCornerDomain a),
    cornerModelTarget (oneHandleCornerDomain a)]

noncomputable def oneHandleChartVec :
    Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![slabChartVec 1 2, cornerModelVec oneHandleBottomL, cornerModelVec oneHandleTopL]

noncomputable def oneHandleChartInv :
    Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![slabChartInv 1 2, cornerModelInv oneHandleBottomLinv, cornerModelInv oneHandleTopLinv]

theorem contDiff_oneHandleBottomL : ContDiff ℝ ∞ oneHandleBottomL :=
  ((contDiff_const.sub contDiff_snd).div_const 2).prodMk
    ((contDiff_const.sub contDiff_fst).div_const 2)

theorem contDiff_oneHandleBottomLinv : ContDiff ℝ ∞ oneHandleBottomLinv :=
  (contDiff_const.sub (contDiff_const.mul contDiff_snd)).prodMk
    (contDiff_const.sub (contDiff_const.mul contDiff_fst))

theorem contDiff_oneHandleTopL : ContDiff ℝ ∞ oneHandleTopL :=
  ((contDiff_snd.sub contDiff_const).div_const 2).prodMk
    ((contDiff_const.sub contDiff_fst).div_const 2)

theorem contDiff_oneHandleTopLinv : ContDiff ℝ ∞ oneHandleTopLinv :=
  (contDiff_const.sub (contDiff_const.mul contDiff_snd)).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_fst))

theorem oneHandleBottomL_Linv (q : ℝ × ℝ) : oneHandleBottomL (oneHandleBottomLinv q) = q := by
  simp only [oneHandleBottomL, oneHandleBottomLinv]
  ext <;> ring

theorem oneHandleBottomLinv_L (q : ℝ × ℝ) : oneHandleBottomLinv (oneHandleBottomL q) = q := by
  simp only [oneHandleBottomL, oneHandleBottomLinv]
  ext <;> ring

theorem oneHandleTopL_Linv (q : ℝ × ℝ) : oneHandleTopL (oneHandleTopLinv q) = q := by
  simp only [oneHandleTopL, oneHandleTopLinv]
  ext <;> ring

theorem oneHandleTopLinv_L (q : ℝ × ℝ) : oneHandleTopLinv (oneHandleTopL q) = q := by
  simp only [oneHandleTopL, oneHandleTopLinv]
  ext <;> ring

theorem oneHandleCornerDomain_norm_lt {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ q ∈ oneHandleCornerDomain a, ‖((q.1 : ℂ) + q.2 * I)‖ < 1 := by
  rintro q ⟨⟨h1, h2⟩, h3, h4⟩
  apply norm_ofReal_add_mul_I_lt_one
  have e1 : |q.1| < 3 / 4 := abs_lt.mpr ⟨h1, by linarith⟩
  have e2 : |q.2| < 1 / 4 := abs_lt.mpr ⟨h3, h4⟩
  linarith

theorem oneHandleCornerDomain_bottom_pos (a : ℝ) :
    ∀ q ∈ oneHandleCornerDomain a, 0 < (oneHandleBottomLinv q).1 := by
  rintro q ⟨-, -, h4⟩
  change 0 < 1 - 2 * q.2
  linarith

theorem oneHandleCornerDomain_top_pos (a : ℝ) :
    ∀ q ∈ oneHandleCornerDomain a, 0 < (oneHandleTopLinv q).1 := by
  rintro q ⟨-, -, h4⟩
  change 0 < 1 - 2 * q.2
  linarith

theorem isOpen_oneHandleCornerDomain (a : ℝ) : IsOpen (oneHandleCornerDomain a) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem oneHandleInterior_mem_iff {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ p ∈ oneHandleInterior a, (p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a ↔
      0 ≤ 1 * p.2 + 2) := by
  intro p hp
  constructor
  · intro _
    rcases hp with ⟨-, h2⟩ | ⟨-, -, h3⟩
    · linarith [(abs_lt.mp h2).1]
    · linarith [(abs_lt.mp h3).1]
  · intro _
    rw [mem_union, mem_closedBall_zero_prod_iff]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
      by_cases hs : |p.2| ≤ 1
      · exact Or.inl ⟨h1.le, hs⟩
      · right
        refine ⟨by linarith, ?_⟩
        rcases lt_abs.mp (not_le.mp hs) with h | h
        · exact Or.inr ⟨h.le, h2b⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
    · obtain ⟨h3a, h3b⟩ := abs_lt.mp h3
      right
      refine ⟨h1, ?_⟩
      rcases lt_abs.mp h2 with h | h
      · exact Or.inr ⟨h.le, h3b⟩
      · exact Or.inl ⟨by linarith, by linarith⟩

theorem oneHandleBottom_mem_iff {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ p ∈ cornerModelSource oneHandleBottomL (oneHandleCornerDomain a),
      (p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a ↔
        ((oneHandleBottomL (‖p.1‖, p.2)).1 : ℂ) + (oneHandleBottomL (‖p.1‖, p.2)).2 * I ∈
          concaveQuadrant) := by
  rintro p ⟨-, ⟨h1, h2⟩, h3, h4⟩
  simp only [oneHandleBottomL] at h1 h2 h3 h4
  rw [ofReal_add_mul_I_mem_concaveQuadrant_iff, mem_union, mem_closedBall_zero_prod_iff]
  simp only [oneHandleBottomL]
  constructor
  · rintro (⟨h5, -⟩ | ⟨-, ⟨-, h5⟩ | ⟨h5, -⟩⟩)
    · right
      linarith
    · left
      linarith
    · exfalso
      linarith
  · rintro (h5 | h5)
    · exact Or.inr ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
    · by_cases hs : -1 ≤ p.2
      · exact Or.inl ⟨by linarith, abs_le.mpr ⟨hs, by linarith⟩⟩
      · exact Or.inr ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩

theorem oneHandleTop_mem_iff {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ p ∈ cornerModelSource oneHandleTopL (oneHandleCornerDomain a),
      (p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a ↔
        ((oneHandleTopL (‖p.1‖, p.2)).1 : ℂ) + (oneHandleTopL (‖p.1‖, p.2)).2 * I ∈
          concaveQuadrant) := by
  rintro p ⟨-, ⟨h1, h2⟩, h3, h4⟩
  simp only [oneHandleTopL] at h1 h2 h3 h4
  rw [ofReal_add_mul_I_mem_concaveQuadrant_iff, mem_union, mem_closedBall_zero_prod_iff]
  simp only [oneHandleTopL]
  constructor
  · rintro (⟨h5, -⟩ | ⟨-, ⟨-, h5⟩ | ⟨h5, -⟩⟩)
    · right
      linarith
    · exfalso
      linarith
    · left
      linarith
  · rintro (h5 | h5)
    · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
    · by_cases hs : p.2 ≤ 1
      · exact Or.inl ⟨by linarith, abs_le.mpr ⟨by linarith, hs⟩⟩
      · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

theorem isOpen_oneHandleChartSource (a : ℝ) (j : Fin 3) : IsOpen (oneHandleChartSource a j) := by
  have hn : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) :=
    continuous_norm.comp continuous_fst
  have hs : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => |p.2|) :=
    continuous_abs.comp continuous_snd
  fin_cases j
  · exact ((isOpen_lt hn (continuous_const (y := (1 : ℝ)))).inter
        (isOpen_lt hs (continuous_const (y := 1 + a)))).union
      ((isOpen_lt hn (continuous_const (y := (3 / 2 : ℝ)))).inter
        ((isOpen_lt (continuous_const (y := (1 : ℝ))) hs).inter
          (isOpen_lt hs (continuous_const (y := 1 + a)))))
  · exact isOpen_cornerModelSource contDiff_oneHandleBottomL.continuous
      (isOpen_oneHandleCornerDomain a)
  · exact isOpen_cornerModelSource contDiff_oneHandleTopL.continuous
      (isOpen_oneHandleCornerDomain a)

theorem isOpen_oneHandleChartTarget (a : ℝ) (j : Fin 3) : IsOpen (oneHandleChartTarget a j) := by
  fin_cases j
  · exact isOpen_slabChartTarget 1 2 (isOpen_oneHandleChartSource a 0)
  · exact isOpen_cornerModelTarget (isOpen_oneHandleCornerDomain a)
  · exact isOpen_cornerModelTarget (isOpen_oneHandleCornerDomain a)

theorem oneHandleChart_mem {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ∀ p ∈ oneHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a →
      0 ≤ oneHandleChartVec j p 0 ∧
        toHalfSpace (oneHandleChartVec j p) ∈ oneHandleChartTarget a j := by
  fin_cases j
  · exact slabChart_mem (by norm_num) (oneHandleInterior_mem_iff ha2)
  · exact cornerModel_mem (oneHandleCornerDomain_norm_lt ha2) (oneHandleBottom_mem_iff ha2)
  · exact cornerModel_mem (oneHandleCornerDomain_norm_lt ha2) (oneHandleTop_mem_iff ha2)

theorem oneHandleChart_inv_mem {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ∀ y ∈ oneHandleChartTarget a j, oneHandleChartInv j y.val ∈ oneHandleChartSource a j ∧
      oneHandleChartInv j y.val ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a := by
  fin_cases j
  · exact slabChart_inv_mem (by norm_num) (oneHandleInterior_mem_iff ha2)
  · exact cornerModel_inv_mem oneHandleBottomL_Linv (oneHandleCornerDomain_bottom_pos a)
      (oneHandleBottom_mem_iff ha2)
  · exact cornerModel_inv_mem oneHandleTopL_Linv (oneHandleCornerDomain_top_pos a)
      (oneHandleTop_mem_iff ha2)

theorem oneHandleChart_left {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ∀ p ∈ oneHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a →
      oneHandleChartInv j (oneHandleChartVec j p) = p := by
  fin_cases j
  · exact fun p _ _ => slabChartInv_vec (by norm_num) 2 p
  · exact cornerModel_left oneHandleBottomLinv_L (oneHandleCornerDomain_norm_lt ha2)
      (oneHandleBottom_mem_iff ha2)
  · exact cornerModel_left oneHandleTopLinv_L (oneHandleCornerDomain_norm_lt ha2)
      (oneHandleTop_mem_iff ha2)

theorem oneHandleChart_right (a : ℝ) (j : Fin 3) :
    ∀ y ∈ oneHandleChartTarget a j, oneHandleChartVec j (oneHandleChartInv j y.val) = y.val := by
  fin_cases j
  · exact fun y _ => slabChartVec_inv (by norm_num) 2 y.val
  · exact cornerModel_right oneHandleBottomL_Linv (oneHandleCornerDomain_bottom_pos a)
  · exact cornerModel_right oneHandleTopL_Linv (oneHandleCornerDomain_top_pos a)

theorem continuousOn_oneHandleChartVec {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ContinuousOn (oneHandleChartVec j)
      (oneHandleChartSource a j ∩ (Metric.closedBall 0 1 ∪ oneHandleCollar a)) := by
  fin_cases j
  · exact (contDiff_slabChartVec 1 2).continuous.continuousOn
  · exact continuousOn_cornerModelVec contDiff_oneHandleBottomL.continuous
      (oneHandleBottom_mem_iff ha2)
  · exact continuousOn_cornerModelVec contDiff_oneHandleTopL.continuous
      (oneHandleTop_mem_iff ha2)

theorem continuousOn_oneHandleChartInv (a : ℝ) (j : Fin 3) :
    ContinuousOn (fun y : EuclideanHalfSpace 3 => oneHandleChartInv j y.val)
      (oneHandleChartTarget a j) := by
  fin_cases j
  · exact ((contDiff_slabChartInv 1 2).continuous.comp continuous_subtype_val).continuousOn
  · exact continuousOn_cornerModelInv contDiff_oneHandleBottomLinv.continuous _
  · exact continuousOn_cornerModelInv contDiff_oneHandleTopLinv.continuous _

theorem mem_twoHandleRim_of_eq_oneHandleBottomLinv {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : (‖p.1‖, p.2) = oneHandleBottomLinv 0) : p ∈ twoHandleRim := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [oneHandleBottomLinv, Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine ⟨by linarith, ?_⟩
  rw [h2]
  norm_num

theorem mem_twoHandleRim_of_eq_oneHandleTopLinv {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : (‖p.1‖, p.2) = oneHandleTopLinv 0) : p ∈ twoHandleRim := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [oneHandleTopLinv, Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine ⟨by linarith, ?_⟩
  rw [h2]
  norm_num

theorem contMDiffAt_oneHandleChartInv (a : ℝ) (j : Fin 3) :
    ∀ y ∈ oneHandleChartTarget a j, oneHandleChartInv j y.val ∉ twoHandleRim →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        (fun y : EuclideanHalfSpace 3 => oneHandleChartInv j y.val) y := by
  fin_cases j
  · exact fun y _ _ => contMDiffAt_slabChartInv 1 2 y
  · intro y hy hne
    exact contMDiffAt_cornerModelInv contDiff_oneHandleBottomLinv
      (oneHandleCornerDomain_bottom_pos a) y hy
      fun h => hne (mem_twoHandleRim_of_eq_oneHandleBottomLinv h)
  · intro y hy hne
    exact contMDiffAt_cornerModelInv contDiff_oneHandleTopLinv
      (oneHandleCornerDomain_top_pos a) y hy
      fun h => hne (mem_twoHandleRim_of_eq_oneHandleTopLinv h)

theorem contDiffAt_oneHandleChartVec {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ∀ p ∈ oneHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ oneHandleCollar a →
      p ∉ twoHandleRim → ContDiffAt ℝ ∞ (oneHandleChartVec j) p := by
  fin_cases j
  · exact fun p _ _ _ => (contDiff_slabChartVec 1 2).contDiffAt
  · intro p hp hW hne
    exact contDiffAt_cornerModelVec contDiff_oneHandleBottomL oneHandleBottomLinv_L
      (oneHandleBottom_mem_iff ha2) p hp hW
      fun h => hne (mem_twoHandleRim_of_eq_oneHandleBottomLinv h)
  · intro p hp hW hne
    exact contDiffAt_cornerModelVec contDiff_oneHandleTopL oneHandleTopLinv_L
      (oneHandleTop_mem_iff ha2) p hp hW
      fun h => hne (mem_twoHandleRim_of_eq_oneHandleTopLinv h)

theorem oneHandleChart_rim (a : ℝ) (j : Fin 3) :
    ∀ p ∈ oneHandleChartSource a j, p ∈ twoHandleRim → j = oneHandleRimIndex p := by
  fin_cases j
  · rintro p (⟨h1, -⟩ | ⟨-, h2, -⟩) ⟨h3, h4⟩
    · rw [h3] at h1
      norm_num at h1
    · rw [h4] at h2
      norm_num at h2
  · rintro p ⟨-, ⟨h1, -⟩, -⟩ ⟨-, h4⟩
    simp only [oneHandleBottomL] at h1
    have hs : p.2 < 0 := by
      rcases (abs_eq zero_le_one).mp h4 with h | h <;> linarith
    exact (ite_eq_left hs).symm
  · rintro p ⟨-, ⟨h1, -⟩, -⟩ ⟨-, h4⟩
    simp only [oneHandleTopL] at h1
    have hs : ¬ p.2 < 0 := by
      rcases (abs_eq zero_le_one).mp h4 with h | h <;> intro hlt <;> linarith
    exact (ite_eq_right hs).symm

theorem oneHandleChart_cover {a : ℝ} (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ Metric.closedBall 0 1) : ∃ j, p ∈ oneHandleChartSource a j := by
  obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hp
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  by_cases hw1 : ‖p.1‖ < 1
  · exact ⟨0, Or.inl ⟨hw1, by linarith⟩⟩
  have hw2 : ‖p.1‖ = 1 := le_antisymm hw (not_lt.mp hw1)
  have hne : p.1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw2
    norm_num at hw2
  by_cases hs3 : p.2 < 1 / 2
  · refine ⟨1, hne, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [oneHandleBottomL, hw2] <;> linarith
  · refine ⟨2, hne, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [oneHandleTopL, hw2] <;> linarith

theorem oneHandleChart_zero_coord_eq_zero_iff {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 3) :
    ∀ p ∈ oneHandleChartSource a j, p ∈ Metric.closedBall 0 1 →
      (oneHandleChartVec j p 0 = 0 ↔ ‖p.1‖ = 1) := by
  fin_cases j
  · rintro p (⟨h1, h2⟩ | ⟨-, h2, -⟩) hp
    · change 1 * p.2 + 2 = 0 ↔ _
      constructor
      · intro h
        exfalso
        have := (abs_le.mp (mem_closedBall_zero_prod_iff.mp hp).2).1
        linarith
      · intro h
        rw [h] at h1
        norm_num at h1
    · have := (mem_closedBall_zero_prod_iff.mp hp).2
      exfalso
      linarith
  · intro p hp hpb
    have hQ := (oneHandleBottom_mem_iff ha2 p hp).mp (Or.inl hpb)
    obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hpb
    obtain ⟨hs1, -⟩ := abs_le.mp hs
    change cornerChartVec (oneHandleBottomL (‖p.1‖, p.2)).1 (oneHandleBottomL (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1) 0 = 0 ↔ _
    rw [cornerChartVec_zero_coord_eq_zero_iff hQ]
    simp only [oneHandleBottomL]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
    · intro h
      exact Or.inr ⟨by linarith, by linarith⟩
  · intro p hp hpb
    have hQ := (oneHandleTop_mem_iff ha2 p hp).mp (Or.inl hpb)
    obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hpb
    obtain ⟨-, hs2⟩ := abs_le.mp hs
    change cornerChartVec (oneHandleTopL (‖p.1‖, p.2)).1 (oneHandleTopL (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1) 0 = 0 ↔ _
    rw [cornerChartVec_zero_coord_eq_zero_iff hQ]
    simp only [oneHandleTopL]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
    · intro h
      exact Or.inr ⟨by linarith, by linarith⟩

theorem isSmoothHandleStage_adjunction_of_oneHandleCollar
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    {A P : Type} [TopologicalSpace A] [TopologicalSpace P] [CompactSpace A] [CompactSpace P]
    [T2Space P] {i : A → P} (hi : IsClosedEmbedding i) {ψ : A → M} (hψ : IsClosedEmbedding ψ)
    {Ext : P → EuclideanSpace ℝ (Fin 2) × ℝ} (hExt : IsClosedEmbedding Ext)
    (hExtr : range Ext = Metric.closedBall 0 1) (hExti : ∀ b, |(Ext b).2| = 1 ↔ b ∈ range i)
    {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) {V : Set M} (hV : IsOpen V)
    {θ : M → EuclideanSpace ℝ (Fin 2) × ℝ} {Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M}
    (hθV : MapsTo θ V (oneHandleCollar a)) (hΘO : MapsTo Θ (oneHandleCollar a) V)
    (hΘθ : ∀ m ∈ V, Θ (θ m) = m) (hθΘ : ∀ p ∈ oneHandleCollar a, θ (Θ p) = p)
    (hΘi : ∀ z, Θ (Ext (i z)) = ψ z)
    (hθs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ θ V)
    (hΘs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ (oneHandleCollar a)) :
    IsSmoothHandleStage (AdjunctionSpace i ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ range ψ) ∪
        adjunctionCell i ψ '' {b | ‖(Ext b).1‖ = 1}) := by
  have hExtball : ∀ b, Ext b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 :=
    fun b => hExtr ▸ mem_range_self b
  have hWeq : range Ext ∪ oneHandleCollar a = Metric.closedBall 0 1 ∪ oneHandleCollar a := by
    rw [hExtr]
  refine isSmoothHandleStage_adjunction_of_modelCharts hi hψ hExt ?_ ?_ ?_ hV hθV hΘO hΘθ hθΘ
    hΘi hθs hΘs (oneHandleChartSource a) (isOpen_oneHandleChartSource a)
    (oneHandleChartTarget a) (isOpen_oneHandleChartTarget a) oneHandleChartVec oneHandleChartInv
    ?_ ?_ ?_ (oneHandleChart_right a) ?_ (continuousOn_oneHandleChartInv a) (Rim := twoHandleRim)
    ?_ (contMDiffAt_oneHandleChartInv a) ?_ oneHandleRimIndex (oneHandleChart_rim a) ?_ ?_
  · rintro p ⟨-, hp⟩ ⟨b, rfl⟩
    have h1 := (abs_le.mp (mem_closedBall_zero_prod_iff.mp (hExtball b)).2)
    have h2 : |(Ext b).2| = 1 := by
      rcases hp with ⟨-, h⟩ | ⟨h, -⟩
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    obtain ⟨z, rfl⟩ := (hExti b).mp h2
    exact ⟨z, rfl⟩
  · intro z
    have h1 : |(Ext (i z)).2| = 1 := (hExti _).mpr ⟨z, rfl⟩
    have h2 := (mem_closedBall_zero_prod_iff.mp (hExtball (i z))).1
    refine ⟨by linarith, ?_⟩
    rcases (abs_eq zero_le_one).mp h1 with h | h
    · exact Or.inr ⟨h.ge, by linarith⟩
    · exact Or.inl ⟨by linarith, h.le⟩
  · rw [hExtr]
    rintro p ⟨hpc, hpb⟩
    have hn : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) :=
      continuous_norm.comp continuous_fst
    have hcl : IsClosed {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ ≤ 3 / 2 ∧
        ((-1 - a ≤ p.2 ∧ p.2 ≤ -1) ∨ (1 ≤ p.2 ∧ p.2 ≤ 1 + a))} :=
      (isClosed_le hn continuous_const).inter
        (((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)).union
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le continuous_snd continuous_const)))
    have hsub : closure (oneHandleCollar a) ⊆ {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        ‖p.1‖ ≤ 3 / 2 ∧ ((-1 - a ≤ p.2 ∧ p.2 ≤ -1) ∨ (1 ≤ p.2 ∧ p.2 ≤ 1 + a))} := by
      refine closure_minimal (fun q hq => ⟨hq.1.le, ?_⟩) hcl
      rcases hq.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.le, h2⟩
      · exact Or.inr ⟨h1, h2.le⟩
    obtain ⟨-, h1⟩ := hsub hpc
    obtain ⟨h3, h4⟩ := mem_closedBall_zero_prod_iff.mp hpb
    obtain ⟨h4a, h4b⟩ := abs_le.mp h4
    refine ⟨by linarith, ?_⟩
    rcases h1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl ⟨by linarith, h⟩
    · exact Or.inr ⟨h, by linarith⟩
  · rw [hWeq]
    exact oneHandleChart_mem ha2
  · rw [hWeq]
    exact oneHandleChart_inv_mem ha2
  · rw [hWeq]
    exact oneHandleChart_left ha2
  · rw [hWeq]
    exact continuousOn_oneHandleChartVec ha2
  · rw [hExtr]
    intro p hp
    exact mem_closedBall_zero_prod_iff.mpr ⟨hp.1.le, hp.2.le⟩
  · rw [hWeq]
    exact contDiffAt_oneHandleChartVec ha2
  · intro b
    exact oneHandleChart_cover ha (hExtball b)
  · intro j b hj
    exact oneHandleChart_zero_coord_eq_zero_iff ha2 j (Ext b) hj (hExtball b)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/OneHandleModelAttachment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SmoothDiskPairCollar.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

theorem exists_diffeomorph_boundary_of_isSmoothEmbedding_plane
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (f : EuclideanSpace ℝ (Fin 2) → M)
    (hf : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f) (hfbd : range f ⊆ (𝓡∂ 3).boundary M) :
    ∃ (fB : EuclideanSpace ℝ (Fin 2) → BoundaryManifold (𝓡∂ 3) M)
      (g : BoundaryManifold (𝓡∂ 3) M → EuclideanSpace ℝ (Fin 2))
      (Vb : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ 3) M)),
      (∀ w, (fB w : M) = f w) ∧ (Vb : Set (BoundaryManifold (𝓡∂ 3) M)) = range fB ∧
      (∀ w, g (fB w) = w) ∧
      ContMDiff (𝓡 2) (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ fB ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsOpen S → IsOpen (fB '' S)) ∧
      ∀ b ∈ Vb, ContMDiffAt (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡 2) ∞ g b := by
  classical
  let B := BoundaryManifold (𝓡∂ 3) M
  let fB : EuclideanSpace ℝ (Fin 2) → B := fun x => ⟨f x, hfbd ⟨x, rfl⟩⟩
  have hfBs : ContMDiff (𝓡 2) (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ fB :=
    (DifferentialGeometry.Manifold.Boundary.contMDiff_boundary_iff le_rfl).mpr hf.contMDiff
  have hfBinj : Function.Injective fB := fun x y h =>
    hf.isEmbedding.injective (congrArg Subtype.val h)
  have hincl : ContMDiff (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡∂ 3) ∞
      (boundaryInclusion (𝓡∂ 3) M) := boundaryInclusion_contMDiff
  have hmf : ∀ x, Function.Injective (mfderiv (𝓡 2)
      (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) fB x) := by
    intro x v w hvw
    have h1 := DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
      (𝓡 2) (𝓡∂ 3) f x (hf.isImmersion.isImmersionAt x)
    have hcomp : mfderiv (𝓡 2) (𝓡∂ 3) (boundaryInclusion (𝓡∂ 3) M ∘ fB) x =
        (mfderiv (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) (𝓡∂ 3)
          (boundaryInclusion (𝓡∂ 3) M) (fB x)).comp
          (mfderiv (𝓡 2) (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) fB x) :=
      mfderiv_comp x ((hincl (fB x)).mdifferentiableAt (by simp))
        ((hfBs x).mdifferentiableAt (by simp))
    change Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) (boundaryInclusion (𝓡∂ 3) M ∘ fB) x) at h1
    rw [hcomp, ContinuousLinearMap.coe_comp] at h1
    exact h1.of_comp hvw
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ (HasSmoothBoundary.boundaryE (I := 𝓡∂ 3)) := by
    have h := HasSmoothBoundary.finrank_boundaryE_succ (I := 𝓡∂ 3)
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h ⊢
    omega
  obtain ⟨Vb, Φ, hVb, hΦ, -⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_onto_range_of_injective_immersion
      fB hfBs hfBinj hmf hdim
  let g : B → EuclideanSpace ℝ (Fin 2) := fun b => if h : b ∈ Vb then Φ.symm ⟨b, h⟩ else 0
  have hfBV : ∀ x, fB x ∈ Vb := fun x => by
    rw [← SetLike.mem_coe, hVb]
    exact ⟨x, rfl⟩
  refine ⟨fB, g, Vb, fun w => rfl, hVb, fun x => ?_, hfBs, fun S hS => ?_, fun b hb => ?_⟩
  · have hΦx : Φ x = ⟨fB x, hfBV x⟩ := Subtype.ext (hΦ x)
    simp only [g, dite_eq_left (hfBV x), ← hΦx, Diffeomorph.symm_apply_apply]
  · have heq : fB '' S = Subtype.val '' (Φ '' S) := by
      ext b
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Φ x, ⟨x, hx, rfl⟩, hΦ x⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (hΦ x).symm⟩
    rw [heq]
    exact Vb.isOpen.isOpenMap_subtype_val _ (Φ.toHomeomorph.isOpenMap _ hS)
  · have hres : (fun x : Vb => g x) = Φ.symm := by
      funext x
      simp only [g, dite_eq_left x.2]
    have h := Φ.symm.contMDiff ⟨b, hb⟩
    rw [← hres] at h
    exact contMDiffAt_subtype_iff.mp h

theorem exists_oneHandleCollar_of_isSmoothEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (F : Fin 2 → EuclideanSpace ℝ (Fin 2) → M)
    (hF : ∀ j, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (F j))
    (hFbd : ∀ j, range (F j) ⊆ (𝓡∂ 3).boundary M)
    (hdisj : Disjoint (range (F 0)) (range (F 1))) :
    ∃ (a : ℝ) (V : Set M) (θ : M → EuclideanSpace ℝ (Fin 2) × ℝ)
      (Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M),
      0 < a ∧ a ≤ 1 / 2 ∧ IsOpen V ∧ MapsTo θ V (oneHandleCollar a) ∧
      MapsTo Θ (oneHandleCollar a) V ∧ (∀ m ∈ V, Θ (θ m) = m) ∧
      (∀ p ∈ oneHandleCollar a, θ (Θ p) = p) ∧
      (∀ w, Θ (w, -1) = F 0 w) ∧ (∀ w, Θ (w, 1) = F 1 w) ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ θ V ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ (oneHandleCollar a) := by
  classical
  obtain ⟨r, -, -, -, a₀, ha₀, c, hc, hcs, hc0, -, -, Y, -, dc, hdc⟩ :=
    DifferentialGeometry.Manifold.Boundary.exists_definingFunction_sublevel_collar
      (n := 2) (M := M)
  let _ : Fact ((0 : ℝ) < a₀) := ⟨ha₀⟩
  let B := BoundaryManifold (𝓡∂ 3) M
  obtain ⟨f₀, g₀, W₀, hf₀, hW₀, hg₀, hf₀s, hf₀o, hg₀s⟩ :=
    exists_diffeomorph_boundary_of_isSmoothEmbedding_plane (F 0) (hF 0) (hFbd 0)
  obtain ⟨f₁, g₁, W₁, hf₁, hW₁, hg₁, hf₁s, hf₁o, hg₁s⟩ :=
    exists_diffeomorph_boundary_of_isSmoothEmbedding_plane (F 1) (hF 1) (hFbd 1)
  have hf₀W : ∀ w, f₀ w ∈ W₀ := fun w => by
    rw [← SetLike.mem_coe, hW₀]
    exact ⟨w, rfl⟩
  have hf₁W : ∀ w, f₁ w ∈ W₁ := fun w => by
    rw [← SetLike.mem_coe, hW₁]
    exact ⟨w, rfl⟩
  have hf₁W₀ : ∀ w, f₁ w ∉ W₀ := by
    intro w hw
    rw [← SetLike.mem_coe, hW₀] at hw
    obtain ⟨v, hv⟩ := hw
    have h1 : (f₀ v : M) = (f₁ w : M) := congrArg Subtype.val hv
    rw [hf₀, hf₁] at h1
    exact hdisj.ne_of_mem ⟨v, rfl⟩ ⟨w, rfl⟩ h1
  let a : ℝ := min a₀ (1 / 2)
  have ha : 0 < a := lt_min ha₀ (by norm_num)
  have haa : a ≤ a₀ := min_le_left _ _
  have ha2 : a ≤ 1 / 2 := min_le_right _ _
  let G : B × Icc (0 : ℝ) a₀ → EuclideanSpace ℝ (Fin 2) × ℝ := fun q =>
    if q.1 ∈ W₀ then (g₀ q.1, -1 - (q.2 : ℝ)) else (g₁ q.1, 1 + (q.2 : ℝ))
  have hGs : ∀ q : B × Icc (0 : ℝ) a₀, q.1 ∈ W₀ ∨ q.1 ∈ W₁ →
      ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ G q := by
    intro q hq
    have ht : ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
        (fun q : B × Icc (0 : ℝ) a₀ => (q.2 : ℝ)) q :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt
    rcases hq with hq | hq
    · have h1 : ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
          (fun q : B × Icc (0 : ℝ) a₀ => (g₀ q.1, -1 - (q.2 : ℝ))) q :=
        ((hg₀s q.1 hq).comp q contMDiffAt_fst).prodMk_space (contMDiffAt_const.sub ht)
      apply h1.congr_of_eventuallyEq
      have hn : {q : B × Icc (0 : ℝ) a₀ | q.1 ∈ W₀} ∈ 𝓝 q :=
        (W₀.isOpen.preimage continuous_fst).mem_nhds hq
      filter_upwards [hn] with q' hq'
      simp only [G, ite_eq_left (show q'.1 ∈ W₀ from hq')]
    · have hq0 : q.1 ∉ W₀ := by
        rw [← SetLike.mem_coe, hW₁] at hq
        obtain ⟨w, hw⟩ := hq
        rw [← hw]
        exact hf₁W₀ w
      have h1 : ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
          (fun q : B × Icc (0 : ℝ) a₀ => (g₁ q.1, 1 + (q.2 : ℝ))) q :=
        ((hg₁s q.1 hq).comp q contMDiffAt_fst).prodMk_space (contMDiffAt_const.add ht)
      apply h1.congr_of_eventuallyEq
      have hn : {q : B × Icc (0 : ℝ) a₀ | q.1 ∈ W₁} ∈ 𝓝 q :=
        (W₁.isOpen.preimage continuous_fst).mem_nhds hq
      filter_upwards [hn] with q' hq'
      have hq'0 : q'.1 ∉ W₀ := by
        have hq'' : q'.1 ∈ (W₁ : Set B) := hq'
        rw [hW₁] at hq''
        obtain ⟨w, hw⟩ := hq''
        rw [← hw]
        exact hf₁W₀ w
      simp only [G, ite_eq_right hq'0]
  let θ : M → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun m => if h : m ∈ Y then G (dc.symm ⟨m, h⟩).val else 0
  let Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M := fun p =>
    if p.2 < 0 then c (f₀ p.1, projIcc 0 a₀ ha₀.le (-1 - p.2))
    else c (f₁ p.1, projIcc 0 a₀ ha₀.le (p.2 - 1))
  let D : Set B := f₀ '' Metric.ball 0 (3 / 2) ∪ f₁ '' Metric.ball 0 (3 / 2)
  let V : Set M := c '' {q | q.1 ∈ D ∧ (q.2 : ℝ) < a}
  have hcU : ∀ q : B × Icc (0 : ℝ) a₀, ∀ hq : (q.2 : ℝ) < a₀,
      ∃ hY : c q ∈ Y, dc.symm ⟨c q, hY⟩ = ⟨q, hq⟩ := by
    intro q hq
    have h := hdc ⟨q, hq⟩
    refine ⟨h ▸ (dc ⟨q, hq⟩).2, ?_⟩
    have he : (⟨c q, h ▸ (dc ⟨q, hq⟩).2⟩ : Y) = dc ⟨q, hq⟩ := Subtype.ext h.symm
    rw [he, Diffeomorph.symm_apply_apply]
  have hθc : ∀ q : B × Icc (0 : ℝ) a₀, (q.2 : ℝ) < a₀ → θ (c q) = G q := by
    intro q hq
    obtain ⟨hY, hsymm⟩ := hcU q hq
    simp only [θ, dite_eq_left hY, hsymm]
  have hG0 : ∀ w (t : Icc (0 : ℝ) a₀), G (f₀ w, t) = (w, -1 - (t : ℝ)) := by
    intro w t
    simp only [G, ite_eq_left (hf₀W w), hg₀]
  have hG1 : ∀ w (t : Icc (0 : ℝ) a₀), G (f₁ w, t) = (w, 1 + (t : ℝ)) := by
    intro w t
    simp only [G, ite_eq_right (hf₁W₀ w), hg₁]
  have hΘ0 : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, p.2 < 0 →
      Θ p = c (f₀ p.1, projIcc 0 a₀ ha₀.le (-1 - p.2)) := fun p hp => ite_eq_left hp
  have hΘ1 : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, ¬ p.2 < 0 →
      Θ p = c (f₁ p.1, projIcc 0 a₀ ha₀.le (p.2 - 1)) := fun p hp => ite_eq_right hp
  have hproj : ∀ x : ℝ, 0 ≤ x → x < a → (projIcc 0 a₀ ha₀.le x : ℝ) = x := by
    intro x h1 h2
    rw [projIcc_of_mem]
    exact ⟨h1, by linarith⟩
  refine ⟨a, V, θ, Θ, ha, ha2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hD : IsOpen D := (hf₀o _ Metric.isOpen_ball).union (hf₁o _ Metric.isOpen_ball)
    have hVeq : V = Subtype.val '' (dc '' {p | p.val.1 ∈ D ∧ (p.val.2 : ℝ) < a}) := by
      ext m
      constructor
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        have hqa : (q.2 : ℝ) < a₀ := lt_of_lt_of_le hq2 haa
        exact ⟨dc ⟨q, hqa⟩, ⟨⟨q, hqa⟩, ⟨hq1, hq2⟩, rfl⟩, hdc _⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p.val, hp, (hdc p).symm⟩
    rw [hVeq]
    exact Y.isOpen.isOpenMap_subtype_val _ (dc.toHomeomorph.isOpenMap _
      ((hD.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
          continuous_const)))
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    rw [hθc q (lt_of_lt_of_le hq2 haa)]
    have hq0 : (0 : ℝ) ≤ q.2 := q.2.2.1
    rcases hq1 with ⟨w, hw, hwq⟩ | ⟨w, hw, hwq⟩
    · have hq : q = (f₀ w, q.2) := Prod.ext hwq.symm rfl
      rw [hq, hG0]
      refine ⟨mem_ball_zero_iff.mp hw, Or.inl ⟨by linarith, by linarith⟩⟩
    · have hq : q = (f₁ w, q.2) := Prod.ext hwq.symm rfl
      rw [hq, hG1]
      refine ⟨mem_ball_zero_iff.mp hw, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro p ⟨h1, h2⟩
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [hΘ0 p (by linarith)]
      refine ⟨(f₀ p.1, projIcc 0 a₀ ha₀.le (-1 - p.2)), ⟨Or.inl ⟨p.1, ?_, rfl⟩, ?_⟩, rfl⟩
      · exact mem_ball_zero_iff.mpr h1
      · rw [hproj _ (by linarith) (by linarith)]
        linarith
    · rw [hΘ1 p (by linarith)]
      refine ⟨(f₁ p.1, projIcc 0 a₀ ha₀.le (p.2 - 1)), ⟨Or.inr ⟨p.1, ?_, rfl⟩, ?_⟩, rfl⟩
      · exact mem_ball_zero_iff.mpr h1
      · rw [hproj _ (by linarith) (by linarith)]
        linarith
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    rw [hθc q (lt_of_lt_of_le hq2 haa)]
    have hq0 : (0 : ℝ) ≤ q.2 := q.2.2.1
    rcases hq1 with ⟨w, -, hwq⟩ | ⟨w, -, hwq⟩
    · have hq : q = (f₀ w, q.2) := Prod.ext hwq.symm rfl
      rw [hq, hG0, hΘ0 _ (by change -1 - (q.2 : ℝ) < 0; linarith)]
      congr 2
      apply Subtype.ext
      rw [hproj _ (by linarith) (by linarith)]
      ring
    · have hq : q = (f₁ w, q.2) := Prod.ext hwq.symm rfl
      rw [hq, hG1, hΘ1 _ (by change ¬ (1 + (q.2 : ℝ) < 0); linarith)]
      congr 2
      apply Subtype.ext
      rw [hproj _ (by linarith) (by linarith)]
      ring
  · rintro p ⟨h1, h2⟩
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [hΘ0 p (by linarith)]
      have hq : ((f₀ p.1, projIcc 0 a₀ ha₀.le (-1 - p.2)) : B × Icc (0 : ℝ) a₀).2.val < a₀ := by
        change (projIcc 0 a₀ ha₀.le (-1 - p.2) : ℝ) < a₀
        rw [hproj _ (by linarith) (by linarith)]
        linarith
      rw [hθc _ hq, hG0, hproj _ (by linarith) (by linarith)]
      ext
      · rfl
      · change -1 - (-1 - p.2) = p.2
        ring
    · rw [hΘ1 p (by linarith)]
      have hq : ((f₁ p.1, projIcc 0 a₀ ha₀.le (p.2 - 1)) : B × Icc (0 : ℝ) a₀).2.val < a₀ := by
        change (projIcc 0 a₀ ha₀.le (p.2 - 1) : ℝ) < a₀
        rw [hproj _ (by linarith) (by linarith)]
        linarith
      rw [hθc _ hq, hG1, hproj _ (by linarith) (by linarith)]
      ext
      · rfl
      · change 1 + (p.2 - 1) = p.2
        ring
  · intro w
    rw [hΘ0 _ (by norm_num)]
    change c (f₀ w, projIcc 0 a₀ ha₀.le (-1 - -1)) = F 0 w
    rw [sub_neg_eq_add, neg_add_cancel, projIcc_left, hc0, hf₀]
  · intro w
    rw [hΘ1 _ (by norm_num)]
    change c (f₁ w, projIcc 0 a₀ ha₀.le (1 - 1)) = F 1 w
    rw [sub_self, projIcc_left, hc0, hf₁]
  · intro m hm
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hm
    have hqa : (q.2 : ℝ) < a₀ := lt_of_lt_of_le hq2 haa
    obtain ⟨hY, hsymm⟩ := hcU q hqa
    have hqW : q.1 ∈ W₀ ∨ q.1 ∈ W₁ := by
      rcases hq1 with ⟨w, -, hwq⟩ | ⟨w, -, hwq⟩
      · rw [← hwq]
        exact Or.inl (hf₀W w)
      · rw [← hwq]
        exact Or.inr (hf₁W w)
    apply ContMDiffAt.contMDiffWithinAt
    have hres : (fun x : Y => θ x) = G ∘ Subtype.val ∘ dc.symm := by
      funext x
      simp only [θ, dite_eq_left x.2, Function.comp_apply]
    have h : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ (fun x : Y => θ x)
        ⟨c q, hY⟩ := by
      rw [hres]
      have hq : (dc.symm ⟨c q, hY⟩).val = q := by rw [hsymm]
      refine ContMDiffAt.comp (I' := (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)).prod (𝓡∂ 1))
        _ ?_ (contMDiff_subtype_val.contMDiffAt.comp _ (dc.symm.contMDiff _))
      rw [Function.comp_apply, hq]
      exact hGs q hqW
    exact contMDiffAt_subtype_iff.mp h
  · intro p hp
    obtain ⟨h1, h2⟩ := hp
    have hfst : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1) := contDiff_fst.contMDiff
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have hN : {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.2 < 0} ∈ 𝓝 p :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds (by change p.2 < 0; linarith)
      have hsl' : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => -1 - p.2) :=
        contDiff_const.sub contDiff_snd
      have hpr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 1) ∞
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => projIcc 0 a₀ ha₀.le (-1 - p.2))
          (oneHandleCollar a ∩ {p | p.2 < 0}) := by
        refine contMDiffOn_projIcc.comp hsl'.contMDiff.contMDiffOn fun q hq => ?_
        obtain ⟨-, hq2⟩ := hq.1
        rcases hq2 with ⟨hq2, hq3⟩ | ⟨hq2, -⟩
        · exact ⟨by linarith, by linarith⟩
        · exfalso
          have := hq.2
          change q.2 < 0 at this
          linarith
      have hG : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => c (f₀ p.1, projIcc 0 a₀ ha₀.le (-1 - p.2)))
          (oneHandleCollar a ∩ {p | p.2 < 0}) :=
        hcs.comp_contMDiffOn ((hf₀s.comp hfst).contMDiffOn.prodMk hpr)
      have hW : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ
          (oneHandleCollar a ∩ {p | p.2 < 0}) p := by
        refine (hG p ⟨⟨h1, Or.inl ⟨h2, h3⟩⟩, by change p.2 < 0; linarith⟩).congr
          (fun q hq => hΘ0 q hq.2) (hΘ0 p (by linarith))
      exact (contMDiffWithinAt_inter hN).mp hW
    · have hN : {p : EuclideanSpace ℝ (Fin 2) × ℝ | ¬ p.2 < 0} ∈ 𝓝 p := by
        have ho : IsOpen {p : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < p.2} :=
          isOpen_lt continuous_const continuous_snd
        exact Filter.mem_of_superset (ho.mem_nhds (by change 0 < p.2; linarith))
          fun q hq => not_lt.mpr (le_of_lt hq)
      have hsl' : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 - 1) :=
        contDiff_snd.sub contDiff_const
      have hpr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 1) ∞
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => projIcc 0 a₀ ha₀.le (p.2 - 1))
          (oneHandleCollar a ∩ {p | ¬ p.2 < 0}) := by
        refine contMDiffOn_projIcc.comp hsl'.contMDiff.contMDiffOn fun q hq => ?_
        obtain ⟨-, hq2⟩ := hq.1
        rcases hq2 with ⟨-, hq3⟩ | ⟨hq2, hq3⟩
        · exfalso
          have := hq.2
          change ¬ q.2 < 0 at this
          linarith
        · exact ⟨by linarith, by linarith⟩
      have hG : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => c (f₁ p.1, projIcc 0 a₀ ha₀.le (p.2 - 1)))
          (oneHandleCollar a ∩ {p | ¬ p.2 < 0}) :=
        hcs.comp_contMDiffOn ((hf₁s.comp hfst).contMDiffOn.prodMk hpr)
      have hW : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ
          (oneHandleCollar a ∩ {p | ¬ p.2 < 0}) p := by
        refine (hG p ⟨⟨h1, Or.inr ⟨h2, h3⟩⟩, by change ¬ p.2 < 0; linarith⟩).congr
          (fun q hq => hΘ1 q hq.2) (hΘ1 p (by linarith))
      exact (contMDiffWithinAt_inter hN).mp hW

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SmoothDiskPairCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TwoHandleAlignment.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def prismCylinderMap
    (p : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ))) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (((prismBallHomeomorph p).1 : EuclideanSpace ℝ (Fin 2)),
    2 * ((prismBallHomeomorph p).2 : ℝ) - 1)

theorem prismCylinderMap_snd
    (p : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ))) :
    (prismCylinderMap p).2 = 2 * p.val.2 - 1 := rfl

theorem norm_prismCylinderMap_fst_eq_one_iff
    (p : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ))) :
    ‖(prismCylinderMap p).1‖ = 1 ↔ p.val.1 ∈ stdSimplexBoundary 2 := by
  rw [← prismBallHomeomorph_mem_sphere_iff p, mem_sphere_zero_iff_norm]
  rfl

theorem continuous_prismCylinderMap : Continuous prismCylinderMap :=
  (continuous_subtype_val.comp (continuous_fst.comp prismBallHomeomorph.continuous)).prodMk
    ((continuous_const.mul (continuous_subtype_val.comp
      (continuous_snd.comp prismBallHomeomorph.continuous))).sub continuous_const)

theorem prismCylinderMap_injective : Function.Injective prismCylinderMap := by
  intro p p' h
  apply prismBallHomeomorph.injective
  have h1 := congrArg Prod.fst h
  have h2 : 2 * p.val.2 - 1 = 2 * p'.val.2 - 1 := congrArg Prod.snd h
  refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
  change p.val.2 = p'.val.2
  linarith

theorem range_prismCylinderMap : range prismCylinderMap = closedBall 0 1 := by
  ext q
  rw [mem_closedBall_zero_prod_iff]
  constructor
  · rintro ⟨p, rfl⟩
    have h1 := (prismBallHomeomorph p).1.2
    obtain ⟨h2, h3⟩ := p.2.2
    refine ⟨mem_closedBall_zero_iff.mp h1, abs_le.mpr ⟨?_, ?_⟩⟩
    · rw [prismCylinderMap_snd]
      linarith
    · rw [prismCylinderMap_snd]
      linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨h2a, h2b⟩ := abs_le.mp h2
    have hI : (q.2 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨prismBallHomeomorph.symm (⟨q.1, mem_closedBall_zero_iff.mpr h1⟩, ⟨_, hI⟩), ?_⟩
    change (((prismBallHomeomorph (prismBallHomeomorph.symm _)).1 : EuclideanSpace ℝ (Fin 2)),
      2 * ((prismBallHomeomorph (prismBallHomeomorph.symm _)).2 : ℝ) - 1) = q
    rw [Homeomorph.apply_symm_apply]
    refine Prod.ext rfl ?_
    change 2 * ((q.2 + 1) / 2) - 1 = q.2
    ring

theorem abs_snd_eq_one_iff_norm_eq_one {q : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hs : q ∉ cylinderSide) (hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1) :
    |q.2| = 1 ↔ ‖q‖ = 1 := by
  constructor
  · intro h
    have h1 := (mem_closedBall_zero_prod_iff.mp hq).1
    rw [Prod.norm_def, Real.norm_eq_abs, h]
    exact max_eq_right h1
  · intro h
    exact (norm_fst_lt_one_of_notMem_cylinderSide h hs).2

theorem exists_twoHandle_alignment {M : Type} [TopologicalSpace M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} → M)
    (hψ : IsClosedEmbedding ψ) (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → M)
    (hf : IsEmbedding f) (hrange : range ψ = f '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (Ext : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) →
        EuclideanSpace ℝ (Fin 2) × ℝ)
      (g : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ),
      IsClosedEmbedding Ext ∧ range Ext = closedBall 0 1 ∧
      (∀ b, ‖(Ext b).1‖ = 1 ↔ b.val.1 ∈ stdSimplexBoundary 2) ∧
      (∀ b, |(Ext b).2| = 1 ↔ b.val.2 = 0 ∨ b.val.2 = 1) ∧
      (∀ z, f (g z) = ψ z) ∧
      ∀ z, Ext z.val = (((g z).1 : EuclideanSpace ℝ (Fin 2)), 2 * (g z).2 - 1) := by
  classical
  have hAc : CompactSpace {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} := hψ.compactSpace
  have hPc : CompactSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) :=
    isCompact_iff_compactSpace.mp ((Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).prod isCompact_Icc)
  have hmem : ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1}, prismCylinderMap z.val ∈ cylinderSide := by
    intro z
    refine ⟨(norm_prismCylinderMap_fst_eq_one_iff _).mpr z.2.1, ?_⟩
    rw [prismCylinderMap_snd]
    obtain ⟨h0, h1⟩ := z.2.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let mAf : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} → cylinderSide := fun z => ⟨_, hmem z⟩
  have hmAc : Continuous mAf :=
    (continuous_prismCylinderMap.comp continuous_subtype_val).subtype_mk _
  have hmAinj : Function.Injective mAf := fun z z' h =>
    Subtype.ext (prismCylinderMap_injective (congrArg Subtype.val h))
  have hmAsurj : Function.Surjective mAf := by
    intro q
    have hq : q.val ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 :=
      mem_closedBall_zero_iff.mpr (norm_eq_one_of_mem_cylinderSide q.2).le
    rw [← range_prismCylinderMap] at hq
    obtain ⟨p, hp⟩ := hq
    have hp1 : p.val.1 ∈ stdSimplexBoundary 2 :=
      (norm_prismCylinderMap_fst_eq_one_iff p).mp (by rw [hp]; exact q.2.1)
    exact ⟨⟨p, hp1, p.2.2⟩, Subtype.ext hp⟩
  let mA := hmAc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective mAf ⟨hmAinj, hmAsurj⟩)
  let T : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  let fT : T ≃ₜ f '' T := hf.homeomorphImage T
  let gH := hψ.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hrange).trans fT.symm)
  have hgH : ∀ z, f (gH z).val = ψ z := by
    intro z
    have h := congrArg Subtype.val
      (fT.apply_symm_apply ((Homeomorph.setCongr hrange) (hψ.isEmbedding.toHomeomorph z)))
    exact h
  have hnT : ∀ x : T, (((x.val.1 : EuclideanSpace ℝ (Fin 2)), 2 * x.val.2 - 1) :
      EuclideanSpace ℝ (Fin 2) × ℝ) ∈ cylinderSide := by
    intro x
    obtain ⟨-, h0, h1⟩ := x.2
    exact ⟨norm_eq_of_mem_sphere x.val.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hnTinv : ∀ q : cylinderSide,
      ((⟨q.val.1, mem_sphere_zero_iff_norm.mpr q.2.1⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), (q.val.2 + 1) / 2) ∈ T := by
    intro q
    obtain ⟨h0, h1⟩ := abs_le.mp q.2.2
    exact ⟨mem_univ _, by linarith, by linarith⟩
  let nT : T ≃ₜ cylinderSide :=
    { toFun := fun x => ⟨_, hnT x⟩
      invFun := fun q => ⟨_, hnTinv q⟩
      left_inv := fun x => by
        apply Subtype.ext
        refine Prod.ext (Subtype.ext rfl) ?_
        change (2 * x.val.2 - 1 + 1) / 2 = x.val.2
        ring
      right_inv := fun q => by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        change 2 * ((q.val.2 + 1) / 2) - 1 = q.val.2
        ring
      continuous_toFun :=
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).sub
            continuous_const)).subtype_mk _
      continuous_invFun :=
        ((((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (((continuous_snd.comp continuous_subtype_val).add continuous_const).div_const
            2)).subtype_mk _) }
  let σ : cylinderSide ≃ₜ cylinderSide := mA.symm.trans (gH.trans nT)
  obtain ⟨Φ, hΦn, hΦσ⟩ := exists_homeomorph_extension_of_cylinderSide σ
  refine ⟨fun p => Φ (prismCylinderMap p), fun z => (gH z).val, ?_, ?_, ?_, ?_, hgH, ?_⟩
  · exact (Φ.continuous.comp continuous_prismCylinderMap).isClosedEmbedding
      (Φ.injective.comp prismCylinderMap_injective)
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      rw [mem_closedBall_zero_iff, hΦn, ← mem_closedBall_zero_iff, ← range_prismCylinderMap]
      exact ⟨p, rfl⟩
    · intro hy
      have hy' : Φ.symm y ∈ range prismCylinderMap := by
        rw [range_prismCylinderMap, mem_closedBall_zero_iff, ← hΦn, Φ.apply_symm_apply]
        exact mem_closedBall_zero_iff.mp hy
      obtain ⟨p, hp⟩ := hy'
      refine ⟨p, ?_⟩
      change Φ (prismCylinderMap p) = y
      rw [hp, Φ.apply_symm_apply]
  · have hball : ∀ b, Φ (prismCylinderMap b) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 := by
      intro b
      rw [mem_closedBall_zero_iff, hΦn, ← mem_closedBall_zero_iff, ← range_prismCylinderMap]
      exact ⟨b, rfl⟩
    intro b
    constructor
    · intro h
      have hside : Φ (prismCylinderMap b) ∈ cylinderSide :=
        ⟨h, (mem_closedBall_zero_prod_iff.mp (hball b)).2⟩
      obtain ⟨q, hq⟩ := σ.surjective ⟨_, hside⟩
      have h1 : Φ q.val = Φ (prismCylinderMap b) := by rw [hΦσ, hq]
      rw [← norm_prismCylinderMap_fst_eq_one_iff, ← Φ.injective h1]
      exact q.2.1
    · intro h
      have hs : prismCylinderMap b ∈ cylinderSide := by
        refine ⟨(norm_prismCylinderMap_fst_eq_one_iff b).mpr h, ?_⟩
        rw [prismCylinderMap_snd]
        obtain ⟨h0, h1⟩ := b.2.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have he : Φ (prismCylinderMap b) = (σ ⟨_, hs⟩).val := hΦσ ⟨_, hs⟩
      change ‖(Φ (prismCylinderMap b)).1‖ = 1
      rw [he]
      exact (σ _).2.1
  · have hball : ∀ b, Φ (prismCylinderMap b) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 := by
      intro b
      rw [mem_closedBall_zero_iff, hΦn, ← mem_closedBall_zero_iff, ← range_prismCylinderMap]
      exact ⟨b, rfl⟩
    intro b
    have hmb : |(prismCylinderMap b).2| = 1 ↔ b.val.2 = 0 ∨ b.val.2 = 1 := by
      rw [prismCylinderMap_snd]
      obtain ⟨h0, h1⟩ := b.2.2
      constructor
      · intro h
        rcases (abs_eq zero_le_one).mp h with h | h
        · right
          linarith
        · left
          linarith
      · rintro (h | h) <;> rw [h] <;> norm_num
    change |(Φ (prismCylinderMap b)).2| = 1 ↔ _
    rw [← hmb]
    by_cases hs : prismCylinderMap b ∈ cylinderSide
    · have he : Φ (prismCylinderMap b) = (σ ⟨_, hs⟩).val := hΦσ ⟨_, hs⟩
      rw [he]
      exact abs_snd_eq_one_iff_of_cylinderSide σ ⟨_, hs⟩
    · have hs' : Φ (prismCylinderMap b) ∉ cylinderSide := by
        intro h
        obtain ⟨q, hq⟩ := σ.surjective ⟨_, h⟩
        have h1 : Φ q.val = Φ (prismCylinderMap b) := by rw [hΦσ, hq]
        rw [← Φ.injective h1] at hs
        exact hs q.2
      have hmball : prismCylinderMap b ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 := by
        rw [← range_prismCylinderMap]
        exact ⟨b, rfl⟩
      rw [abs_snd_eq_one_iff_norm_eq_one hs' (hball b),
        abs_snd_eq_one_iff_norm_eq_one hs hmball, hΦn]
  · intro z
    change Φ (mA z).val = _
    rw [hΦσ]
    change (nT (gH (mA.symm (mA z)))).val = _
    rw [mA.symm_apply_apply]
    rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TwoHandleAlignment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/OneHandleAlignment.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_oneHandle_end_assignment {M : Type} [TopologicalSpace M] [T2Space M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} → M)
    (hψ : Continuous ψ) (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → M) (hf : ∀ j, Continuous (f j))
    (hdisj : Disjoint (range (f 0)) (range (f 1)))
    (hrange : range ψ = ⋃ j, f j '' closedBall 0 1) :
    ∃ Fb Ft : EuclideanSpace ℝ (Fin 2) → M, ((Fb = f 0 ∧ Ft = f 1) ∨ (Fb = f 1 ∧ Ft = f 0)) ∧
      ψ '' {z | z.val.val.2 = 0} = Fb '' closedBall 0 1 ∧
      ψ '' {z | z.val.val.2 = 1} = Ft '' closedBall 0 1 := by
  classical
  let C : Fin 2 → Set M := fun j => f j '' closedBall 0 1
  have hCc : ∀ j, IsClosed (C j) := fun j => ((isCompact_closedBall _ _).image (hf j)).isClosed
  have hCne : ∀ j, (C j).Nonempty := fun j => ⟨f j 0, 0, mem_closedBall_self zero_le_one, rfl⟩
  have hCdisj : C 0 ∩ C 1 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨⟨u, -, hu⟩, ⟨v, -, hv⟩⟩ := hx
    exact hdisj.ne_of_mem ⟨u, rfl⟩ ⟨v, rfl⟩ (hu.trans hv.symm)
  have hrange' : range ψ = C 0 ∪ C 1 := by
    rw [hrange]
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
    rfl
  have hend : ∀ e : ℝ, (e = 0 ∨ e = 1) → IsPreconnected (ψ '' {z | z.val.val.2 = e}) := by
    intro e he
    have heI : e ∈ Icc (0 : ℝ) 1 := by
      rcases he with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have he2 : e ∈ ({0, 1} : Set ℝ) := by
      rcases he with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    let ι : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) → {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := fun x =>
      ⟨⟨(x.val, e), x.2, heI⟩, x.2, he2⟩
    have hι : Continuous ι :=
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _
    have himg : ψ '' {z | z.val.val.2 = e} = range (ψ ∘ ι) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨z.val.val.1, z.2.1⟩, ?_⟩
        have hz' : ι ⟨z.val.val.1, z.2.1⟩ = z := by
          apply Subtype.ext
          apply Subtype.ext
          exact Prod.ext rfl hz.symm
        change ψ (ι _) = ψ z
        rw [hz']
      · rintro ⟨x, rfl⟩
        exact ⟨ι x, rfl, rfl⟩
    rw [himg]
    let : PreconnectedSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) :=
      Subtype.preconnectedSpace (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin 3)).isPreconnected
    exact isPreconnected_range (hψ.comp hι)
  have hsplit : ∀ e : ℝ, (e = 0 ∨ e = 1) →
      ψ '' {z | z.val.val.2 = e} ⊆ C 0 ∨ ψ '' {z | z.val.val.2 = e} ⊆ C 1 := by
    intro e he
    refine isPreconnected_iff_subset_of_disjoint_closed.mp (hend e he) (C 0) (C 1) (hCc 0)
      (hCc 1) ?_ ?_
    · rw [← hrange']
      exact image_subset_range _ _
    · rw [hCdisj, inter_empty]
  have hcover : range ψ = ψ '' {z | z.val.val.2 = 0} ∪ ψ '' {z | z.val.val.2 = 1} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rcases z.2.2 with h | h
      · exact Or.inl ⟨z, h, rfl⟩
      · exact Or.inr ⟨z, h, rfl⟩
    · rintro (⟨z, -, rfl⟩ | ⟨z, -, rfl⟩) <;> exact ⟨z, rfl⟩
  have hkey : ∀ j k : Fin 2, C j ∩ C k = ∅ →
      ψ '' {z | z.val.val.2 = 0} ⊆ C j → ψ '' {z | z.val.val.2 = 1} ⊆ C k →
      ψ '' {z | z.val.val.2 = 0} = C j ∧ ψ '' {z | z.val.val.2 = 1} = C k := by
    intro j k hjk h0 h1
    have hC : C j ∪ C k = range ψ := by
      rw [hrange']
      fin_cases j <;> fin_cases k
      · simp only [inter_self] at hjk
        exact absurd hjk (hCne 0).ne_empty
      · rfl
      · exact union_comm _ _
      · simp only [inter_self] at hjk
        exact absurd hjk (hCne 1).ne_empty
    constructor
    · refine subset_antisymm h0 fun x hx => ?_
      have hx' : x ∈ range ψ := by rw [← hC]; exact Or.inl hx
      rw [hcover] at hx'
      rcases hx' with hx' | hx'
      · exact hx'
      · have : x ∈ C j ∩ C k := ⟨hx, h1 hx'⟩
        rw [hjk] at this
        exact absurd this (notMem_empty x)
    · refine subset_antisymm h1 fun x hx => ?_
      have hx' : x ∈ range ψ := by rw [← hC]; exact Or.inr hx
      rw [hcover] at hx'
      rcases hx' with hx' | hx'
      · have : x ∈ C j ∩ C k := ⟨h0 hx', hx⟩
        rw [hjk] at this
        exact absurd this (notMem_empty x)
      · exact hx'
  have hsame : ∀ j : Fin 2, ψ '' {z | z.val.val.2 = 0} ⊆ C j →
      ψ '' {z | z.val.val.2 = 1} ⊆ C j → False := by
    intro j h0 h1
    have hall : range ψ ⊆ C j := by
      rw [hcover]
      exact union_subset h0 h1
    rw [hrange'] at hall
    have h01 : C 0 ⊆ C j := subset_union_left.trans hall
    have h11 : C 1 ⊆ C j := subset_union_right.trans hall
    obtain ⟨x0, hx0⟩ := hCne 0
    obtain ⟨x1, hx1⟩ := hCne 1
    fin_cases j
    · have : x1 ∈ C 0 ∩ C 1 := ⟨h11 hx1, hx1⟩
      rw [hCdisj] at this
      exact notMem_empty _ this
    · have : x0 ∈ C 0 ∩ C 1 := ⟨hx0, h01 hx0⟩
      rw [hCdisj] at this
      exact notMem_empty _ this
  rcases hsplit 0 (Or.inl rfl) with h0 | h0 <;> rcases hsplit 1 (Or.inr rfl) with h1 | h1
  · exact (hsame 0 h0 h1).elim
  · obtain ⟨e0, e1⟩ := hkey 0 1 hCdisj h0 h1
    exact ⟨f 0, f 1, Or.inl ⟨rfl, rfl⟩, e0, e1⟩
  · obtain ⟨e0, e1⟩ := hkey 1 0 (by rw [inter_comm]; exact hCdisj) h0 h1
    exact ⟨f 1, f 0, Or.inr ⟨rfl, rfl⟩, e0, e1⟩
  · exact (hsame 1 h0 h1).elim

theorem exists_endDisk_homeomorph {M : Type} [TopologicalSpace M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} → M)
    (hψ : IsClosedEmbedding ψ) (F : EuclideanSpace ℝ (Fin 2) → M) (hF : IsEmbedding F)
    {e : ℝ} (he : e = 0 ∨ e = 1) (himg : ψ '' {z | z.val.val.2 = e} = F '' closedBall 0 1) :
    ∃ γ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)}, z.val.val.2 = e →
        ∀ w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          w.val = (prismCylinderMap z.val).1 → F (γ w).val = ψ z := by
  classical
  have hAc : CompactSpace {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := hψ.compactSpace
  let Ae : Set {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := {z | z.val.val.2 = e}
  have hAec : CompactSpace Ae := isCompact_iff_compactSpace.mp
    ((isClosed_eq ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val)
      continuous_const).isCompact)
  have heI : e ∈ Icc (0 : ℝ) 1 := by
    rcases he with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have he2 : e ∈ ({0, 1} : Set ℝ) := by
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  let mEf : Ae → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z => (prismBallHomeomorph z.val.val).1
  have hmEc : Continuous mEf :=
    continuous_fst.comp (prismBallHomeomorph.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hmEinj : Function.Injective mEf := by
    intro z z' h
    apply Subtype.ext
    apply Subtype.ext
    apply prismBallHomeomorph.injective
    refine Prod.ext h (Subtype.ext ?_)
    change z.val.val.val.2 = z'.val.val.val.2
    rw [z.2, z'.2]
  have hmEsurj : Function.Surjective mEf := by
    intro w
    let p := prismBallHomeomorph.symm (w, ⟨e, heI⟩)
    have hp : prismBallHomeomorph p = (w, ⟨e, heI⟩) := prismBallHomeomorph.apply_symm_apply _
    have hp2 : p.val.2 = e := congrArg (fun x => (x.2 : ℝ)) hp
    refine ⟨⟨⟨p, p.2.1, by rw [hp2]; exact he2⟩, hp2⟩, ?_⟩
    change (prismBallHomeomorph p).1 = w
    rw [hp]
  let mE : Ae ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hmEc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective mEf ⟨hmEinj, hmEsurj⟩)
  have hψe : IsEmbedding (fun z : Ae => ψ z.val) := hψ.isEmbedding.comp IsEmbedding.subtypeVal
  have hr : range (fun z : Ae => ψ z.val) = F '' closedBall 0 1 := by
    rw [← himg]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  let γ := mE.symm.trans (hψe.toHomeomorph.trans ((Homeomorph.setCongr hr).trans
    (hF.homeomorphImage (closedBall 0 1)).symm))
  have hγ : ∀ w, F (γ w).val = ψ (mE.symm w).val := by
    intro w
    have h := congrArg Subtype.val ((hF.homeomorphImage (closedBall 0 1)).apply_symm_apply
      ((Homeomorph.setCongr hr) (hψe.toHomeomorph (mE.symm w))))
    exact h
  refine ⟨γ, fun z hz w hw => ?_⟩
  rw [hγ]
  have hw' : w = mE ⟨z, hz⟩ := Subtype.ext hw
  rw [hw', mE.symm_apply_apply]

noncomputable def closedBallReflection :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  planarReflection.toHomeomorph.subtype fun x => by
    change x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ planarReflection x ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, planarReflection.norm_map]

theorem closedBallReflection_apply (w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (closedBallReflection w : EuclideanSpace ℝ (Fin 2)) = planarReflection w := rfl

theorem exists_oneHandle_alignment {M : Type} [TopologicalSpace M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} → M)
    (hψ : IsClosedEmbedding ψ) (Fb Ft : EuclideanSpace ℝ (Fin 2) → M) (hFb : IsEmbedding Fb)
    (hFt : IsEmbedding Ft) (hb : ψ '' {z | z.val.val.2 = 0} = Fb '' closedBall 0 1)
    (ht : ψ '' {z | z.val.val.2 = 1} = Ft '' closedBall 0 1) :
    ∃ (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Ext : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) →
        EuclideanSpace ℝ (Fin 2) × ℝ),
      (L = id ∨ L = planarReflection) ∧ IsClosedEmbedding Ext ∧ range Ext = closedBall 0 1 ∧
      (∀ b, ‖(Ext b).1‖ = 1 ↔ b.val.1 ∈ stdSimplexBoundary 2) ∧
      (∀ b, |(Ext b).2| = 1 ↔ b.val.2 = 0 ∨ b.val.2 = 1) ∧
      (∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)}, z.val.val.2 = 0 →
          (Ext z.val).2 = -1 ∧ Fb (Ext z.val).1 = ψ z) ∧
      ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)}, z.val.val.2 = 1 →
          (Ext z.val).2 = 1 ∧ Ft (L (Ext z.val).1) = ψ z := by
  classical
  have hPc : CompactSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) :=
    isCompact_iff_compactSpace.mp ((Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).prod isCompact_Icc)
  obtain ⟨γb, hγb⟩ := exists_endDisk_homeomorph ψ hψ Fb hFb (Or.inl rfl) hb
  obtain ⟨γt, hγt⟩ := exists_endDisk_homeomorph ψ hψ Ft hFt (Or.inr rfl) ht
  have hchoice : ∃ (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (γt' : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (L = id ∨ L = planarReflection) ∧ (∀ w, Ft (L (γt' w).val) = Ft (γt w).val) ∧
      (HasIncreasingCircleLift
          (fun θ => planarCircleParam.symm (rimHomeomorph γb (planarCircleParam θ))) ↔
        HasIncreasingCircleLift
          (fun θ => planarCircleParam.symm (rimHomeomorph γt' (planarCircleParam θ)))) := by
    by_cases hor : (HasIncreasingCircleLift
          (fun θ => planarCircleParam.symm (rimHomeomorph γb (planarCircleParam θ))) ↔
        HasIncreasingCircleLift
          (fun θ => planarCircleParam.symm (rimHomeomorph γt (planarCircleParam θ))))
    · exact ⟨id, γt, Or.inl rfl, fun w => rfl, hor⟩
    · refine ⟨planarReflection, γt.trans closedBallReflection, Or.inr rfl, fun w => ?_, ?_⟩
      · change Ft (planarReflection (planarReflection (γt w).val)) = Ft (γt w).val
        rw [planarReflection_planarReflection]
      · have hrim : (fun θ => planarCircleParam.symm
            (rimHomeomorph (γt.trans closedBallReflection) (planarCircleParam θ))) =
            fun θ => planarCircleParam.symm
              (sphereReflection (rimHomeomorph γt (planarCircleParam θ))) := by
          funext θ
          congr 1
        rw [hrim, hasIncreasingCircleLift_reflect_iff]
        constructor
        · intro hA hB
          exact hor ⟨fun _ => hB, fun _ => hA⟩
        · intro hnB
          by_contra hA
          exact hor ⟨fun h => absurd h hA, fun h => absurd h hnB⟩
  obtain ⟨L, γt', hL, hLγ, hor⟩ := hchoice
  obtain ⟨Φ, hΦn, hΦb, hΦt, hΦside⟩ := exists_homeomorph_extension_of_ends γb γt' hor
  have hball : ∀ b, prismCylinderMap b ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 := by
    intro b
    rw [← range_prismCylinderMap]
    exact ⟨b, rfl⟩
  have hΦball : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1,
      Φ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 := by
    intro q hq
    rw [mem_closedBall_zero_iff, hΦn]
    exact mem_closedBall_zero_iff.mp hq
  have hcap : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1, q ∉ cylinderSide →
      ‖q‖ = 1 → ‖(Φ q).1‖ < 1 ∧ (Φ q).2 = q.2 := by
    intro q hq hs hn
    obtain ⟨hq1, hq2⟩ := norm_fst_lt_one_of_notMem_cylinderSide hn hs
    have hw : q.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      mem_closedBall_zero_iff.mpr hq1.le
    rcases (abs_eq zero_le_one).mp hq2 with h | h
    · have hqe : q = ((⟨q.1, hw⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).val, 1) :=
        Prod.ext rfl h
      rw [hqe, hΦt]
      exact ⟨norm_lt_one_of_closedBall_homeomorph γt' _ hq1, rfl⟩
    · have hqe : q = ((⟨q.1, hw⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).val, -1) :=
        Prod.ext rfl h
      rw [hqe, hΦb]
      exact ⟨norm_lt_one_of_closedBall_homeomorph γb _ hq1, rfl⟩
  refine ⟨L, fun p => Φ (prismCylinderMap p), hL, ?_, ?_, fun b => ?_, fun b => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · exact (Φ.continuous.comp continuous_prismCylinderMap).isClosedEmbedding
      (Φ.injective.comp prismCylinderMap_injective)
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact hΦball _ (hball p)
    · intro hy
      have hy' : Φ.symm y ∈ range prismCylinderMap := by
        rw [range_prismCylinderMap, mem_closedBall_zero_iff, ← hΦn, Φ.apply_symm_apply]
        exact mem_closedBall_zero_iff.mp hy
      obtain ⟨p, hp⟩ := hy'
      refine ⟨p, ?_⟩
      change Φ (prismCylinderMap p) = y
      rw [hp, Φ.apply_symm_apply]
  · change ‖(Φ (prismCylinderMap b)).1‖ = 1 ↔ _
    rw [← norm_prismCylinderMap_fst_eq_one_iff]
    have hq := hball b
    constructor
    · intro h
      by_contra hne
      have hs : prismCylinderMap b ∉ cylinderSide := fun hs => hne hs.1
      have hn : ‖prismCylinderMap b‖ = 1 := by
        rw [← hΦn]
        refine le_antisymm (mem_closedBall_zero_iff.mp (hΦball _ hq)) ?_
        rw [← h]
        exact norm_fst_le _
      have := (hcap _ hq hs hn).1
      rw [h] at this
      exact lt_irrefl _ this
    · intro h
      have hs : prismCylinderMap b ∈ cylinderSide :=
        ⟨h, (mem_closedBall_zero_prod_iff.mp hq).2⟩
      exact (hΦside _ hs).1.1
  · change |(Φ (prismCylinderMap b)).2| = 1 ↔ _
    have hmb : |(prismCylinderMap b).2| = 1 ↔ b.val.2 = 0 ∨ b.val.2 = 1 := by
      rw [prismCylinderMap_snd]
      obtain ⟨h0, h1⟩ := b.2.2
      constructor
      · intro h
        rcases (abs_eq zero_le_one).mp h with h | h
        · right
          linarith
        · left
          linarith
      · rintro (h | h) <;> rw [h] <;> norm_num
    rw [← hmb]
    have hq := hball b
    by_cases hn : ‖prismCylinderMap b‖ = 1
    · by_cases hs : prismCylinderMap b ∈ cylinderSide
      · rw [(hΦside _ hs).2]
      · rw [(hcap _ hq hs hn).2]
    · have hlt : ‖prismCylinderMap b‖ < 1 :=
        lt_of_le_of_ne (mem_closedBall_zero_iff.mp hq) hn
      have h1 : |(prismCylinderMap b).2| < 1 := by
        rw [← Real.norm_eq_abs]
        exact lt_of_le_of_lt (norm_snd_le _) hlt
      have h2 : |(Φ (prismCylinderMap b)).2| < 1 := by
        rw [← Real.norm_eq_abs]
        exact lt_of_le_of_lt (norm_snd_le _) (by rw [hΦn]; exact hlt)
      exact ⟨fun h => absurd h h2.ne, fun h => absurd h h1.ne⟩
  · let w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := (prismBallHomeomorph z.val).1
    have hm : prismCylinderMap z.val = (w.val, -1) := by
      refine Prod.ext rfl ?_
      rw [prismCylinderMap_snd, hz]
      norm_num
    change (Φ (prismCylinderMap z.val)).2 = -1 ∧ Fb (Φ (prismCylinderMap z.val)).1 = ψ z
    rw [hm, hΦb]
    exact ⟨rfl, hγb z hz w rfl⟩
  · let w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := (prismBallHomeomorph z.val).1
    have hm : prismCylinderMap z.val = (w.val, 1) := by
      refine Prod.ext rfl ?_
      rw [prismCylinderMap_snd, hz]
      norm_num
    change (Φ (prismCylinderMap z.val)).2 = 1 ∧ Ft (L (Φ (prismCylinderMap z.val)).1) = ψ z
    rw [hm, hΦt]
    exact ⟨rfl, (hLγ w).trans (hγt z hz w rfl)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/OneHandleAlignment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/IsSmoothHandleStageAdjunctionOne.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

noncomputable def planarReflectionDiffeomorph :
    Diffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ where
  toEquiv := planarReflection.toLinearEquiv.toEquiv
  contMDiff_toFun := planarReflection.toContinuousLinearEquiv.contDiff.contMDiff
  contMDiff_invFun := planarReflection.symm.toContinuousLinearEquiv.contDiff.contMDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isSmoothHandleStage_adjunction_one
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} → M)
    (hψ : IsClosedEmbedding ψ) (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → M)
    (hf : ∀ j, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (f j))
    (hfbd : ∀ j, range (f j) ⊆ (𝓡∂ 3).boundary M)
    (hdisj : Disjoint (range (f 0)) (range (f 1)))
    (hrange : range ψ = ⋃ j, f j '' Metric.closedBall 0 1) :
    IsSmoothHandleStage
      (AdjunctionSpace (Subtype.val : _ → Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \
          ψ '' {z | z.val.val ∈ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ
            ({0, 1} : Set ℝ)}) ∪
        adjunctionCell Subtype.val ψ '' {z | z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1}) := by
  classical
  obtain ⟨Fb, Ft, hFF, hb, ht⟩ := exists_oneHandle_end_assignment ψ hψ.continuous f
    (fun j => (hf j).contMDiff.continuous) hdisj hrange
  have hFbS : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ Fb := by
    rcases hFF with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hf 0
    · exact hf 1
  have hFtS : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ Ft := by
    rcases hFF with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hf 1
    · exact hf 0
  have hFbbd : range Fb ⊆ (𝓡∂ 3).boundary M := by
    rcases hFF with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hfbd 0
    · exact hfbd 1
  have hFtbd : range Ft ⊆ (𝓡∂ 3).boundary M := by
    rcases hFF with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hfbd 1
    · exact hfbd 0
  have hFdisj : Disjoint (range Fb) (range Ft) := by
    rcases hFF with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisj
    · exact hdisj.symm
  obtain ⟨L, Ext, hL, hExt, hExtr, hExt1, hExt2, hEb, hEt⟩ :=
    exists_oneHandle_alignment ψ hψ Fb Ft hFbS.isEmbedding hFtS.isEmbedding hb ht
  have hFtL : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (Ft ∘ L) := by
    rcases hL with rfl | rfl
    · exact hFtS
    · exact hFtS.comp_diffeomorph planarReflectionDiffeomorph
  have hrangeL : range (Ft ∘ L) = range Ft := by
    rcases hL with rfl | rfl
    · exact Function.surjective_id.range_comp Ft
    · exact planarReflection.surjective.range_comp Ft
  let Fc : Fin 2 → EuclideanSpace ℝ (Fin 2) → M := ![Fb, Ft ∘ L]
  have hFcS : ∀ j, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (Fc j) := by
    intro j
    fin_cases j
    · exact hFbS
    · exact hFtL
  have hFcbd : ∀ j, range (Fc j) ⊆ (𝓡∂ 3).boundary M := by
    intro j
    fin_cases j
    · exact hFbbd
    · change range (Ft ∘ L) ⊆ _
      rw [hrangeL]
      exact hFtbd
  have hFcdisj : Disjoint (range (Fc 0)) (range (Fc 1)) := by
    change Disjoint (range Fb) (range (Ft ∘ L))
    rw [hrangeL]
    exact hFdisj
  obtain ⟨a, V, θ, Θ, ha, ha2, hV, hθV, hΘO, hΘθ, hθΘ, hΘb, hΘt, hθs, hΘs⟩ :=
    exists_oneHandleCollar_of_isSmoothEmbedding Fc hFcS hFcbd hFcdisj
  have hA : CompactSpace {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} := hψ.compactSpace
  have hP : CompactSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) :=
    isCompact_iff_compactSpace.mp ((Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).prod isCompact_Icc)
  have hi : IsClosedEmbedding (Subtype.val : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} →
        Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) :=
    continuous_subtype_val.isClosedEmbedding Subtype.val_injective
  have hExti : ∀ b, |(Ext b).2| = 1 ↔ b ∈ range (Subtype.val :
      {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} →
          Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) := by
    intro b
    rw [hExt2, Subtype.range_coe]
    exact ⟨fun h => ⟨b.2.1, h⟩, fun h => h.2⟩
  have hΘi : ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)}, Θ (Ext z.val) = ψ z := by
    intro z
    rcases z.2.2 with h | h
    · obtain ⟨h1, h2⟩ := hEb z h
      have he : Ext z.val = ((Ext z.val).1, -1) := Prod.ext rfl h1
      rw [he, hΘb]
      exact h2
    · obtain ⟨h1, h2⟩ := hEt z h
      have he : Ext z.val = ((Ext z.val).1, 1) := Prod.ext rfl h1
      rw [he, hΘt]
      exact h2
  have hstage := isSmoothHandleStage_adjunction_of_oneHandleCollar hi hψ hExt hExtr hExti ha
    ha2 hV hθV hΘO hΘθ hθΘ hΘi hθs hΘs
  have hFr : {b : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) |
      ‖(Ext b).1‖ = 1} = {z | z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} := by
    ext b
    change ‖(Ext b).1‖ = 1 ↔ b.val.1 ∈ stdSimplexBoundary 2 ∧ b.val.2 ∈ Icc (0 : ℝ) 1
    rw [hExt1]
    exact ⟨fun h => ⟨h, b.2.2⟩, fun h => h.1⟩
  have hRFr : ∀ z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)},
      z ∉ {z : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ)} |
          z.val.val ∈ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ ({0, 1} : Set ℝ)} →
      z.val ∈ {z : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) |
        z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} := by
    intro z hz
    refine ⟨?_, z.val.2.2⟩
    by_contra hbd
    exact hz ⟨⟨z.2.1, hbd⟩, z.2.2⟩
  rw [adjunctionLower_boundary_sdiff_union_eq hRFr, ← hFr]
  exact hstage

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/IsSmoothHandleStageAdjunctionOne.lean ======
