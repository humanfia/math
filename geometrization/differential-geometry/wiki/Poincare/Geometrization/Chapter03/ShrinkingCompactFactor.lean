module

public import Poincare.Geometrization.Chapter03.ScaleRecenter
public import Poincare.Geometrization.Chapter03.CorrespondenceFormula
public import Mathlib.Analysis.Normed.Lp.ProdLp

@[expose] public section

/-!
# GC blueprint, Chapter 3: shrinking a compact factor

This file formalizes MC16.  The product carries the Pythagorean metric

`sqrt (d_Y(y,y')^2 + t^2 d_F(a,a')^2)`

obtained by combining the rescaled second factor with the `L²` product
metric.  The graph of projection onto `Y` is an explicit correspondence of
distortion at most `t * diam F`.
-/

open Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- The Pythagorean product of `Y` with a copy of `F` scaled by `t`. -/
abbrev ShrinkingProduct (t : MetricScale) (Y F : Type*) :=
  WithLp 2 (Y × RescaledMetric t F)

instance shrinkingProductCompactSpace
    {t : MetricScale} {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F]
    [CompactSpace Y] [CompactSpace F] : CompactSpace (ShrinkingProduct t Y F) :=
  (WithLp.homeomorphProd 2 Y (RescaledMetric t F)).symm.compactSpace

instance shrinkingProductNonempty
    {t : MetricScale} {Y F : Type*} [Nonempty Y] [Nonempty F] :
    Nonempty (ShrinkingProduct t Y F) :=
  ⟨WithLp.toLp 2
    (Classical.choice ‹Nonempty Y›,
      RescaledMetric.mk (κ := t) (Classical.choice ‹Nonempty F›))⟩

/-- Projection from the shrinking product onto its unscaled factor. -/
def shrinkingProductProjection
    {t : MetricScale} {Y F : Type*} : ShrinkingProduct t Y F → Y :=
  WithLp.fst

@[simp] theorem shrinkingProductProjection_toLp
    {t : MetricScale} {Y F : Type*} (y : Y) (a : F) :
    shrinkingProductProjection
      (WithLp.toLp 2 (y, RescaledMetric.mk (κ := t) a) : ShrinkingProduct t Y F) = y :=
  rfl

/-- The graph of projection is a correspondence because the compact factor
is nonempty. -/
def shrinkingFactorCorrespondence
    {t : MetricScale} {Y F : Type*} [Nonempty F] :
    MetricCorrespondence (ShrinkingProduct t Y F) Y where
  rel := Set.range fun x ↦ (x, shrinkingProductProjection x)
  left_total x := ⟨shrinkingProductProjection x, Set.mem_range_self x⟩
  right_total y := by
    let a : F := Classical.choice ‹Nonempty F›
    let x : ShrinkingProduct t Y F :=
      WithLp.toLp 2 (y, RescaledMetric.mk (κ := t) a)
    exact ⟨x, ⟨x, rfl⟩⟩

/-- The `L²` product used for MC16 has exactly the printed Pythagorean
distance formula. -/
theorem shrinkingProduct_dist_eq
    {t : MetricScale} {Y F : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace F]
    (x x' : ShrinkingProduct t Y F) :
    dist x x' = Real.sqrt
      (dist x.fst x'.fst ^ 2 +
        ((t : ℝ) * dist (RescaledMetric.unmk x.snd) (RescaledMetric.unmk x'.snd)) ^ 2) := by
  rw [WithLp.prod_dist_eq_add (p := (2 : ℝ≥0∞)) (by norm_num)]
  norm_num [Real.rpow_natCast, ← Real.sqrt_eq_rpow]

/-- Projection changes every pairwise distance by at most the diameter of
the shrunken factor. -/
theorem shrinkingProductProjection_distortion_le
    {t : MetricScale} {Y F : Type*} [PseudoMetricSpace Y] [MetricSpace F]
    [CompactSpace F] (x x' : ShrinkingProduct t Y F) :
    |dist x x' - dist (shrinkingProductProjection x) (shrinkingProductProjection x')| ≤
      (t : ℝ) * Metric.diam (Set.univ : Set F) := by
  let u : ℝ := dist x.fst x'.fst
  let v : ℝ := dist x.snd x'.snd
  have hu : 0 ≤ u := dist_nonneg
  have hv : 0 ≤ v := dist_nonneg
  have hu_root : u ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg v]
  have hroot_add : Real.sqrt (u ^ 2 + v ^ 2) ≤ u + v := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg u, sq_nonneg v]
  have hvdiam : v ≤ (t : ℝ) * Metric.diam (Set.univ : Set F) := by
    change (t : ℝ) * dist (RescaledMetric.unmk x.snd) (RescaledMetric.unmk x'.snd) ≤ _
    apply mul_le_mul_of_nonneg_left _ t.pos.le
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (Set.mem_univ _) (Set.mem_univ _)
  rw [shrinkingProduct_dist_eq]
  change |Real.sqrt (u ^ 2 + v ^ 2) - u| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hu_root)]
  linarith

/-- The projection correspondence has real distortion at most
`t * diam F`. -/
theorem shrinkingFactorCorrespondence_realDistortion_le
    {t : MetricScale} {Y F : Type*} [MetricSpace Y] [MetricSpace F]
    [CompactSpace Y] [CompactSpace F] [Nonempty F] :
    (shrinkingFactorCorrespondence (t := t) (Y := Y) (F := F)).realDistortion ≤
      (t : ℝ) * Metric.diam (Set.univ : Set F) := by
  apply ENNReal.toReal_le_of_le_ofReal
  · exact mul_nonneg t.pos.le Metric.diam_nonneg
  · apply iSup_le
    rintro ⟨_, x, rfl⟩
    apply iSup_le
    rintro ⟨_, x', rfl⟩
    apply ENNReal.ofReal_le_ofReal
    exact shrinkingProductProjection_distortion_le x x'

/-- MC16: shrinking a nonempty compact factor gives the exact printed
Gromov--Hausdorff upper bound. -/
theorem compactGHDist_shrinkingProduct_le
    {t : MetricScale} {Y F : Type*} [MetricSpace Y] [MetricSpace F]
    [CompactSpace Y] [CompactSpace F] [Nonempty Y] [Nonempty F] :
    compactGHDist (ShrinkingProduct t Y F) Y ≤
      (1 / 2 : ℝ) * (t : ℝ) * Metric.diam (Set.univ : Set F) := by
  calc
    compactGHDist (ShrinkingProduct t Y F) Y ≤
        (1 / 2 : ℝ) *
          (shrinkingFactorCorrespondence (t := t) (Y := Y) (F := F)).realDistortion :=
      compactGHDist_le_half_realDistortion
        (shrinkingFactorCorrespondence (t := t) (Y := Y) (F := F))
    _ ≤ (1 / 2 : ℝ) * ((t : ℝ) * Metric.diam (Set.univ : Set F)) :=
      mul_le_mul_of_nonneg_left shrinkingFactorCorrespondence_realDistortion_le (by positivity)
    _ = (1 / 2 : ℝ) * (t : ℝ) * Metric.diam (Set.univ : Set F) := by ring

end

end Poincare.Geometrization.Chapter03
