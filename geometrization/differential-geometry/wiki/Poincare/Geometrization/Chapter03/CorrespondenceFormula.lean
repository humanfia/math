module

public import Poincare.Geometrization.Chapter03.Correspondence

@[expose] public section

/-!
# GC blueprint, Chapter 3: the correspondence formula

This file proves the source-qualified theorem at line 927: compact
Gromov--Hausdorff distance is half the infimum of correspondence
distortions.  The converse construction uses mathlib's approximate gluing
metric on `X ⊕ Y`, which is the disjoint-union metric described in the
blueprint proof.
-/

open Set Sum
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- The full relation is a correspondence between nonempty types. -/
def MetricCorrespondence.univ
    (X Y : Type*) [Nonempty X] [Nonempty Y] : MetricCorrespondence X Y where
  rel := Set.univ
  left_total x := ⟨Classical.choice ‹Nonempty Y›, Set.mem_univ _⟩
  right_total y := ⟨Classical.choice ‹Nonempty X›, Set.mem_univ _⟩

/-- Every pair in a relation contributes a term bounded by its extended
distortion. -/
theorem relationDistortion_term_le
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) (p q : R) :
    ENNReal.ofReal |dist p.1.1 q.1.1 - dist p.1.2 q.1.2| ≤
      relationDistortion R := by
  exact le_iSup_of_le p (le_iSup_of_le q le_rfl)

/-- On compact spaces every correspondence has finite distortion. -/
theorem MetricCorrespondence.distortion_le_diam_add
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (R : MetricCorrespondence X Y) :
    R.distortion ≤ ENNReal.ofReal
      (Metric.diam (Set.univ : Set X) + Metric.diam (Set.univ : Set Y)) := by
  apply iSup_le
  rintro ⟨⟨x, y⟩, hxy⟩
  apply iSup_le
  rintro ⟨⟨x', y'⟩, hx'y'⟩
  apply ENNReal.ofReal_le_ofReal
  have hX : dist x x' ≤ Metric.diam (Set.univ : Set X) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hY : dist y y' ≤ Metric.diam (Set.univ : Set Y) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ dist x x' from dist_nonneg,
    show 0 ≤ dist y y' from dist_nonneg]

/-- Finiteness of correspondence distortion on compact spaces. -/
theorem MetricCorrespondence.distortion_ne_top
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (R : MetricCorrespondence X Y) :
    R.distortion ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top R.distortion_le_diam_add

/-- Real-valued distortion for correspondences between compact metric
spaces.  The preceding theorem shows that no information is lost by taking
`toReal`. -/
def MetricCorrespondence.realDistortion
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : MetricCorrespondence X Y) : ℝ :=
  R.distortion.toReal

theorem MetricCorrespondence.realDistortion_nonneg
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : MetricCorrespondence X Y) : 0 ≤ R.realDistortion :=
  ENNReal.toReal_nonneg

/-- Each pointwise distance error is bounded by real distortion on compact
spaces. -/
theorem MetricCorrespondence.abs_dist_sub_dist_le_realDistortion
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y]
    (R : MetricCorrespondence X Y) (p q : R.rel) :
    |dist p.1.1 q.1.1 - dist p.1.2 q.1.2| ≤ R.realDistortion := by
  exact (ENNReal.ofReal_le_iff_le_toReal R.distortion_ne_top).mp
    (relationDistortion_term_le R.rel p q)

/-- A correspondence of real distortion `D` produces, by approximate
gluing, a common ambient metric space at Hausdorff distance at most `D / 2`.
-/
theorem compactGHDist_le_half_realDistortion
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (R : MetricCorrespondence X Y) :
    compactGHDist X Y ≤ (1 / 2 : ℝ) * R.realDistortion := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have hcpos : 0 < c :=
    lt_of_le_of_lt (mul_nonneg (by positivity) R.realDistortion_nonneg) hc
  let Φ : R.rel → X := fun p ↦ p.1.1
  let Ψ : R.rel → Y := fun p ↦ p.1.2
  letI : Nonempty R.rel := by
    let x : X := Classical.choice ‹Nonempty X›
    obtain ⟨y, hxy⟩ := R.left_total x
    exact ⟨⟨(x, y), hxy⟩⟩
  have hdist (p q : R.rel) :
      |dist (Φ p) (Φ q) - dist (Ψ p) (Ψ q)| ≤ 2 * c := by
    apply (R.abs_dist_sub_dist_le_realDistortion p q).trans
    linarith
  letI : MetricSpace (X ⊕ Y) :=
    Metric.glueMetricApprox Φ Ψ c hcpos hdist
  have hi : Isometry (Sum.inl : X → X ⊕ Y) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  have hj : Isometry (Sum.inr : Y → X ⊕ Y) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  refine (compactGHDist_le_ambientHausdorff hi hj).trans ?_
  apply Metric.hausdorffDist_le_of_mem_dist hcpos.le
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hxy⟩ := R.left_total x
    let p : R.rel := ⟨(x, y), hxy⟩
    refine ⟨Sum.inr y, ⟨y, rfl⟩, ?_⟩
    exact le_of_eq (Metric.glueDist_glued_points Φ Ψ c p)
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hxy⟩ := R.right_total y
    let p : R.rel := ⟨(x, y), hxy⟩
    refine ⟨Sum.inl x, ⟨x, rfl⟩, ?_⟩
    rw [dist_comm]
    exact le_of_eq (Metric.glueDist_glued_points Φ Ψ c p)

/-- The correspondence obtained by pairing points whose distance in the
optimal GH coupling is at most the GH distance. -/
def optimalCorrespondence
    (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    MetricCorrespondence X Y where
  rel := {p | dist (GromovHausdorff.optimalGHInjl X Y p.1)
    (GromovHausdorff.optimalGHInjr X Y p.2) ≤ compactGHDist X Y}
  left_total x := by
    let A : Set (GromovHausdorff.OptimalGHCoupling X Y) :=
      Set.range (GromovHausdorff.optimalGHInjl X Y)
    let B : Set (GromovHausdorff.OptimalGHCoupling X Y) :=
      Set.range (GromovHausdorff.optimalGHInjr X Y)
    have hA : IsCompact A := isCompact_range
      (GromovHausdorff.isometry_optimalGHInjl X Y).continuous
    have hB : IsCompact B := isCompact_range
      (GromovHausdorff.isometry_optimalGHInjr X Y).continuous
    have hfinite : Metric.hausdorffEDist A B ≠ ∞ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (Set.range_nonempty _) (Set.range_nonempty _) hA.isBounded hB.isBounded
    obtain ⟨z, hzB, hz⟩ := hB.exists_infDist_eq_dist
      (Set.range_nonempty _) (GromovHausdorff.optimalGHInjl X Y x)
    obtain ⟨y, rfl⟩ := hzB
    refine ⟨y, ?_⟩
    calc
      dist (GromovHausdorff.optimalGHInjl X Y x)
          (GromovHausdorff.optimalGHInjr X Y y) =
          Metric.infDist (GromovHausdorff.optimalGHInjl X Y x) B := hz.symm
      _ ≤ Metric.hausdorffDist A B :=
        Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self x) hfinite
      _ = compactGHDist X Y := by
        simpa only [A, B, compactGHDist] using
          GromovHausdorff.hausdorffDist_optimal (X := X) (Y := Y)
  right_total y := by
    let A : Set (GromovHausdorff.OptimalGHCoupling X Y) :=
      Set.range (GromovHausdorff.optimalGHInjl X Y)
    let B : Set (GromovHausdorff.OptimalGHCoupling X Y) :=
      Set.range (GromovHausdorff.optimalGHInjr X Y)
    have hA : IsCompact A := isCompact_range
      (GromovHausdorff.isometry_optimalGHInjl X Y).continuous
    have hB : IsCompact B := isCompact_range
      (GromovHausdorff.isometry_optimalGHInjr X Y).continuous
    have hfinite : Metric.hausdorffEDist B A ≠ ∞ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (Set.range_nonempty _) (Set.range_nonempty _) hB.isBounded hA.isBounded
    obtain ⟨z, hzA, hz⟩ := hA.exists_infDist_eq_dist
      (Set.range_nonempty _) (GromovHausdorff.optimalGHInjr X Y y)
    obtain ⟨x, rfl⟩ := hzA
    refine ⟨x, ?_⟩
    change dist (GromovHausdorff.optimalGHInjl X Y x)
      (GromovHausdorff.optimalGHInjr X Y y) ≤ compactGHDist X Y
    rw [dist_comm]
    calc
      dist (GromovHausdorff.optimalGHInjr X Y y)
          (GromovHausdorff.optimalGHInjl X Y x) =
          Metric.infDist (GromovHausdorff.optimalGHInjr X Y y) A := hz.symm
      _ ≤ Metric.hausdorffDist B A :=
        Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self y) hfinite
      _ = compactGHDist X Y := by
        rw [Metric.hausdorffDist_comm]
        simpa only [A, B, compactGHDist] using
          GromovHausdorff.hausdorffDist_optimal (X := X) (Y := Y)

/-- The optimal-coupling correspondence has distortion at most twice the
Gromov--Hausdorff distance. -/
theorem optimalCorrespondence_realDistortion_le
    (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    (optimalCorrespondence X Y).realDistortion ≤ 2 * compactGHDist X Y := by
  apply ENNReal.toReal_le_of_le_ofReal
  · exact mul_nonneg (by norm_num) (by
      unfold compactGHDist GromovHausdorff.ghDist
      exact dist_nonneg)
  · apply iSup_le
    rintro ⟨⟨x, y⟩, hxy⟩
    apply iSup_le
    rintro ⟨⟨x', y'⟩, hx'y'⟩
    apply ENNReal.ofReal_le_ofReal
    let i := GromovHausdorff.optimalGHInjl X Y
    let j := GromovHausdorff.optimalGHInjr X Y
    have hi := GromovHausdorff.isometry_optimalGHInjl X Y
    have hj := GromovHausdorff.isometry_optimalGHInjr X Y
    change dist (i x) (j y) ≤ compactGHDist X Y at hxy
    change dist (i x') (j y') ≤ compactGHDist X Y at hx'y'
    calc
      |dist x x' - dist y y'| = |dist (i x) (i x') - dist (j y) (j y')| := by
        rw [hi.dist_eq, hj.dist_eq]
      _ ≤ dist (i x) (j y) + dist (i x') (j y') := by
        rw [abs_le]
        constructor
        · have h := dist_triangle4 (j y) (i x) (i x') (j y')
          rw [dist_comm (j y) (i x)] at h
          linarith
        · have h := dist_triangle4 (i x) (j y) (j y') (i x')
          rw [dist_comm (j y') (i x')] at h
          linarith
      _ ≤ compactGHDist X Y + compactGHDist X Y := add_le_add hxy hx'y'
      _ = 2 * compactGHDist X Y := by ring

/-- The infimum of real distortions over all correspondences. -/
def correspondenceInfDistortion
    (X : Type*) [PseudoMetricSpace X]
    (Y : Type*) [PseudoMetricSpace Y] : ℝ :=
  ⨅ R : MetricCorrespondence X Y, R.realDistortion

/-- **Correspondence formula.** For nonempty compact metric spaces, compact
Gromov--Hausdorff distance is half the infimum of correspondence
distortions. -/
theorem compactGHDist_eq_half_inf_correspondenceDistortion
    (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    compactGHDist X Y = (1 / 2 : ℝ) * correspondenceInfDistortion X Y := by
  letI : Nonempty (MetricCorrespondence X Y) :=
    ⟨MetricCorrespondence.univ X Y⟩
  apply le_antisymm
  · rw [correspondenceInfDistortion, Real.mul_iInf_of_nonneg (by positivity)]
    exact le_ciInf fun R ↦ compactGHDist_le_half_realDistortion R
  · let R := optimalCorrespondence X Y
    have hbdd : BddBelow
        (Set.range fun Q : MetricCorrespondence X Y ↦ Q.realDistortion) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨Q, rfl⟩
      exact Q.realDistortion_nonneg
    calc
      (1 / 2 : ℝ) * correspondenceInfDistortion X Y ≤
          (1 / 2 : ℝ) * R.realDistortion := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact ciInf_le hbdd R
      _ ≤ (1 / 2 : ℝ) * (2 * compactGHDist X Y) :=
        mul_le_mul_of_nonneg_left (optimalCorrespondence_realDistortion_le X Y) (by positivity)
      _ = compactGHDist X Y := by ring

end

end Poincare.Geometrization.Chapter03
