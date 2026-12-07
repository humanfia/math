module

public import Poincare.Geometrization.Chapter03.CorrespondenceFormula

@[expose] public section

/-!
# GC blueprint, Chapter 3: global metric approximations

This file formalizes MC05 at source lines 959--984.  No continuity is
assumed: the data consist only of pairwise distance control and witnessed
density of the image.
-/

open Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- Changing both endpoints changes a distance by at most the sum of the
endpoint displacements. -/
theorem abs_dist_sub_dist_le_cross
    {Z : Type*} [PseudoMetricSpace Z] (a b c d : Z) :
    |dist a c - dist b d| ≤ dist a b + dist c d := by
  rw [abs_le]
  constructor
  · have h := dist_triangle4 b a c d
    rw [dist_comm b a] at h
    linarith
  · have h := dist_triangle4 a b d c
    rw [dist_comm d c] at h
    linarith

/-- A global `ε`-approximation in the sense of MC05: a possibly
discontinuous map with distortion at most `ε` and `ε`-dense image. -/
structure GlobalApproximation
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (ε : ℝ) where
  map : X → Y
  distortion : ∀ x x', |dist x x' - dist (map x) (map x')| ≤ ε
  covers : ∀ y, ∃ x, dist y (map x) ≤ ε

namespace GlobalApproximation

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {ε : ℝ} (a : GlobalApproximation (X := X) (Y := Y) ε)

/-- The relation used in the source proof pairs `x` with every point lying
within `ε` of `f x`. -/
def correspondence (hε : 0 ≤ ε) : MetricCorrespondence X Y where
  rel := {p | dist p.2 (a.map p.1) ≤ ε}
  left_total x := ⟨a.map x, by simpa using hε⟩
  right_total y := a.covers y

/-- The source relation has distortion at most `ε + 2ε = 3ε`. -/
theorem correspondence_realDistortion_le
    [CompactSpace X] [CompactSpace Y] (hε : 0 ≤ ε) :
    (a.correspondence hε).realDistortion ≤ 3 * ε := by
  apply ENNReal.toReal_le_of_le_ofReal
  · positivity
  · apply iSup_le
    rintro ⟨⟨x, y⟩, hxy⟩
    apply iSup_le
    rintro ⟨⟨x', y'⟩, hx'y'⟩
    change dist y (a.map x) ≤ ε at hxy
    change dist y' (a.map x') ≤ ε at hx'y'
    apply ENNReal.ofReal_le_ofReal
    calc
      |dist x x' - dist y y'| ≤
          |dist x x' - dist (a.map x) (a.map x')| +
            |dist (a.map x) (a.map x') - dist y y'| := by
              calc
                |dist x x' - dist y y'| =
                    |(dist x x' - dist (a.map x) (a.map x')) +
                      (dist (a.map x) (a.map x') - dist y y')| := by
                        rw [sub_add_sub_cancel]
                _ ≤ _ := abs_add_le _ _
      _ ≤ ε + (dist (a.map x) y + dist (a.map x') y') :=
        add_le_add (a.distortion x x')
          (abs_dist_sub_dist_le_cross (a.map x) y (a.map x') y')
      _ ≤ ε + (ε + ε) := by
        exact add_le_add le_rfl (add_le_add
          (by simpa only [dist_comm] using hxy)
          (by simpa only [dist_comm] using hx'y'))
      _ = 3 * ε := by ring

/-- The selected inverse witness supplied by the covering property. -/
def quasiInverse (y : Y) : X :=
  Classical.choose (a.covers y)

theorem quasiInverse_spec (y : Y) :
    dist y (a.map (a.quasiInverse y)) ≤ ε :=
  Classical.choose_spec (a.covers y)

/-- Forward after the selected inverse moves a point by at most `ε`. -/
theorem map_quasiInverse_close (y : Y) :
    dist (a.map (a.quasiInverse y)) y ≤ ε := by
  rw [dist_comm]
  exact a.quasiInverse_spec y

/-- The selected inverse has distortion at most `3ε`. -/
theorem quasiInverse_distortion (y y' : Y) :
    |dist (a.quasiInverse y) (a.quasiInverse y') - dist y y'| ≤ 3 * ε := by
  calc
    |dist (a.quasiInverse y) (a.quasiInverse y') - dist y y'| ≤
        |dist (a.quasiInverse y) (a.quasiInverse y') -
          dist (a.map (a.quasiInverse y)) (a.map (a.quasiInverse y'))| +
        |dist (a.map (a.quasiInverse y)) (a.map (a.quasiInverse y')) -
          dist y y'| := by
            calc
              |dist (a.quasiInverse y) (a.quasiInverse y') - dist y y'| =
                  |(dist (a.quasiInverse y) (a.quasiInverse y') -
                      dist (a.map (a.quasiInverse y)) (a.map (a.quasiInverse y'))) +
                    (dist (a.map (a.quasiInverse y)) (a.map (a.quasiInverse y')) -
                      dist y y')| := by
                        rw [sub_add_sub_cancel]
              _ ≤ _ := abs_add_le _ _
    _ ≤ ε +
        (dist (a.map (a.quasiInverse y)) y +
          dist (a.map (a.quasiInverse y')) y') :=
      add_le_add (a.distortion _ _)
        (abs_dist_sub_dist_le_cross
          (a.map (a.quasiInverse y)) y
          (a.map (a.quasiInverse y')) y')
    _ ≤ ε + (ε + ε) := by
      gcongr
      · exact a.map_quasiInverse_close y
      · exact a.map_quasiInverse_close y'
    _ = 3 * ε := by ring

/-- Reverse after forward moves a point by at most `2ε`. -/
theorem quasiInverse_map_close (x : X) :
    dist (a.quasiInverse (a.map x)) x ≤ 2 * ε := by
  have hcover := a.quasiInverse_spec (a.map x)
  have hdist := a.distortion (a.quasiInverse (a.map x)) x
  rw [abs_le] at hdist
  have hcover' :
      dist (a.map (a.quasiInverse (a.map x))) (a.map x) ≤ ε := by
    simpa only [dist_comm] using hcover
  linarith

end GlobalApproximation

/-- An MC05 approximation bounds compact GH distance by `3ε/2`. -/
theorem compactGHDist_le_three_halves_of_globalApproximation
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {ε : ℝ} (hε : 0 ≤ ε)
    (a : GlobalApproximation (X := X) (Y := Y) ε) :
    compactGHDist X Y ≤ (3 / 2 : ℝ) * ε := by
  calc
    compactGHDist X Y ≤
        (1 / 2 : ℝ) * (a.correspondence hε).realDistortion :=
      compactGHDist_le_half_realDistortion (a.correspondence hε)
    _ ≤ (1 / 2 : ℝ) * (3 * ε) :=
      mul_le_mul_of_nonneg_left (a.correspondence_realDistortion_le hε) (by positivity)
    _ = (3 / 2 : ℝ) * ε := by ring

/-- Conversely, `d_GH(X,Y) < a` yields a possibly discontinuous map with
distortion at most `2a` and `2a`-dense image. -/
theorem exists_globalApproximation_of_compactGHDist_lt
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {a : ℝ} (hGH : compactGHDist X Y < a) :
    ∃ f : X → Y,
      (∀ x x', |dist x x' - dist (f x) (f x')| ≤ 2 * a) ∧
      (∀ y, ∃ x, dist y (f x) ≤ 2 * a) := by
  let R := optimalCorrespondence X Y
  choose f hf using fun x ↦ R.left_total x
  have hR : R.realDistortion < 2 * a :=
    lt_of_le_of_lt (optimalCorrespondence_realDistortion_le X Y) (by linarith)
  refine ⟨f, ?_, ?_⟩
  · intro x x'
    let p : R.rel := ⟨(x, f x), hf x⟩
    let q : R.rel := ⟨(x', f x'), hf x'⟩
    exact (R.abs_dist_sub_dist_le_realDistortion p q).trans hR.le
  · intro y
    obtain ⟨x, hxy⟩ := R.right_total y
    let p : R.rel := ⟨(x, y), hxy⟩
    let q : R.rel := ⟨(x, f x), hf x⟩
    refine ⟨x, ?_⟩
    have h := R.abs_dist_sub_dist_le_realDistortion p q
    have : dist y (f x) ≤ R.realDistortion := by
      simpa only [p, q, dist_self, zero_sub, abs_neg, abs_dist] using h
    exact this.trans hR.le

end

end Poincare.Geometrization.Chapter03
