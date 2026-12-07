module

public import Poincare.Geometrization.Chapter03.PointedPrecompactness

@[expose] public section

/-!
# GC blueprint, Chapter 3: transfer of approximate midpoints

This file formalizes MC21.  A pointed approximation from a length space is
used only on a padded closed ball.  A near-minimizing source curve is
reparameterized at controlled speed, and its parameter midpoint is mapped to
an approximate midpoint in the target.  No continuity of the approximation
map is required.
-/

open Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- The scale containing the target basepoint and the two requested
endpoints in MC21. -/
def midpointTransferScale
    {Y : Type*} [PseudoMetricSpace Y] (q a b : Y) : ℝ :=
  max 1 (max (dist q a) (dist q b))

/-- The padded source radius used in MC21. -/
def midpointTransferRadius
    {Y : Type*} [PseudoMetricSpace Y] (q a b : Y) : ℝ :=
  4 * midpointTransferScale q a b + 4

/-- **MC21, midpoint transfer on a padded domain.**

If a sufficiently accurate pointed closed-ball approximation has length-space
source, every pair of target points has an approximate midpoint.  The proof
uses the map only at the two coverage witnesses and at the midpoint of a
near-minimizing source curve; in particular, the map need not be continuous.
-/
theorem midpoint_transfer_on_padded_domain
    {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
    (hZ : IsMetricLengthSpace Z) (o : Z) (q a b : Y)
    {ε : ℝ} (hεquarter : ε < 1 / 4)
    (A : ClosedBallApproximation o q (midpointTransferRadius q a b) ε) :
    ∃ z : Y,
      dist a z < dist a b / 2 + 4 * ε ∧
      dist b z < dist a b / 2 + 4 * ε := by
  let M : ℝ := midpointTransferScale q a b
  let R : ℝ := midpointTransferRadius q a b
  have hM_one : 1 ≤ M := by
    exact le_max_left _ _
  have hqaM : dist q a ≤ M := by
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hqbM : dist q b ≤ M := by
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hR : R = 4 * M + 4 := by
    rfl
  have ha_target : a ∈ Metric.closedBall q (R - ε) := by
    rw [Metric.mem_closedBall]
    rw [dist_comm]
    linarith
  have hb_target : b ∈ Metric.closedBall q (R - ε) := by
    rw [Metric.mem_closedBall]
    rw [dist_comm]
    linarith
  obtain ⟨a', ha'⟩ := A.covers a (by simpa [R] using ha_target)
  obtain ⟨b', hb'⟩ := A.covers b (by simpa [R] using hb_target)
  have ha'_radial := A.basepoint_distortion a'
  have hb'_radial := A.basepoint_distortion b'
  rw [abs_lt] at ha'_radial hb'_radial
  have hqa_map : dist q (A.map a') ≤ dist q a + dist a (A.map a') :=
    dist_triangle _ _ _
  have hqb_map : dist q (A.map b') ≤ dist q b + dist b (A.map b') :=
    dist_triangle _ _ _
  have ha'_radius : dist o (a' : Z) < M + 2 * ε := by
    linarith
  have hb'_radius : dist o (b' : Z) < M + 2 * ε := by
    linarith
  have hmap_pair :
      dist (A.map a') (A.map b') ≤
        dist (A.map a') a + dist a b + dist b (A.map b') := by
    calc
      dist (A.map a') (A.map b') ≤
          dist (A.map a') a + dist a (A.map b') := dist_triangle _ _ _
      _ ≤ dist (A.map a') a + (dist a b + dist b (A.map b')) := by
        gcongr
        exact dist_triangle _ _ _
      _ = dist (A.map a') a + dist a b + dist b (A.map b') := by ring
  have hab_distortion := A.distortion a' b'
  rw [abs_lt] at hab_distortion
  have hab_source : dist (a' : Z) (b' : Z) < dist a b + 3 * ε := by
    have ha'_symm : dist (A.map a') a < ε := by simpa only [dist_comm] using ha'
    linarith
  obtain ⟨γ, hγ_cont, hγ_joins, hγ_lt⟩ :=
    hZ.exists_curve_length_lt (a' : Z) (b' : Z) A.error_pos
  have hγ_finite : curveLength γ ≠ ∞ := ne_top_of_lt hγ_lt
  obtain ⟨η, hη_joins, hη_lipschitz⟩ :=
    γ.exists_lipschitz_reparameterization hγ_cont hγ_finite
  have hlength_source :
      (curveLength γ).toReal < dist (a' : Z) (b' : Z) + ε :=
    ENNReal.toReal_lt_of_lt_ofReal hγ_lt
  have hlength : (curveLength γ).toReal < dist a b + 4 * ε := by
    linarith
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let tm : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hdist_left :
      dist (a' : Z) (η tm) ≤ (curveLength γ).toReal / 2 := by
    have h := hη_lipschitz.dist_le_mul t0 tm
    have hη0 : η t0 = (a' : Z) := by
      calc
        η t0 = γ t0 := by simpa [t0] using hη_joins.1
        _ = (a' : Z) := by simpa [t0] using hγ_joins.1
    rw [hη0] at h
    have htm : dist t0 tm = (1 : ℝ) / 2 := by
      change dist (0 : ℝ) (1 / 2 : ℝ) = 1 / 2
      norm_num [Real.dist_eq]
    rw [htm] at h
    simp only [ENNReal.coe_toNNReal_eq_toReal] at h
    convert h using 1 <;> ring
  have hdist_right :
      dist (b' : Z) (η tm) ≤ (curveLength γ).toReal / 2 := by
    have h := hη_lipschitz.dist_le_mul t1 tm
    have hη1 : η t1 = (b' : Z) := by
      calc
        η t1 = γ t1 := by simpa [t1] using hη_joins.2
        _ = (b' : Z) := by simpa [t1] using hγ_joins.2
    rw [hη1] at h
    have htm : dist t1 tm = (1 : ℝ) / 2 := by
      change dist (1 : ℝ) (1 / 2 : ℝ) = 1 / 2
      norm_num [Real.dist_eq]
    rw [htm] at h
    simp only [ENNReal.coe_toNNReal_eq_toReal] at h
    convert h using 1 <;> ring
  have hdist_left_lt : dist (a' : Z) (η tm) < dist a b / 2 + 2 * ε := by
    linarith
  have hdist_right_lt : dist (b' : Z) (η tm) < dist a b / 2 + 2 * ε := by
    linarith
  have habM : dist a b ≤ 2 * M := by
    have habq : dist a b ≤ dist a q + dist q b := dist_triangle _ _ _
    rw [dist_comm a q] at habq
    linarith
  have hmid_radius : dist o (η tm) < R := by
    have htri : dist o (η tm) ≤ dist o (a' : Z) + dist (a' : Z) (η tm) :=
      dist_triangle _ _ _
    rw [hR]
    linarith
  let z' : Metric.closedBall o (midpointTransferRadius q a b) :=
    ⟨η tm, Metric.mem_closedBall.mpr (by
      rw [dist_comm]
      simpa [R] using hmid_radius.le)⟩
  let z : Y := A.map z'
  refine ⟨z, ?_, ?_⟩
  · have hdistortion := A.distortion a' z'
    rw [abs_lt] at hdistortion
    have hmap : dist (A.map a') z < dist (a' : Z) (η tm) + ε := by
      dsimp only [z, z']
      linarith
    have htri : dist a z ≤ dist a (A.map a') + dist (A.map a') z :=
      dist_triangle _ _ _
    linarith
  · have hdistortion := A.distortion b' z'
    rw [abs_lt] at hdistortion
    have hmap : dist (A.map b') z < dist (b' : Z) (η tm) + ε := by
      dsimp only [z, z']
      linarith
    have htri : dist b z ≤ dist b (A.map b') + dist (A.map b') z :=
      dist_triangle _ _ _
    linarith

end

end Poincare.Geometrization.Chapter03
