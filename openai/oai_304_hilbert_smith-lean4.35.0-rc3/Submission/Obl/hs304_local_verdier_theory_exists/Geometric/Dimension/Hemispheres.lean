-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/Hemispheres.lean.
-- Original source attributions are retained below.
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Convex.Topology

/-!
Closed hemispheres and their equator, with the literal Euclidean topologies.
The square-root parametrization and tail formulas are adapted from private
LeanPool.HopfProblem declarations in Recognition/Smale2.lean (Smale.Hemisphere)
and Recognition/Smale10.lean (Smale.Hemisphere). These cannot be imported because
the declarations are private. The homeomorphisms and closed-cover API below
are built here from those formulas.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.Hemisphere

open Topology TopologicalSpace Metric

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Ball (n : ℕ) := Metric.closedBall (0 : E n) 1
abbrev Sphere (n : ℕ) := Metric.sphere (0 : E (n + 1)) 1

def radius {n : ℕ} (x : Ball n) : ℝ := Real.sqrt (1 - ‖(x : E n)‖ ^ 2)

theorem radius_sq {n : ℕ} (x : Ball n) : radius x ^ 2 = 1 - ‖(x : E n)‖ ^ 2 := by
  apply Real.sq_sqrt
  have hx : ‖(x : E n)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  nlinarith [norm_nonneg (x : E n)]

def vector {n : ℕ} (b : Bool) (x : Ball n) : E (n + 1) :=
  WithLp.toLp 2 (Fin.cons (if b then radius x else -radius x) (x : E n))

@[simp] theorem vector_zero {n : ℕ} (b : Bool) (x : Ball n) :
    vector b x 0 = if b then radius x else -radius x := rfl

@[simp] theorem vector_succ {n : ℕ} (b : Bool) (x : Ball n) (i : Fin n) :
    vector b x i.succ = (x : E n) i := rfl

theorem vector_norm_sq {n : ℕ} (b : Bool) (x : Ball n) : ‖vector b x‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [vector_zero, vector_succ]
  rw [← EuclideanSpace.real_norm_sq_eq]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_sq] <;> rw [radius_sq] <;> ring

def point {n : ℕ} (b : Bool) (x : Ball n) : Sphere n :=
  ⟨vector b x, by
    rw [mem_sphere_zero_iff_norm]
    have h := vector_norm_sq b x
    nlinarith [norm_nonneg (vector b x)]⟩

@[simp] theorem point_zero {n : ℕ} (b : Bool) (x : Ball n) :
    (point b x : E (n + 1)) 0 = if b then radius x else -radius x := rfl

theorem continuous_radius {n : ℕ} : Continuous (radius (n := n)) := by
  unfold radius
  fun_prop

theorem continuous_vector {n : ℕ} (b : Bool) : Continuous (vector (n := n) b) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · cases b
    · exact continuous_radius.neg
    · exact continuous_radius
  · exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp continuous_subtype_val

theorem continuous_point {n : ℕ} (b : Bool) : Continuous (point (n := n) b) :=
  (continuous_vector b).subtype_mk _

def tail {n : ℕ} (y : Sphere n) : E n :=
  WithLp.toLp 2 (fun i => (y : E (n + 1)) i.succ)

theorem head_sq_add_tail_norm_sq {n : ℕ} (y : Sphere n) :
    (y : E (n + 1)) 0 ^ 2 + ‖tail y‖ ^ 2 = 1 := by
  have hy : ‖(y : E (n + 1))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp y.property]
    exact one_pow 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] at hy
  rw [EuclideanSpace.real_norm_sq_eq]
  exact hy

theorem tail_mem_ball {n : ℕ} (y : Sphere n) : tail y ∈ Ball n := by
  rw [mem_closedBall_zero_iff]
  have hy := head_sq_add_tail_norm_sq y
  nlinarith [sq_nonneg ((y : E (n + 1)) 0), norm_nonneg (tail y)]

def disk {n : ℕ} (y : Sphere n) : Ball n := ⟨tail y, tail_mem_ball y⟩

theorem radius_disk {n : ℕ} (y : Sphere n) : radius (disk y) = |(y : E (n + 1)) 0| := by
  have hy := head_sq_add_tail_norm_sq y
  have hs : 1 - ‖tail y‖ ^ 2 = (y : E (n + 1)) 0 ^ 2 := by linarith
  change Real.sqrt (1 - ‖tail y‖ ^ 2) = _
  rw [hs, Real.sqrt_sq_eq_abs]

theorem point_disk_of_nonneg {n : ℕ} (y : Sphere n)
    (hy : 0 ≤ (y : E (n + 1)) 0) : point Bool.true (disk y) = y := by
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [radius_disk, abs_of_nonneg hy]
  · rfl

theorem point_disk_of_nonpos {n : ℕ} (y : Sphere n)
    (hy : (y : E (n + 1)) 0 ≤ 0) : point Bool.false (disk y) = y := by
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [radius_disk, abs_of_nonpos hy]
  · rfl

theorem continuous_tail {n : ℕ} : Continuous (tail (n := n)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
  apply continuous_pi
  intro i
  exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i.succ).comp
    continuous_subtype_val

theorem continuous_disk {n : ℕ} : Continuous (disk (n := n)) :=
  continuous_tail.subtype_mk _

/-- Either of the two closed hemispheres, using the first coordinate. -/
def cap (n : ℕ) (b : Bool) : Set (Sphere n) :=
  {y | if b then 0 ≤ (y : E (n + 1)) 0 else (y : E (n + 1)) 0 ≤ 0}

theorem cap_isClosed (n : ℕ) (b : Bool) : IsClosed (cap n b) := by
  have hc := (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) 0).comp
    (continuous_subtype_val : Continuous (Subtype.val : Sphere n → E (n + 1)))
  cases b
  · exact isClosed_le hc continuous_const
  · exact isClosed_le continuous_const hc

/-- Projection onto the final coordinates identifies a closed hemisphere
with the actual closed ball of one lower dimension. -/
def capHomeomorph (n : ℕ) (b : Bool) : Ball n ≃ₜ cap n b where
  toFun x := ⟨point b x, by
    cases b <;> simp [cap, radius, Real.sqrt_nonneg]⟩
  invFun y := disk y.val
  left_inv x := by
    apply Subtype.ext
    ext i
    rfl
  right_inv y := by
    apply Subtype.ext
    cases b
    · exact point_disk_of_nonpos y.val y.property
    · exact point_disk_of_nonneg y.val y.property
  continuous_toFun := (continuous_point b).subtype_mk _
  continuous_invFun := continuous_disk.comp continuous_subtype_val

/-- The equator is the intersection of the two closed hemispheres. -/
def equator (n : ℕ) : Set (Sphere n) := {y | (y : E (n + 1)) 0 = 0}

theorem cap_union (n : ℕ) : cap n true ∪ cap n false = Set.univ := by
  ext y
  simp only [cap, Bool.false_eq_true, ↓reduceIte, Set.mem_union,
    Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact le_total _ _

theorem cap_inter (n : ℕ) : cap n true ∩ cap n false = equator n := by
  ext y
  change (0 ≤ (y : E (n + 1)) 0 ∧ (y : E (n + 1)) 0 ≤ 0) ↔
    (y : E (n + 1)) 0 = 0
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

def boundaryBall {n : ℕ} (x : Metric.sphere (0 : E n) 1) : Ball n :=
  ⟨x.val, sphere_subset_closedBall x.property⟩

@[simp] theorem radius_boundary {n : ℕ} (x : Metric.sphere (0 : E n) 1) :
    radius (boundaryBall x) = 0 := by
  have hx := mem_sphere_zero_iff_norm.mp x.property
  simp [radius, boundaryBall, hx]

/-- The equator with its subspace topology is the lower-dimensional sphere.
The dimension-zero case identifies two empty spaces. -/
def equatorHomeomorph (n : ℕ) : Metric.sphere (0 : E n) 1 ≃ₜ equator n where
  toFun x := ⟨point true (boundaryBall x), by simp [equator]⟩
  invFun y := ⟨tail y.val, by
    rw [mem_sphere_zero_iff_norm]
    have hy := head_sq_add_tail_norm_sq y.val
    have hz : (y.val : E (n + 1)) 0 = 0 := y.property
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hy
    nlinarith [norm_nonneg (tail y.val)]⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    rfl
  right_inv y := by
    apply Subtype.ext
    apply point_disk_of_nonneg y.val
    rw [show (y.val : E (n + 1)) 0 = 0 from y.property]
  continuous_toFun := ((continuous_point true).comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_tail.comp continuous_subtype_val).subtype_mk _

theorem equator_isClosed (n : ℕ) : IsClosed (equator n) := by
  rw [← cap_inter]
  exact (cap_isClosed n true).inter (cap_isClosed n false)

/-- The center point of the actual closed unit ball. -/
def center (n : ℕ) : Ball n := ⟨0, mem_closedBall_self zero_le_one⟩

@[simp] theorem radius_center (n : ℕ) : radius (center n) = 1 := by
  simp [radius, center]

theorem point_center_ne (n : ℕ) : point true (center n) ≠ point false (center n) := by
  intro h
  have he := congrArg (fun y : Sphere n => (y : E (n + 1)) 0) h
  simp at he
  norm_num at he

/-- The zero-sphere consists precisely of its two signed points. -/
theorem zeroSphere_cases (y : Sphere 0) :
    y = point true (center 0) ∨ y = point false (center 0) := by
  have hd : disk y = center 0 := Subsingleton.elim _ _
  rcases le_total 0 ((y : E 1) 0) with h | h
  · left
    simpa only [hd] using (point_disk_of_nonneg y h).symm
  · right
    simpa only [hd] using (point_disk_of_nonpos y h).symm

theorem cap_preconnected (n : ℕ) (b : Bool) : IsPreconnected (cap n b) := by
  letI : ConnectedSpace (Ball n) := isConnected_iff_connectedSpace.mp
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, (convex_closedBall (0 : E n) 1).isPreconnected⟩
  letI : ConnectedSpace (cap n b) := (capHomeomorph n b).surjective.connectedSpace
    (capHomeomorph n b).continuous
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

/-- One of the two actual points of the equator in the circle cover. -/
def circleEquatorPoint (b : Bool) : ↥(cap 1 true ∩ cap 1 false) :=
  let y := equatorHomeomorph 1 (point b (center 0))
  ⟨y.val, by rw [cap_inter]; exact y.property⟩

theorem circleEquatorPoint_ne : circleEquatorPoint true ≠ circleEquatorPoint false := by
  intro h
  apply point_center_ne 0
  apply (equatorHomeomorph 1).injective
  apply Subtype.ext
  exact congrArg (fun z : ↥(cap 1 true ∩ cap 1 false) => z.val) h

theorem circleEquator_cases (z : ↥(cap 1 true ∩ cap 1 false)) :
    z = circleEquatorPoint true ∨ z = circleEquatorPoint false := by
  let y : equator 1 := ⟨z.val, by rw [← cap_inter]; exact z.property⟩
  have hf (b : Bool) (h : (equatorHomeomorph 1).symm y = point b (center 0)) :
      z = circleEquatorPoint b := by
    apply Subtype.ext
    change y.val = ((equatorHomeomorph 1) (point b (center 0))).val
    rw [← h, Homeomorph.apply_symm_apply]
  exact (zeroSphere_cases ((equatorHomeomorph 1).symm y)).imp (hf true) (hf false)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.Hemisphere
