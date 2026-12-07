-- Adapted from LOT tree oai_304_hilbert_smith, obligation o204, session x0733,
-- commit 6659a03, Submission/Obl/hs304_local_ball_dual_interior_constant/Hemispheres.lean.
-- This helper was offered for adaptation in the 2026-10-26T10:37Z post on o204.
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
import Submission.Lib.HS304SheafWitt.Basic

/-!
The private hemisphere radius, point, tail and their norm identities are adapted
from LeanPool.HopfProblem, files Recognition/Smale2.lean (Smale.Hemisphere,
lines 3951-4023) and Recognition/Smale10.lean (Smale.Hemisphere, lines 2433-2482).
The closed hemisphere homeomorphisms and closed-cover interface are supplied here.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder.Hemispheres

open TopologicalSpace CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Ball (n : ℕ) := (TestSpace.closedBall n).top
abbrev Sphere (n : ℕ) := (TestSpace.sphere n).top

def radius {n : ℕ} (x : Ball n) : ℝ := Real.sqrt (1 - ‖x.val‖ ^ 2)

lemma radius_sq {n : ℕ} (x : Ball n) : radius x ^ 2 = 1 - ‖x.val‖ ^ 2 := by
  apply Real.sq_sqrt
  have hx : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  nlinarith [norm_nonneg x.val]

def vector {n : ℕ} (b : Bool) (x : Ball n) : E (n + 1) :=
  WithLp.toLp 2 (Fin.cons (if b then radius x else -radius x) x.val)

lemma vector_zero {n : ℕ} (b : Bool) (x : Ball n) :
    vector b x 0 = if b then radius x else -radius x := rfl

lemma vector_succ {n : ℕ} (b : Bool) (x : Ball n) (i : Fin n) :
    vector b x i.succ = x.val i := rfl

lemma vector_norm_sq {n : ℕ} (b : Bool) (x : Ball n) : ‖vector b x‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [vector_zero, vector_succ]
  rw [← EuclideanSpace.real_norm_sq_eq]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_sq] <;> rw [radius_sq] <;> ring

def point {n : ℕ} (b : Bool) (x : Ball n) : Sphere n :=
  ⟨vector b x, by
    rw [mem_sphere_zero_iff_norm]
    have h := vector_norm_sq b x
    nlinarith [norm_nonneg (vector b x)]⟩

lemma point_zero {n : ℕ} (b : Bool) (x : Ball n) :
    (point b x).val 0 = if b then radius x else -radius x := rfl

lemma continuous_radius {n : ℕ} : Continuous (radius (n := n)) := by
  unfold radius
  fun_prop

lemma continuous_vector {n : ℕ} (b : Bool) : Continuous (vector (n := n) b) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · cases b
    · exact continuous_radius.neg
    · exact continuous_radius
  · exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp continuous_subtype_val

lemma continuous_point {n : ℕ} (b : Bool) : Continuous (point (n := n) b) :=
  (continuous_vector b).subtype_mk _

def tail {n : ℕ} (y : Sphere n) : E n :=
  WithLp.toLp 2 (fun i => y.val i.succ)

lemma head_sq_add_tail_norm_sq {n : ℕ} (y : Sphere n) : y.val 0 ^ 2 + ‖tail y‖ ^ 2 = 1 := by
  have hy : ‖y.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp y.property]; exact one_pow 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] at hy
  rw [EuclideanSpace.real_norm_sq_eq]
  exact hy

lemma tail_mem_ball {n : ℕ} (y : Sphere n) : tail y ∈ Metric.closedBall (0 : E n) 1 := by
  rw [mem_closedBall_zero_iff]
  have hy := head_sq_add_tail_norm_sq y
  nlinarith [sq_nonneg (y.val 0), norm_nonneg (tail y)]

def disk {n : ℕ} (y : Sphere n) : Ball n := ⟨tail y, tail_mem_ball y⟩

lemma radius_disk {n : ℕ} (y : Sphere n) : radius (disk y) = |y.val 0| := by
  have hy := head_sq_add_tail_norm_sq y
  have hs : 1 - ‖tail y‖ ^ 2 = y.val 0 ^ 2 := by linarith
  change Real.sqrt (1 - ‖tail y‖ ^ 2) = _
  rw [hs, Real.sqrt_sq_eq_abs]

lemma point_disk_of_nonneg {n : ℕ} (y : Sphere n) (hy : 0 ≤ y.val 0) :
    point true (disk y) = y := by
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [point_zero, radius_disk, abs_of_nonneg hy]
  · rfl

lemma point_disk_of_nonpos {n : ℕ} (y : Sphere n) (hy : y.val 0 ≤ 0) :
    point false (disk y) = y := by
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [point_zero, radius_disk, abs_of_nonpos hy]
  · rfl

lemma continuous_tail {n : ℕ} : Continuous (tail (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (PiLp.continuous_apply 2 _ i.succ).comp continuous_subtype_val)

lemma continuous_disk {n : ℕ} : Continuous (disk (n := n)) :=
  continuous_tail.subtype_mk _

def upper (n : ℕ) : Set (Sphere n) := {y | 0 ≤ y.val 0}
def lower (n : ℕ) : Set (Sphere n) := {y | y.val 0 ≤ 0}

lemma upper_closed (n : ℕ) : IsClosed (upper n) :=
  isClosed_le continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) 0).comp continuous_subtype_val)

lemma lower_closed (n : ℕ) : IsClosed (lower n) :=
  isClosed_le
    ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) 0).comp continuous_subtype_val) continuous_const

lemma cover (n : ℕ) : upper n ∪ lower n = Set.univ := by
  ext y
  exact iff_true_intro (le_total 0 (y.val 0))

/-- Each closed hemisphere is an actual compact ball. -/
def upperHomeomorph (n : ℕ) : Ball n ≃ₜ upper n where
  toFun x := ⟨point true x, Real.sqrt_nonneg _⟩
  invFun y := disk y.val
  left_inv x := by apply Subtype.ext; ext i; rfl
  right_inv y := Subtype.ext (point_disk_of_nonneg y.val y.property)
  continuous_toFun := (continuous_point true).subtype_mk _
  continuous_invFun := continuous_disk.comp continuous_subtype_val

def lowerHomeomorph (n : ℕ) : Ball n ≃ₜ lower n where
  toFun x := ⟨point false x, neg_nonpos.mpr (Real.sqrt_nonneg _)⟩
  invFun y := disk y.val
  left_inv x := by apply Subtype.ext; ext i; rfl
  right_inv y := Subtype.ext (point_disk_of_nonpos y.val y.property)
  continuous_toFun := (continuous_point false).subtype_mk _
  continuous_invFun := continuous_disk.comp continuous_subtype_val

lemma radius_boundary {n : ℕ} (x : ↥(Metric.sphere (0 : E n) 1)) :
    radius (⟨x.val, Metric.sphere_subset_closedBall x.property⟩ : Ball n) = 0 := by
  simp [radius, mem_sphere_zero_iff_norm.mp x.property]

/-- The intersection of the hemispheres is the lower-dimensional sphere,
including the empty sphere in zero ambient dimensions. -/
def equatorHomeomorph (n : ℕ) :
    ↥(Metric.sphere (0 : E n) 1) ≃ₜ ↥(upper n ∩ lower n) where
  toFun x := ⟨point true ⟨x.val, Metric.sphere_subset_closedBall x.property⟩, by
    constructor
    · change (0 : ℝ) ≤ radius (⟨x.val, Metric.sphere_subset_closedBall x.property⟩ : Ball n)
      simp only [radius_boundary, le_refl]
    · change radius (⟨x.val, Metric.sphere_subset_closedBall x.property⟩ : Ball n) ≤ (0 : ℝ)
      simp only [radius_boundary, le_refl]⟩
  invFun y := ⟨tail y.val, by
    rw [mem_sphere_zero_iff_norm]
    have h0 : y.val.val 0 = 0 := le_antisymm y.property.2 y.property.1
    have hy := head_sq_add_tail_norm_sq y.val
    rw [h0] at hy
    nlinarith [norm_nonneg (tail y.val)]⟩
  left_inv x := by apply Subtype.ext; ext i; rfl
  right_inv y := by
    apply Subtype.ext
    exact point_disk_of_nonneg y.val y.property.1
  continuous_toFun :=
    ((continuous_point true).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_tail.comp continuous_subtype_val).subtype_mk _

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder.Hemispheres
