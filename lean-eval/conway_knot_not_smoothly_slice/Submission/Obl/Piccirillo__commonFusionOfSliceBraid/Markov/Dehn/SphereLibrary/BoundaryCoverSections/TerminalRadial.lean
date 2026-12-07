-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/TerminalRadial.lean.
-- Adapted from: here:o022
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module
public import Mathlib

@[expose] public section

/-! Adapted from LeanPool.HopfProblem, LeanPool/HopfProblem/Recognition/Smale9.lean.
Radial deformation of punctured real normed space onto its unit sphere. -/

open Set Function Metric Topology
open scoped ContinuousMap

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.PuncturedRadial

abbrev Space (N : Type*) [Zero N] :=
  { u : N // u ≠ 0 }

def direction {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (u : N) (hu : u ≠ 0) :
    Metric.sphere (0 : N) 1 := ⟨‖u‖⁻¹ • u, by simp [norm_smul, norm_ne_zero_iff.mpr hu]⟩

def toSphere {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    C(Space N, Metric.sphere (0 : N) 1) :=
  ⟨fun u => direction u.val u.property,
    ((continuous_subtype_val.norm.inv₀ (fun u => norm_ne_zero_iff.mpr u.property)).smul
          continuous_subtype_val).subtype_mk
      _⟩

def
    fromSphere {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (r : ℝ)
    (hr : 0 < r) : C(Metric.sphere (0 : N) 1, Space N) :=
  ⟨fun u => ⟨r • (u : N), smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere u)⟩,
    (continuous_const.smul continuous_subtype_val).subtype_mk _⟩

theorem toSphere_fromSphere {N : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] (r : ℝ) (hr : 0 < r) (u : Metric.sphere (0 : N) 1) :
    toSphere (fromSphere r hr u) = u := by
  apply Subtype.ext
  change ‖r • (u : N)‖⁻¹ • (r • (u : N)) = (u : N)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp u.property, mul_one,
    inv_smul_smul₀ hr.ne']

def
    blendVector {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (r : ℝ)
    (q : (unitInterval) × Space N) : N :=
  ((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (r / ‖q.2.val‖)) • q.2.val

theorem continuous_blendVector {N : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] (r : ℝ) : Continuous (blendVector (N := N) r) := by
  have ht : Continuous (fun q : (unitInterval) × Space N => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun q : (unitInterval) × Space N => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact
    ((continuous_const.sub ht).add
          (ht.mul
            (continuous_const.div hu.norm (fun q => norm_ne_zero_iff.mpr q.2.property)))).smul
      hu

theorem blendVector_ne_zero {N : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] (r : ℝ) (hr : 0 < r) (q : (unitInterval) × Space N) : blendVector r q ≠ 0 :=
  by
  have hu : 0 < ‖q.2.val‖ := norm_pos_iff.mpr q.2.property
  have hpos : 0 < (1 - (q.1 : ℝ)) + (q.1 : ℝ) * (r / ‖q.2.val‖) := by
    by_cases h : (q.1 : ℝ) = 1
    · simpa [h] using div_pos hr hu
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne q.1.property.2 h))
        (mul_nonneg q.1.property.1 (div_nonneg hr.le hu.le))
  exact smul_ne_zero hpos.ne' q.2.property

def
    deformation {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (r : ℝ)
    (hr : 0 < r) : (ContinuousMap.id (Space N)).Homotopy ((fromSphere r hr).comp toSphere)
    where
  toFun q := ⟨blendVector r q, blendVector_ne_zero r hr q⟩
  continuous_toFun := (continuous_blendVector r).subtype_mk _
  map_zero_left
    u := by
    apply Subtype.ext
    simp [blendVector]
  map_one_left
    u := by
    apply Subtype.ext
    simp [blendVector, fromSphere, toSphere, direction, div_eq_mul_inv,
      smul_smul]

def
    sphereHomotopyEquiv {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (r : ℝ) (hr : 0 < r) : Metric.sphere (0 : N) 1 ≃ₕ Space N
    where
  toFun := fromSphere r hr
  invFun := toSphere
  left_inv := by
    have heq : toSphere.comp (fromSphere r hr) = ContinuousMap.id (Metric.sphere (0 : N) 1) :=
      ContinuousMap.ext (toSphere_fromSphere r hr)
    rw [heq]
  right_inv := ⟨(deformation r hr).symm⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.PuncturedRadial
end
