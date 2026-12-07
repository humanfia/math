/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology4
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Faces

open Set Function Filter Manifold Topology Mathoverflow1973
open scoped BigOperators CategoryTheory ContinuousMap Pointwise

universe u v

noncomputable section
namespace Submission.Obl.Hurewicz__finiteFirstGroupThroughSix

-- Adapted from LeanPool.HopfProblem, Hurewicz/HigherHurewicz1.lean.

private def
    HigherHurewicz.SimplexGeometry.prefixMinimum {n : ℕ} (u : Fin n → (unitInterval)) (k : ℕ) :
    (unitInterval) :=
  (Finset.univ.filter fun i : Fin n => i.val < k).inf u

@[simp]
private theorem
    HigherHurewicz.SimplexGeometry.prefixMinimum_zero {n : ℕ} (u : Fin n → (unitInterval)) :
    prefixMinimum u 0 = 1 := by
  simp [prefixMinimum]
  rfl

private theorem HigherHurewicz.SimplexGeometry.prefixMinimum_antitone {n : ℕ}
    (u : Fin n → (unitInterval)) : Antitone (prefixMinimum u) := by
  intro k l hkl
  apply Finset.inf_mono
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans_le hkl

private theorem HigherHurewicz.SimplexGeometry.prefixMinimum_le_coordinate {n : ℕ}
    (u : Fin n → (unitInterval)) (k : ℕ) (i : Fin n) (hi : i.val < k) : prefixMinimum u k ≤ u i :=
  Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private theorem
    HigherHurewicz.SimplexGeometry.prefixMinimum_succ {n : ℕ} (u : Fin n → (unitInterval))
    (k : ℕ) (hk : k < n) : prefixMinimum u (k + 1) = Min.min (prefixMinimum u k) (u ⟨k, hk⟩) := by
  have hs :
    (Finset.univ.filter fun i : Fin n => i.val < k + 1) =
      Insert.insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => i.val < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold prefixMinimum
  rw [hs, Finset.inf_insert]
  exact min_comm _ _

private theorem HigherHurewicz.SimplexGeometry.continuous_prefixMinimum (n k : ℕ) :
    Continuous (fun u : Fin n → (unitInterval) => prefixMinimum u k) :=
  Continuous.finset_inf_apply (fun i _ => continuous_apply i)

private def
    HigherHurewicz.SimplexGeometry.extendedMinimum {n : ℕ} (u : Fin n → (unitInterval)) (k : ℕ) :
    (unitInterval) :=
  if k ≤ n then prefixMinimum u k else 0

private theorem
    HigherHurewicz.SimplexGeometry.extendedMinimum_of_le {n : ℕ} (u : Fin n → (unitInterval))
    (k : ℕ) (hk : k ≤ n) : extendedMinimum u k = prefixMinimum u k :=
  ite_eq_left hk

@[simp]
private theorem
    HigherHurewicz.SimplexGeometry.extendedMinimum_zero {n : ℕ} (u : Fin n → (unitInterval)) :
    extendedMinimum u 0 = 1 := by simp [extendedMinimum]

@[simp]
private theorem HigherHurewicz.SimplexGeometry.extendedMinimum_last_succ {n : ℕ}
    (u : Fin n → (unitInterval)) : extendedMinimum u (n + 1) = 0 := by simp [extendedMinimum]

private theorem HigherHurewicz.SimplexGeometry.extendedMinimum_antitone {n : ℕ}
    (u : Fin n → (unitInterval)) : Antitone (extendedMinimum u) := by
  intro k l hkl
  by_cases hl : l ≤ n
  · have hk := hkl.trans hl
    simpa only [extendedMinimum, ite_eq_left hk, ite_eq_left hl] using prefixMinimum_antitone u hkl
  · rw [show extendedMinimum u l = 0 from ite_eq_right hl]
    exact bot_le

private theorem HigherHurewicz.SimplexGeometry.continuous_extendedMinimum (n k : ℕ) :
    Continuous (fun u : Fin n → (unitInterval) => extendedMinimum u k) := by
  by_cases hk : k ≤ n
  · simpa only [extendedMinimum, ite_eq_left hk] using continuous_prefixMinimum n k
  · simpa only [extendedMinimum, ite_eq_right hk] using
      (continuous_const : Continuous (fun _ : Fin n → (unitInterval) => (0 : (unitInterval))))

private def HigherHurewicz.SimplexGeometry.simplexQuotient (n : ℕ) :
    C(Fin n → (unitInterval), FirstHurewicz.Simplex n)
    where
  toFun
    u :=
    ⟨fun i => (extendedMinimum u i.val : ℝ) - (extendedMinimum u (i.val + 1) : ℝ),
      by
      constructor
      · intro i
        exact sub_nonneg.mpr (extendedMinimum_antitone u (Nat.le_succ i.val))
      · calc
          (∑ i : Fin (n + 1),
                ((extendedMinimum u i.val : ℝ) - (extendedMinimum u (i.val + 1) : ℝ))) =
              ∑ i ∈ Finset.range (n + 1),
                ((extendedMinimum u i : ℝ) - (extendedMinimum u (i + 1) : ℝ)) :=
            Fin.sum_univ_eq_sum_range
              (fun k : ℕ => (extendedMinimum u k : ℝ) - (extendedMinimum u (k + 1) : ℝ)) (n + 1)
          _ = (extendedMinimum u 0 : ℝ) - (extendedMinimum u (n + 1) : ℝ) :=
            (Finset.sum_range_sub' _ _)
          _ = 1 := by simp⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact
      (continuous_subtype_val.comp (continuous_extendedMinimum n i.val)).sub
        (continuous_subtype_val.comp (continuous_extendedMinimum n (i.val + 1)))

private theorem
    HigherHurewicz.SimplexGeometry.simplexQuotient_apply {n : ℕ} (u : Fin n → (unitInterval))
    (i : Fin (n + 1)) :
    simplexQuotient n u i = (extendedMinimum u i.val : ℝ) - (extendedMinimum u (i.val + 1) : ℝ) :=
  rfl

private theorem HigherHurewicz.SimplexGeometry.simplexQuotient_castSucc {n : ℕ}
    (u : Fin n → (unitInterval)) (i : Fin n) :
    simplexQuotient n u i.castSucc =
      (prefixMinimum u i.val : ℝ) - (prefixMinimum u (i.val + 1) : ℝ) := by
  rw [simplexQuotient_apply]
  exact
    congrArg₂ (fun a b : (unitInterval) => (a : ℝ) - (b : ℝ))
      (extendedMinimum_of_le u i.val i.isLt.le) (extendedMinimum_of_le u (i.val + 1) i.isLt)

@[simp]
private theorem
    HigherHurewicz.SimplexGeometry.simplexQuotient_last {n : ℕ} (u : Fin n → (unitInterval)) :
    simplexQuotient n u (Fin.last n) = (prefixMinimum u n : ℝ) := by
  rw [simplexQuotient_apply]
  simp only [Fin.val_last, extendedMinimum_last_succ, extendedMinimum_of_le u n le_rfl]
  exact sub_zero _

private theorem HigherHurewicz.SimplexGeometry.simplexQuotient_boundary_of_zero {n : ℕ}
    (u : Fin n → (unitInterval)) (i : Fin n) (hi : u i = 0) :
    simplexQuotient n u ∈ SecondHurewicz.SimplyConnected.simplexBoundary n := by
  have hp : prefixMinimum u n = 0 :=
    le_antisymm (hi ▸ prefixMinimum_le_coordinate u n i i.isLt) bot_le
  exact ⟨Fin.last n, by rw [simplexQuotient_last, hp]; rfl⟩

private theorem HigherHurewicz.SimplexGeometry.simplexQuotient_boundary_of_one {n : ℕ}
    (u : Fin n → (unitInterval)) (i : Fin n) (hi : u i = 1) :
    simplexQuotient n u ∈ SecondHurewicz.SimplyConnected.simplexBoundary n := by
  refine ⟨i.castSucc, ?_⟩
  rw [simplexQuotient_castSucc, prefixMinimum_succ u i.val i.isLt]
  change
    (prefixMinimum u i.val : ℝ) - (Min.min (prefixMinimum u i.val) (u i) : (unitInterval)) = 0
  rw [hi, min_eq_left (show prefixMinimum u i.val ≤ 1 from (prefixMinimum u i.val).property.2)]
  exact sub_self _

private theorem HigherHurewicz.SimplexGeometry.simplexQuotient_boundary {n : ℕ}
    (u : Fin n → (unitInterval)) (hu : u ∈ Cube.boundary (Fin n)) :
    simplexQuotient n u ∈ SecondHurewicz.SimplyConnected.simplexBoundary n := by
  obtain ⟨i, hi | hi⟩ := hu
  · exact simplexQuotient_boundary_of_zero u i hi
  · exact simplexQuotient_boundary_of_one u i hi

private def HigherHurewicz.SimplexGeometry.BasedSimplex (n : ℕ) {X : Type*} [TopologicalSpace X]
    (x : X) :=
  { τ : C(FirstHurewicz.Simplex n, X) //
    ∀ s ∈ SecondHurewicz.SimplyConnected.simplexBoundary n, τ s = x }

private def HigherHurewicz.SimplexGeometry.basedSimplexLoop {X : Type*} [TopologicalSpace X] {x : X}
    {n : ℕ} (τ : BasedSimplex n x) : GenLoop (Fin n) X x :=
  ⟨τ.val.comp (simplexQuotient n), fun u hu => τ.property _ (simplexQuotient_boundary u hu)⟩

private def
    HigherHurewicz.SimplexGeometry.basedSimplexClass {X : Type*} [TopologicalSpace X] {x : X}
    {n : ℕ} (τ : BasedSimplex n x) : Additive (π_ n X x) :=
  Additive.ofMul (⟦basedSimplexLoop τ⟧ : π_ n X x)

private theorem
    HigherHurewicz.SimplexGeometry.basedSimplex_face {X : Type*} [TopologicalSpace X] {x : X}
    {n : ℕ} (τ : BasedSimplex (n + 1) x) (i : Fin (n + 2)) :
    τ.val.comp (FirstHurewicz.simplexFace n i) =
      ContinuousMap.const (FirstHurewicz.Simplex n) x := by
  apply ContinuousMap.ext
  intro s
  exact τ.property _ ⟨i, FirstHurewicz.simplexFace_apply_self n i s⟩

private abbrev HigherHurewicz.CubeTriangulation.CubeN (n : ℕ) :=
  Fin n → (unitInterval)

private def
    HigherHurewicz.CubeTriangulation.cubeAffineSimplex {m n : ℕ} (v : Fin (m + 1) → CubeN n) :
    C(FirstHurewicz.Simplex m, CubeN n)
    where
  toFun s
    i :=
    ⟨∑ j, s j * (v j i : ℝ), by
      constructor
      · exact Finset.sum_nonneg fun j _ => mul_nonneg (SimplexSet.zero_le s j) (v j i).property.1
      · calc
          ∑ j, s j * (v j i : ℝ) ≤ ∑ j, s j * 1 :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (v j i).property.2 (SimplexSet.zero_le s j)
          _ = 1 := by simp only [mul_one, SimplexSet.sum_eq_one]⟩
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact
      continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp continuous_subtype_val).mul continuous_const

@[simp]
private theorem HigherHurewicz.CubeTriangulation.cubeAffineSimplex_coordinate {m n : ℕ}
    (v : Fin (m + 1) → CubeN n) (s : FirstHurewicz.Simplex m) (i : Fin n) :
    (cubeAffineSimplex v s i : ℝ) = ∑ j, s j * (v j i : ℝ) :=
  rfl

private def HigherHurewicz.CubeTriangulation.cubeVertex {n : ℕ} (e : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) : CubeN n := fun i => if (e.symm i).val < k.val then 1 else 0

private def HigherHurewicz.CubeTriangulation.cubeSimplex {n : ℕ} (e : Equiv.Perm (Fin n)) :
    C(FirstHurewicz.Simplex n, CubeN n) :=
  cubeAffineSimplex (cubeVertex e)

private theorem
    HigherHurewicz.CubeTriangulation.cubeSimplex_coordinate {n : ℕ} (e : Equiv.Perm (Fin n))
    (s : FirstHurewicz.Simplex n) (i : Fin n) :
    (cubeSimplex e s (e i) : ℝ) = ∑ k : Fin (n + 1), if i.val < k.val then s k else 0 := by
  simp only [cubeSimplex, cubeAffineSimplex_coordinate, cubeVertex, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

private theorem
    HigherHurewicz.CubeTriangulation.cubeSimplex_antitone {n : ℕ} (e : Equiv.Perm (Fin n))
    (s : FirstHurewicz.Simplex n) : Antitone (fun i => cubeSimplex e s (e i)) := by
  intro i j hij
  change (cubeSimplex e s (e j) : ℝ) ≤ (cubeSimplex e s (e i) : ℝ)
  rw [cubeSimplex_coordinate, cubeSimplex_coordinate]
  apply Finset.sum_le_sum
  intro k _
  by_cases hj : j.val < k.val
  · have hi : i.val < k.val := lt_of_le_of_lt hij hj
    simp only [ite_eq_left hj, ite_eq_left hi, le_refl]
  · simp only [ite_eq_right hj]
    split_ifs
    · exact SimplexSet.zero_le s k
    · exact le_refl 0

private theorem HigherHurewicz.CubeTriangulation.sum_fin_differences {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (a i.castSucc - a i.succ) = a 0 - a (Fin.last n) := by
  rw [Finset.sum_sub_distrib]
  have h₀ := Fin.sum_univ_succ a
  have h₁ := Fin.sum_univ_castSucc a
  linarith

private theorem
    HigherHurewicz.CubeTriangulation.sum_fin_differences_tail (n : ℕ) (a : Fin (n + 1) → ℝ)
    (i : Fin n) :
    ∑ k : Fin n, (if i.val ≤ k.val then a k.castSucc - a k.succ else 0) =
      a i.castSucc - a (Fin.last n) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simpa only [Fin.val_zero, Nat.zero_le, ite_eq_left, Fin.castSucc_zero] using
        sum_fin_differences a
    | succ i =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_one_le_iff, Nat.not_lt_zero, ite_false,
        Nat.lt_succ_iff, zero_add, Fin.castSucc_succ]
      simpa only [Fin.succ_last] using ih (fun k => a k.succ) i

private theorem HigherHurewicz.SimplexGeometry.cubeSimplex_quotient_coordinate {n : ℕ}
    (e : Equiv.Perm (Fin n)) (u : Fin n → (unitInterval)) (i : Fin n) :
    (HigherHurewicz.CubeTriangulation.cubeSimplex e (simplexQuotient n u) (e i) : ℝ) =
      (prefixMinimum u (i.val + 1) : ℝ) := by
  rw [HigherHurewicz.CubeTriangulation.cubeSimplex_coordinate]
  have h :=
    HigherHurewicz.CubeTriangulation.sum_fin_differences_tail (n + 1)
      (fun k : Fin (n + 2) => (extendedMinimum u k.val : ℝ)) i.succ
  simpa only [simplexQuotient_apply, Fin.val_castSucc, Fin.val_succ, Nat.succ_le_iff,
    Fin.val_last, extendedMinimum_last_succ, show ((0 : (unitInterval)) : ℝ) = 0 from rfl,
    sub_zero, extendedMinimum_of_le u (i.val + 1) i.isLt] using h

private theorem HigherHurewicz.CubeTriangulation.cubeSimplex_coordinate_zero {n : ℕ}
    (e : Equiv.Perm (Fin (n + 1))) (s : FirstHurewicz.Simplex (n + 1)) :
    (cubeSimplex e s (e 0) : ℝ) = 1 - s 0 := by
  rw [cubeSimplex_coordinate, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.lt_irrefl, ite_false, Fin.val_succ, Nat.zero_lt_succ, ite_true,
    zero_add]
  have hs := SimplexSet.sum_eq_one s
  rw [Fin.sum_univ_succ] at hs
  linarith

private theorem HigherHurewicz.CubeTriangulation.cubeSimplex_coordinate_last {n : ℕ}
    (e : Equiv.Perm (Fin (n + 1))) (s : FirstHurewicz.Simplex (n + 1)) :
    (cubeSimplex e s (e (Fin.last n)) : ℝ) = s (Fin.last (n + 1)) := by
  rw [cubeSimplex_coordinate, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, Nat.lt_succ_self, ite_true]
  have hz : (∑ k : Fin (n + 1), if n < k.val then s k.castSucc else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt_succ k.isLt))
  rw [hz, zero_add]

private theorem HigherHurewicz.CubeTriangulation.cubeSimplex_adjacent_difference {n : ℕ}
    (e : Equiv.Perm (Fin (n + 1))) (s : FirstHurewicz.Simplex (n + 1)) (i : Fin n) :
    (cubeSimplex e s (e i.castSucc) : ℝ) - (cubeSimplex e s (e i.succ) : ℝ) = s i.succ.castSucc :=
  by
  rw [cubeSimplex_coordinate, cubeSimplex_coordinate, ← Finset.sum_sub_distrib]
  calc
    ∑ k : Fin (n + 2),
          ((if i.castSucc.val < k.val then s k else 0) -
            (if i.succ.val < k.val then s k else 0)) =
        ∑ k : Fin (n + 2), if k = i.succ.castSucc then s k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i.succ.castSucc
      · subst k
        simp
      · have hv : k.val ≠ i.val + 1 := by
          intro h
          apply hk
          exact Fin.ext h
        by_cases h : i.val < k.val
        · have h' : i.val + 1 < k.val := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, ite_eq_left h, ite_eq_left h',
            ite_eq_right hk, sub_self]
        · have h' : ¬i.val + 1 < k.val := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, ite_eq_right h, ite_eq_right h',
            ite_eq_right hk, sub_zero]
    _ = s i.succ.castSucc := by simp

private theorem HigherHurewicz.SimplexGeometry.prefixMinimum_of_antitone {n : ℕ}
    (u : Fin n → (unitInterval)) (hu : Antitone u) (i : Fin n) :
    prefixMinimum u (i.val + 1) = u i := by
  apply le_antisymm (prefixMinimum_le_coordinate u (i.val + 1) i (Nat.lt_succ_self _))
  unfold prefixMinimum
  apply Finset.le_inf
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact hu (Nat.le_of_lt_succ hj)

private theorem HigherHurewicz.SimplexGeometry.cubeSimplex_quotient_of_antitone {n : ℕ}
    (u : Fin n → (unitInterval)) (hu : Antitone u) :
    HigherHurewicz.CubeTriangulation.cubeSimplex (Equiv.refl (Fin n)) (simplexQuotient n u) = u :=
  by
  funext i
  apply Subtype.ext
  simpa only [Equiv.refl_apply, prefixMinimum_of_antitone u hu i] using
    cubeSimplex_quotient_coordinate (Equiv.refl (Fin n)) u i

private theorem HigherHurewicz.SimplexGeometry.simplexQuotient_boundary_of_coordinate_le {n : ℕ}
    (u : Fin n → (unitInterval)) (i j : Fin n) (hij : i < j) (hu : u i ≤ u j) :
    simplexQuotient n u ∈ SecondHurewicz.SimplyConnected.simplexBoundary n := by
  refine ⟨j.castSucc, ?_⟩
  rw [simplexQuotient_castSucc, prefixMinimum_succ u j.val j.isLt]
  have hp : prefixMinimum u j.val ≤ u j := (prefixMinimum_le_coordinate u j.val i hij).trans hu
  rw [min_eq_left hp]
  exact sub_self _

private def
    HigherHurewicz.CubicalBoundary.cubeFacet (n : ℕ) (i : Fin (n + 1)) (ε : (unitInterval)) :
    C(Fin n → (unitInterval), Fin (n + 1) → (unitInterval))
    where
  toFun u := Fin.insertNth (α := fun _ => (unitInterval)) i ε u
  continuous_toFun := by
    apply continuous_pi
    intro j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simpa only [Fin.insertNth_apply_same] using
        (continuous_const : Continuous fun _ : Fin n → (unitInterval) => ε)
    · simpa only [Fin.insertNth_apply_succAbove] using
        (continuous_apply k : Continuous fun u : Fin n → (unitInterval) => u k)

@[simp]
private theorem HigherHurewicz.CubicalBoundary.cubeFacet_apply_self (n : ℕ) (i : Fin (n + 1))
    (ε : (unitInterval)) (u : Fin n → (unitInterval)) : cubeFacet n i ε u i = ε :=
  Fin.insertNth_apply_same (α := fun _ => (unitInterval)) i ε u

@[simp]
private theorem HigherHurewicz.CubicalBoundary.cubeFacet_apply_succAbove (n : ℕ) (i : Fin (n + 1))
    (ε : (unitInterval)) (u : Fin n → (unitInterval)) (j : Fin n) :
    cubeFacet n i ε u (i.succAbove j) = u j :=
  Fin.insertNth_apply_succAbove (α := fun _ => (unitInterval)) i ε u j

private theorem HigherHurewicz.CubicalBoundary.cubeFacet_succ_cons (n : ℕ) (i : Fin (n + 1))
    (ε s : (unitInterval)) (u : Fin n → (unitInterval)) :
    cubeFacet (n + 1) i.succ ε (Fin.cons s u) = Fin.cons s (cubeFacet n i ε u) :=
  Fin.insertNth_succ_cons i ε s u

-- Adapted from LeanPool.HopfProblem, Hurewicz/HigherHurewicz2.lean.

private theorem HigherHurewicz.CubeTriangulation.cubeSimplex_mem_boundary_iff {n : ℕ}
    (e : Equiv.Perm (Fin (n + 1))) (s : FirstHurewicz.Simplex (n + 1)) :
    cubeSimplex e s ∈ Cube.boundary (Fin (n + 1)) ↔ s 0 = 0 ∨ s (Fin.last (n + 1)) = 0 := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    rcases hi with hi | hi
    · right
      have hlast : (cubeSimplex e s (e (Fin.last n)) : ℝ) ≤ (cubeSimplex e s (e j) : ℝ) :=
        cubeSimplex_antitone e s (Fin.le_last j)
      have hr := congrArg (fun t : (unitInterval) => (t : ℝ)) hi
      change (cubeSimplex e s (e j) : ℝ) = 0 at hr
      rw [cubeSimplex_coordinate_last, hr] at hlast
      exact le_antisymm hlast (SimplexSet.zero_le s (Fin.last (n + 1)))
    · left
      have hfirst : (cubeSimplex e s (e j) : ℝ) ≤ (cubeSimplex e s (e 0) : ℝ) :=
        cubeSimplex_antitone e s (Fin.zero_le j)
      have hr := congrArg (fun t : (unitInterval) => (t : ℝ)) hi
      change (cubeSimplex e s (e j) : ℝ) = 1 at hr
      rw [cubeSimplex_coordinate_zero, hr] at hfirst
      linarith [SimplexSet.zero_le s 0]
  · rintro (hs | hs)
    · refine ⟨e 0, Or.inr ?_⟩
      apply Subtype.ext
      change (cubeSimplex e s (e 0) : ℝ) = 1
      rw [cubeSimplex_coordinate_zero, hs, sub_zero]
    · refine ⟨e (Fin.last n), Or.inl ?_⟩
      apply Subtype.ext
      change (cubeSimplex e s (e (Fin.last n)) : ℝ) = 0
      rw [cubeSimplex_coordinate_last, hs]

private theorem
    HigherHurewicz.CubeTriangulation.cubeSimplex_tie {n : ℕ} (e : Equiv.Perm (Fin (n + 1)))
    (s : FirstHurewicz.Simplex (n + 1)) (i : Fin n)
    (h : cubeSimplex e s (e i.castSucc) = cubeSimplex e s (e i.succ)) : s i.succ.castSucc = 0 := by
  have hd := cubeSimplex_adjacent_difference e s i
  rw [h, sub_self] at hd
  exact hd.symm

private theorem HigherHurewicz.CubeTriangulation.cubeSimplex_tie_iff {n : ℕ}
    (e : Equiv.Perm (Fin (n + 1))) (s : FirstHurewicz.Simplex (n + 1)) (i : Fin n) :
    cubeSimplex e s (e i.castSucc) = cubeSimplex e s (e i.succ) ↔ s i.succ.castSucc = 0 := by
  refine ⟨cubeSimplex_tie e s i, ?_⟩
  intro hs
  apply Subtype.ext
  have hd := cubeSimplex_adjacent_difference e s i
  rw [hs] at hd
  exact sub_eq_zero.mp hd

private theorem HigherHurewicz.CubeTriangulation.cubeSimplex_simplexBoundary {n : ℕ}
    (e : Equiv.Perm (Fin (n + 1))) (s : FirstHurewicz.Simplex (n + 1))
    (hs : s ∈ SecondHurewicz.SimplyConnected.simplexBoundary (n + 1)) :
    cubeSimplex e s ∈ Cube.boundary (Fin (n + 1)) ∨
      ∃ i j : Fin (n + 1), i ≠ j ∧ cubeSimplex e s i = cubeSimplex e s j := by
  obtain ⟨k, hk⟩ := hs
  cases k using Fin.cases with
  | zero => exact Or.inl ((cubeSimplex_mem_boundary_iff e s).mpr (Or.inl hk))
  | succ k =>
    cases k using Fin.lastCases with
    | last =>
      apply Or.inl
      apply (cubeSimplex_mem_boundary_iff e s).mpr
      exact Or.inr (by simpa only [Fin.succ_last] using hk)
    | cast i =>
      apply Or.inr
      refine ⟨e i.castSucc, e i.succ, ?_, ?_⟩
      · intro h
        have hval := congrArg Fin.val (e.injective h)
        simp only [Fin.val_castSucc, Fin.val_succ] at hval
        omega
      · apply (cubeSimplex_tie_iff e s i).mpr
        simpa only [Fin.castSucc_succ] using hk

end Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
end
