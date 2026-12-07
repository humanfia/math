/-
Copyright (c) 2026 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/
-- Adapted from: lean-pool:SardMoreira.
-- LeanPool.SardMoreira, LeanPool/SardMoreira/MainTheorem.lean.

import LeanPool.SardMoreira.ContDiff
import LeanPool.SardMoreira.ContDiffMoreiraHolder
import LeanPool.SardMoreira.ImplicitFunction
import LeanPool.SardMoreira.LinearAlgebra
import Mathlib
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Separation.CompletelyRegular
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.ChartEstimates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.LebesgueDensity
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.OuterMeasureDeriv
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.WithRPowDist

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard

open scoped unitInterval NNReal Topology ENNReal Pointwise
open _root_.MeasureTheory _root_.MeasureTheory.Measure MeasureTheory.Measure _root_.Metric
open scoped _root_.MeasureTheory
open scoped Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.WithRPowDist Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.MeasureTheory.Measure

local notation "dim" => Module.finrank ℝ

-- TODO: generalize to semilinear maps
/-- The dimension of the range of a continuous linear map. -/
noncomputable def mapRank {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    (f : M →L[R] N) : ℕ :=
  Module.finrank R f.range

theorem mapRank_comp_surjective {R M N P : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    [AddCommMonoid P] [Module R P] [TopologicalSpace P]
    (g : N →L[R] P) {f : M →L[R] N} (hf : Function.Surjective f) :
    mapRank (g ∘L f) = mapRank g := by
  -- Since $f$ is surjective, the image of $g \circ f$ is the same as the image of $g$.
  have h_range : (g.comp f).range = g.range :=
    SetLike.coe_injective <| hf.range_comp g
  rw [mapRank, mapRank, h_range]

theorem mapRank_comp_injective {R M N P : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    [AddCommMonoid P] [Module R P] [TopologicalSpace P]
    {g : N →L[R] P} (hg : Function.Injective g) (f : M →L[R] N) :
    mapRank (g ∘L f) = mapRank f := by
  -- Since $g$ is injective, the range of $g \circ f$ is isomorphic to the range of $f$.
  have h_iso : (g.comp f).range ≃ₗ[R] f.range := by
    let φ : f.range →ₗ[R] (g.comp f).range := {
      toFun x := ⟨g (x : N), by
        rcases x.property with ⟨y, hy⟩
        refine ⟨y, ?_⟩
        change g (f y) = g (x : N)
        exact congrArg g hy⟩
      map_add' x y := by
        apply Subtype.ext
        exact map_add g (x : N) (y : N)
      map_smul' r x := by
        apply Subtype.ext
        exact map_smul g r (x : N)
    }
    refine (LinearEquiv.ofBijective φ ⟨?_, ?_⟩).symm
    · intro x y hxy
      exact Subtype.ext (hg (congrArg Subtype.val hxy))
    · rintro ⟨z, hz⟩
      rcases hz with ⟨x, rfl⟩
      refine ⟨⟨f x, ⟨x, rfl⟩⟩, ?_⟩
      rfl
  exact h_iso.finrank_eq

@[simp]
theorem mapRank_equiv_left {R M N N' : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    [AddCommMonoid N'] [Module R N'] [TopologicalSpace N']
    (e : N ≃L[R] N') (f : M →L[R] N) : mapRank (e ∘L f : M →L[R] N') = mapRank f :=
  mapRank_comp_injective e.injective f

@[simp]
theorem mapRank_equiv_right {R M M' N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
    (f : M →L[R] N) (e : M' ≃L[R] M) : mapRank (f ∘L e : M' →L[R] N) = mapRank f :=
  mapRank_comp_surjective f e.surjective

theorem lipschitz_hausdorff_image_null {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] {K : NNReal} {f : X → Y}
    (h : LipschitzWith K f) {d : ℝ} (hd : 0 ≤ d) {s : Set X} (hs : μH[d] s = 0) :
    μH[d] (f '' s) = 0 := by
  grw [← nonpos_iff_eq_zero, h.hausdorffMeasure_image_le hd, hs, mul_zero]

/-- Moreira's upper estimate on the Hausdorff dimension of the image of the set of points $x$
such that `fderiv ℝ f x` has rank at most `p < min n m`,
provided that `f` is a $$C^{k+(\alpha)}$$-map
from an `n`-dimensional space to an `m`-dimensional space.

Note that the estimate does not depend on `m`. -/
noncomputable def sardMoreiraBound (n k : ℕ) (α : I) (p : ℕ) : ℝ≥0 :=
  ⟨(p : ℝ) + ((n - p : ℕ) : ℝ) / ((k : ℝ) + α),
    add_nonneg (by positivity) (div_nonneg (by positivity)
      (add_nonneg (by positivity) α.2.1))⟩

theorem mul_sardMoreiraBound {n k p : ℕ} (hk : k ≠ 0) (hpn : p ≤ n) (α : I) :
    (k + α : ℝ) * sardMoreiraBound n k α p = (k + α) * p + (n - p) := by
  rw [sardMoreiraBound]
  change ((k : ℝ) + (α : ℝ)) * ((p : ℝ) + ((n - p : ℕ) : ℝ) / ((k : ℝ) + α)) =
    ((k : ℝ) + α) * (p : ℝ) + ((n : ℝ) - (p : ℝ))
  rw [Nat.cast_sub hpn]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hα : 0 ≤ (α : ℝ) := α.2.1
  have hden : (k : ℝ) + (α : ℝ) ≠ 0 := by nlinarith
  field_simp [hden]

theorem monotone_sardMoreiraBound (n : ℕ) {k : ℕ} (hk : k ≠ 0) (α : I) :
    Monotone (sardMoreiraBound n k α) := by
  apply monotone_nat_of_le_succ
  intro p
  rcases α with ⟨α, hα₀, hα₁⟩
  change (p : ℝ) + ((n - p : ℕ) : ℝ) / ((k : ℝ) + α) ≤
    ((p + 1 : ℕ) : ℝ) + ((n - (p + 1) : ℕ) : ℝ) / ((k : ℝ) + α)
  by_cases hpn : p < n
  · rw [Nat.cast_sub (Nat.le_of_lt hpn), Nat.cast_sub (Nat.succ_le_of_lt hpn)]
    have hden : (0 : ℝ) < (k : ℝ) + α := by
      have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      nlinarith
    have hone : (1 : ℝ) ≤ (k : ℝ) + α := by
      have hkone : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      nlinarith
    field_simp [ne_of_gt hden]
    norm_num [Nat.cast_add, Nat.cast_one]
    nlinarith
  · have hnp : n ≤ p := Nat.le_of_not_gt hpn
    rw [Nat.sub_eq_zero_of_le hnp, Nat.sub_eq_zero_of_le (hnp.trans (Nat.le_succ p))]
    norm_num

@[gcongr]
theorem sardMoreiraBound_le_sardMoreiraBound {m n k l p q : ℕ} (hl : l ≠ 0) (hmn : m ≤ n)
    (hlk : l ≤ k) (hpq : p ≤ q) (α : I) :
    sardMoreiraBound m k α p ≤ sardMoreiraBound n l α q := by
  calc
    sardMoreiraBound m k α p ≤ sardMoreiraBound n l α p := by
      apply NNReal.coe_le_coe.2
      change (p : ℝ) + ((m - p : ℕ) : ℝ) / ((k : ℝ) + α) ≤
        (p : ℝ) + ((n - p : ℕ) : ℝ) / ((l : ℝ) + α)
      have hmnp : ((m - p : ℕ) : ℝ) ≤ ((n - p : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right hmn p
      have hlk' : (l : ℝ) + α ≤ (k : ℝ) + α := by
        simp_all
      have hlpos : 0 < (l : ℝ) + α := by
        have hlpos : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero hl
        exact add_pos_of_pos_of_nonneg hlpos α.2.1
      have hkpos : 0 < (k : ℝ) + α := lt_of_lt_of_le hlpos hlk'
      gcongr
    _ ≤ sardMoreiraBound n l α q := monotone_sardMoreiraBound n hl α hpq

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard

end
