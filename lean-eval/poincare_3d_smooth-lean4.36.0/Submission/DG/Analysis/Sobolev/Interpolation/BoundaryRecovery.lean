-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Interpolation/MonotoneSpline.lean, DifferentialGeometry/Analysis/Integration/Integral/ExhaustingBalls.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/RadialEnergy.lean, DifferentialGeometry/Analysis/Sobolev/Interpolation/MonotoneBoundary.lean, DifferentialGeometry/Analysis/Sobolev/Interpolation/BoundaryRecovery.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Submission.DG.Topology.LoopSpace.PeriodicExtension
import Submission.DG.Analysis.Calculus.Periodic.Affine
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Submission.DG.Analysis.Integration.BallBoundary
import Submission.DG.Analysis.Integration.Integral.QuadraticDerivative
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Average
import Submission.DG.Analysis.Integration.PolarAnnulus
import Submission.DG.Analysis.Calculus.AbsolutelyContinuous.Energy
import Submission.DG.Topology.MetricSpace.LipschitzExtension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Analysis.Calculus.Interpolation.RadialCone
import Submission.DG.Analysis.Sobolev.Interpolation.AnnulusEnergy
import Submission.DG.Topology.MetricSpace.CompactInterpolation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Interpolation/MonotoneSpline.lean ======
section


noncomputable section

open Set
open scoped NNReal

namespace CircleDeg1Lift

private def splineRamp (x : ℝ) : ℝ := min (max x 0) 1

private theorem splineRamp_lipschitz : LipschitzWith 1 splineRamp :=
  (LipschitzWith.id.max_const 0).min_const 1

private theorem splineRamp_monotone : Monotone splineRamp := fun _ _ hxy =>
  min_le_min (max_le_max hxy le_rfl) le_rfl

private theorem splineRamp_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : splineRamp x = 0 := by
  simp only [splineRamp, max_eq_right hx, min_eq_left zero_le_one]

private theorem splineRamp_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : splineRamp x = 1 := by
  rw [splineRamp, max_eq_left (zero_le_one.trans hx), min_eq_right hx]

private theorem splineRamp_eq_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : splineRamp x = x := by
  rw [splineRamp, max_eq_left hx.1, min_eq_left hx.2]

private def splineProfile (ψ : CircleDeg1Lift) (N : ℕ) (t : ℝ) : ℝ :=
  ψ 0 + ∑ i ∈ Finset.range N,
    (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) * splineRamp ((N : ℝ) * t - i)

theorem uniform_partition_increment_nonneg (ψ : CircleDeg1Lift) (N i : ℕ) :
    0 ≤ ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ)) := by
  apply sub_nonneg.mpr
  apply ψ.monotone
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (Nat.cast_nonneg N)

theorem sum_uniform_partition_increment (ψ : CircleDeg1Lift) {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ Finset.range N, (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ)))) = 1 := by
  rw [Finset.sum_range_sub (fun i : ℕ => ψ (i / (N : ℝ))) N]
  simp only [Nat.cast_zero, zero_div, div_self (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)]
  have hp := ψ.map_add_one 0
  simp only [zero_add] at hp
  linarith

private theorem splineProfile_formula (ψ : CircleDeg1Lift) {N i : ℕ} (hN : 0 < N)
    (hi : i < N) {t : ℝ} (ht : t ∈ Icc (i / (N : ℝ)) ((i + 1 : ℕ) / (N : ℝ))) :
    splineProfile ψ N t = ψ (i / (N : ℝ)) +
      (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) * ((N : ℝ) * t - i) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have htlo : (i : ℝ) ≤ (N : ℝ) * t := by
    have h := (div_le_iff₀ hNp).mp ht.1
    nlinarith
  have hthi : (N : ℝ) * t ≤ (i : ℝ) + 1 := by
    have h := (le_div_iff₀ hNp).mp ht.2
    push_cast at h
    nlinarith
  let Δ := fun k : ℕ => ψ ((k + 1 : ℕ) / (N : ℝ)) - ψ (k / (N : ℝ))
  have hterm (k : ℕ) : Δ k * splineRamp ((N : ℝ) * t - k) =
      if k < i then Δ k else if k = i then Δ i * ((N : ℝ) * t - i) else 0 := by
    by_cases hk : k < i
    · rw [ite_eq_left hk, splineRamp_one_of_one_le, mul_one]
      have hki : (k : ℝ) + 1 ≤ i := by exact_mod_cast hk
      linarith
    · rw [ite_eq_right hk]
      by_cases hki : k = i
      · subst k
        rw [ite_eq_left rfl, splineRamp_eq_of_mem ⟨by linarith, by linarith⟩]
      · rw [ite_eq_right hki, splineRamp_zero_of_nonpos, mul_zero]
        have hki' : i + 1 ≤ k := by omega
        have hcast : (i : ℝ) + 1 ≤ k := by exact_mod_cast hki'
        linarith
  have hsplit : (∑ k ∈ Finset.range N, Δ k * splineRamp ((N : ℝ) * t - k)) =
      (∑ k ∈ Finset.range i, Δ k) + Δ i * ((N : ℝ) * t - i) := by
    simp_rw [hterm]
    have hfun (k : ℕ) : (if k < i then Δ k else if k = i then Δ i * ((N : ℝ) * t - i) else 0) =
        (if k < i then Δ k else 0) + (if k = i then Δ i * ((N : ℝ) * t - i) else 0) := by
      split_ifs <;> simp_all
    simp_rw [hfun]
    rw [Finset.sum_add_distrib]
    have hsum : (∑ k ∈ Finset.range N, if k < i then Δ k else 0) = ∑ k ∈ Finset.range i, Δ k := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_range.mpr hi, ↓reduceIte]
  dsimp only [splineProfile]
  change ψ 0 + (∑ k ∈ Finset.range N, Δ k * splineRamp ((N : ℝ) * t - k)) = _
  rw [hsplit]
  have hsum : (∑ k ∈ Finset.range i, Δ k) = ψ (i / (N : ℝ)) - ψ 0 := by
    dsimp only [Δ]
    rw [Finset.sum_range_sub (fun k : ℕ => ψ (k / (N : ℝ))) i]
    simp
  rw [hsum]
  dsimp only [Δ]
  ring

private theorem splineProfile_zero (ψ : CircleDeg1Lift) (N : ℕ) : splineProfile ψ N 0 = ψ 0 := by
  unfold splineProfile
  have hzero (i : ℕ) : splineRamp (0 - (i : ℝ)) = 0 :=
    splineRamp_zero_of_nonpos (by simp)
  simp only [mul_zero, hzero, Finset.sum_const_zero, add_zero]

private theorem splineProfile_one (ψ : CircleDeg1Lift) {N : ℕ} (hN : 0 < N) :
    splineProfile ψ N 1 = ψ 0 + 1 := by
  unfold splineProfile
  have hone : ∀ i ∈ Finset.range N, splineRamp ((N : ℝ) * 1 - i) = 1 := by
    intro i hi
    apply splineRamp_one_of_one_le
    have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi
    linarith
  rw [Finset.sum_congr rfl (fun i hi => by rw [hone i hi, mul_one]),
    sum_uniform_partition_increment ψ hN]

private theorem splineProfile_lipschitz (ψ : CircleDeg1Lift) {N : ℕ} (hN : 0 < N) :
    LipschitzWith (N : ℝ≥0) (splineProfile ψ N) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (ψ 0 + _) (ψ 0 + _) ≤ _
  rw [dist_add_left, Real.dist_eq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range N,
        |(ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) *
          (splineRamp ((N : ℝ) * x - i) - splineRamp ((N : ℝ) * y - i))| := by
      simpa only [← mul_sub] using Finset.abs_sum_le_sum_abs
        (s := Finset.range N) (f := fun i =>
          (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) * splineRamp ((N : ℝ) * x - i) -
          (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) * splineRamp ((N : ℝ) * y - i))
    _ ≤ ∑ i ∈ Finset.range N,
        (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) * ((N : ℝ) * dist x y) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (uniform_partition_increment_nonneg ψ N i)]
      apply mul_le_mul_of_nonneg_left _ (uniform_partition_increment_nonneg ψ N i)
      have h := splineRamp_lipschitz.dist_le_mul ((N : ℝ) * x - i) ((N : ℝ) * y - i)
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right,
        ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)] using h
    _ = (N : ℝ≥0) * dist x y := by
      rw [← Finset.sum_mul, sum_uniform_partition_increment ψ hN, one_mul]
      rfl

private theorem splineProfile_monotone (ψ : CircleDeg1Lift) (N : ℕ) :
    Monotone (splineProfile ψ N) := by
  intro x y hxy
  unfold splineProfile
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (uniform_partition_increment_nonneg ψ N i)
  exact splineRamp_monotone (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg N)) i)

theorem exists_uniform_piecewise_affine_lift (ψ : CircleDeg1Lift) {N : ℕ} (hN : 0 < N) :
    ∃ g : CircleDeg1Lift, LipschitzWith (N : ℝ≥0) g ∧
      (∀ i < N, ∀ t ∈ Icc (i / (N : ℝ)) ((i + 1 : ℕ) / (N : ℝ)),
        g t = ψ (i / (N : ℝ)) +
          (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) * ((N : ℝ) * t - i)) ∧
      (∀ i ≤ N, g (i / (N : ℝ)) = ψ (i / (N : ℝ))) := by
  have hLip := splineProfile_lipschitz ψ hN
  obtain ⟨G, hGc, hG⟩ := AddConstMap.exists_continuous_extension_Icc 0 hLip.continuous.continuousOn
    (by simpa only [zero_add, splineProfile_zero] using splineProfile_one ψ hN)
  have hGp (x : ℝ) : G (x + 1) = G x + 1 := G.map_add_const' x
  have hGm : Monotone G := (AddConstMapClass.monotone_iff_Icc (f := G)
    (by norm_num : (0 : ℝ) < 1) 0).mpr (by
      intro x hx y hy hxy
      rw [hG hx, hG hy]
      exact splineProfile_monotone ψ N hxy)
  let g : CircleDeg1Lift := ⟨⟨G, hGm⟩, hGp⟩
  let H : AddConstMap ℝ ℝ 1 ((N : ℝ) - 1) :=
    ⟨fun x => (N : ℝ) * x - G x, fun x => by rw [hGp]; ring⟩
  have hHm : Monotone H := (AddConstMapClass.monotone_iff_Icc (f := H)
    (by norm_num : (0 : ℝ) < 1) 0).mpr (by
      intro x hx y hy hxy
      change (N : ℝ) * x - G x ≤ (N : ℝ) * y - G y
      rw [hG hx, hG hy]
      have h := hLip.dist_le_mul y x
      rw [Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (splineProfile_monotone ψ N hxy)),
        abs_of_nonneg (sub_nonneg.mpr hxy)] at h
      norm_num only [NNReal.coe_natCast] at h
      linarith)
  have hgd {x y : ℝ} (hxy : x ≤ y) : g y - g x ≤ (N : ℝ) * (y - x) := by
    have h := hHm hxy
    change (N : ℝ) * x - G x ≤ (N : ℝ) * y - G y at h
    change G y - G x ≤ (N : ℝ) * (y - x)
    linarith
  have hgLip : LipschitzWith (N : ℝ≥0) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rcases le_total x y with hxy | hyx
    · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy),
        abs_of_nonpos (sub_nonpos.mpr (g.monotone hxy)), neg_sub, NNReal.coe_natCast] using hgd hxy
    · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx),
        abs_of_nonneg (sub_nonneg.mpr (g.monotone hyx)), NNReal.coe_natCast] using hgd hyx
  have hformula (i : ℕ) (hi : i < N) (t : ℝ)
      (ht : t ∈ Icc (i / (N : ℝ)) ((i + 1 : ℕ) / (N : ℝ))) :
      g t = ψ (i / (N : ℝ)) +
        (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) * ((N : ℝ) * t - i) := by
    change G t = _
    rw [hG (show t ∈ Icc (0 : ℝ) (0 + 1) from ⟨
      (div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N)).trans ht.1,
      ht.2.trans (by
        rw [zero_add, div_le_one (by exact_mod_cast hN : 0 < (N : ℝ))]
        exact_mod_cast hi)⟩)]
    exact splineProfile_formula ψ hN hi ht
  refine ⟨g, hgLip, hformula, ?_⟩
  intro i hi
  rcases lt_or_eq_of_le hi with hi | heq
  · rw [hformula i hi _ ⟨le_rfl, div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_succ i) (Nat.cast_nonneg N)⟩]
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_div_cancel₀ _ hn, sub_self, mul_zero, add_zero]
  · subst i
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [div_self hn]
    change G 1 = ψ 1
    rw [hG (by norm_num : (1 : ℝ) ∈ Icc 0 (0 + 1)), splineProfile_one ψ hN]
    simpa only [zero_add] using (ψ.map_add_one 0).symm

end CircleDeg1Lift

end

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace CircleDeg1Lift

private theorem exists_grid_cell {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ i < N, t ∈ Icc (i / (N : ℝ)) ((i + 1 : ℕ) / (N : ℝ)) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  refine ⟨⌊(N : ℝ) * t⌋₊, ?_, ?_, ?_⟩
  · apply (Nat.floor_lt (mul_nonneg hNp.le ht.1)).mpr
    nlinarith [ht.2]
  · apply (div_le_iff₀ hNp).mpr
    simpa only [mul_comm] using Nat.floor_le (mul_nonneg hNp.le ht.1)
  · apply (le_div_iff₀ hNp).mpr
    have h := Nat.lt_floor_add_one ((N : ℝ) * t)
    push_cast
    nlinarith

theorem dist_le_increment_of_grid_knots (ψ g : CircleDeg1Lift) {N i : ℕ}
    (hi : i < N) (hknots : ∀ k ≤ N, g (k / (N : ℝ)) = ψ (k / (N : ℝ)))
    {t : ℝ} (ht : t ∈ Icc (i / (N : ℝ)) ((i + 1 : ℕ) / (N : ℝ))) :
    dist (g t) (ψ t) ≤ ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ)) := by
  have hglo := g.monotone ht.1
  have hghi := g.monotone ht.2
  rw [hknots i hi.le] at hglo
  rw [hknots (i + 1) (by omega)] at hghi
  have hψlo := ψ.monotone ht.1
  have hψhi := ψ.monotone ht.2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

private theorem eventually_uniform_partition_increment_lt
    (ψ : CircleDeg1Lift) (hψ : Continuous ψ) (N : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : ℕ,
      ψ ((i + 1 : ℕ) / (N n : ℝ)) - ψ (i / (N n : ℝ)) < ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (DifferentialGeometry.Analysis.uniformContinuous_affinePeriodic hψ ψ.map_add_one) ε hε
  have hmesh : Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hNlim
  filter_upwards [(tendsto_order.mp hmesh).2 δ hδ] with n hn
  intro i
  have hNp : 0 < (N n : ℝ) := by exact_mod_cast hN n
  have hdist : dist ((i + 1 : ℕ) / (N n : ℝ)) (i / (N n : ℝ)) = 1 / (N n : ℝ) := by
    rw [Real.dist_eq]
    have heq : ((i + 1 : ℕ) : ℝ) / (N n : ℝ) - (i : ℝ) / (N n : ℝ) =
        1 / (N n : ℝ) := by push_cast; ring
    rw [heq, abs_of_pos (one_div_pos.mpr hNp)]
  have h := hmod (by rw [hdist]; exact hn)
  simpa only [Real.dist_eq, abs_of_nonneg (ψ.uniform_partition_increment_nonneg (N n) i)] using h

theorem tendsto_sum_uniform_partition_increment_sq
    (ψ : CircleDeg1Lift) (hψ : Continuous ψ) (N : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop) :
    Tendsto (fun n => ∑ i ∈ Finset.range (N n),
      (ψ ((i + 1 : ℕ) / (N n : ℝ)) - ψ (i / (N n : ℝ))) ^ 2) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_uniform_partition_increment_lt ψ hψ N hN hNlim (half_pos hε)] with n hn
  have hsum : (∑ i ∈ Finset.range (N n),
      (ψ ((i + 1 : ℕ) / (N n : ℝ)) - ψ (i / (N n : ℝ))) ^ 2) ≤ ε / 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (N n), (ε / 2) *
          (ψ ((i + 1 : ℕ) / (N n : ℝ)) - ψ (i / (N n : ℝ))) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := mul_le_mul_of_nonneg_right (hn i).le
          (ψ.uniform_partition_increment_nonneg (N n) i)
        simpa only [pow_two] using h
      _ = ε / 2 := by
        rw [← Finset.mul_sum, ψ.sum_uniform_partition_increment (hN n), mul_one]
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i hi => sq_nonneg _)]
  exact hsum.trans_lt (half_lt_self hε)

theorem tendstoUniformly_of_grid_knots
    (ψ : CircleDeg1Lift) (hψ : Continuous ψ) (g : ℕ → CircleDeg1Lift) (N : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    (hknots : ∀ n k, k ≤ N n → g n (k / (N n : ℝ)) = ψ (k / (N n : ℝ))) :
    TendstoUniformly (fun n t => g n t) ψ atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_uniform_partition_increment_lt ψ hψ N hN hNlim hε] with n hn
  intro t
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0 : ℝ) < 1) t 0
  have htk : t - (k : ℝ) ∈ Ico (0 : ℝ) 1 := by
    simpa only [zsmul_eq_mul, mul_one, zero_add] using hk
  obtain ⟨i, hi, hit⟩ := exists_grid_cell (hN n) htk
  have h := (dist_le_increment_of_grid_knots ψ (g n) hi (hknots n) hit).trans_lt (hn i)
  rw [(g n).map_sub_int, ψ.map_sub_int, dist_sub_right] at h
  simpa only [dist_comm] using h

theorem exists_uniform_piecewise_affine_sequence (ψ : CircleDeg1Lift) (hψ : Continuous ψ) :
    ∃ g : ℕ → CircleDeg1Lift,
      (∀ n : ℕ, LipschitzWith ((3 * (n + 1) : ℕ) : ℝ≥0) (g n)) ∧
      (∀ (n i : ℕ), i < 3 * (n + 1) → ∀ t ∈ Icc (i / ((3 * (n + 1) : ℕ) : ℝ))
        ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)),
        g n t = ψ (i / ((3 * (n + 1) : ℕ) : ℝ)) +
          (ψ ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)) - ψ (i / ((3 * (n + 1) : ℕ) : ℝ))) *
            (((3 * (n + 1) : ℕ) : ℝ) * t - i)) ∧
      (∀ (n i : ℕ), i ≤ 3 * (n + 1) → g n (i / ((3 * (n + 1) : ℕ) : ℝ)) =
        ψ (i / ((3 * (n + 1) : ℕ) : ℝ))) ∧
      (∀ n, g n 0 = ψ 0 ∧ g n (1 / 3) = ψ (1 / 3) ∧ g n (2 / 3) = ψ (2 / 3)) ∧
      TendstoUniformly (fun n t => g n t) ψ atTop ∧
      Tendsto (fun n => ∑ i ∈ Finset.range (3 * (n + 1)),
        (ψ ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)) - ψ (i / ((3 * (n + 1) : ℕ) : ℝ))) ^ 2)
        atTop (𝓝 0) := by
  classical
  let N : ℕ → ℕ := fun n : ℕ => 3 * (n + 1)
  have hN (n : ℕ) : 0 < N n := by dsimp only [N]; omega
  choose g hLip hcell hknots using fun n => ψ.exists_uniform_piecewise_affine_lift (hN n)
  have hNlim : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono (fun n => show n ≤ N n by dsimp only [N]; omega) tendsto_id
  have hmarks (n : ℕ) : g n 0 = ψ 0 ∧ g n (1 / 3) = ψ (1 / 3) ∧ g n (2 / 3) = ψ (2 / 3) := by
    have h0 := hknots n 0 (Nat.zero_le _)
    have h1 := hknots n (n + 1) (by dsimp only [N]; omega)
    have h2 := hknots n (2 * (n + 1)) (by dsimp only [N]; omega)
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    have he1 : ((n + 1 : ℕ) : ℝ) / (N n : ℝ) = 1 / 3 := by
      dsimp only [N]
      push_cast
      field_simp
    have he2 : ((2 * (n + 1) : ℕ) : ℝ) / (N n : ℝ) = 2 / 3 := by
      dsimp only [N]
      push_cast
      field_simp
    exact ⟨by simpa using h0, he1 ▸ h1, he2 ▸ h2⟩
  refine ⟨g, ?_, ?_, ?_, hmarks, tendstoUniformly_of_grid_knots ψ hψ g N hN hNlim hknots, ?_⟩
  · intro n
    simpa only [N, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hLip n
  · intro n i hi t ht
    simpa only [N, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      hcell n i hi t ht
  · intro n i hi
    simpa only [N, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hknots n i hi
  · simpa only [N, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      tendsto_sum_uniform_partition_increment_sq ψ hψ N hN hNlim

end CircleDeg1Lift

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Interpolation/MonotoneSpline.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/ExhaustingBalls.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

theorem tendsto_integral_closedBall_sdiff_of_tendsto_radius
    {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {c : X} {R : ℝ} {rn : ℕ → ℝ} {f : X → F}
    (hf : IntegrableOn f (Metric.closedBall c R) μ)
    (hsphere : μ (Metric.sphere c R) = 0) (hr : Tendsto rn atTop (𝓝 R)) :
    Tendsto (fun n => ∫ x in Metric.closedBall c R \ Metric.closedBall c (rn n), f x ∂μ)
      atTop (𝓝 0) := by
  let ν := μ.restrict (Metric.closedBall c R)
  let S (n : ℕ) := (Metric.closedBall c (rn n))ᶜ
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_closedBall.compl
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => (S n).indicator f x) atTop (𝓝 (0 : F)) := by
    filter_upwards [ae_mem_ball_of_measure_sphere_eq_zero hsphere] with x hx
    have hev : ∀ᶠ n in atTop, dist x c < rn n := (tendsto_order.mp hr).1 (dist x c) hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    exact (Set.indicator_of_notMem (show x ∉ S n from fun hx' => hx' hn.le) f).symm
  have h := tendsto_integral_of_dominated_convergence (μ := ν) (fun x => ‖f x‖)
    (fun n => hf.aestronglyMeasurable.indicator (hS n)) hf.norm
    (fun n => Eventually.of_forall fun x => by
      by_cases hx : x ∈ S n
      · simp only [Set.indicator_of_mem hx, le_refl]
      · simp only [Set.indicator_of_notMem hx, norm_zero, norm_nonneg]) hlim
  have heq (n : ℕ) : (∫ x, (S n).indicator f x ∂ν) =
      ∫ x in Metric.closedBall c R \ Metric.closedBall c (rn n), f x ∂μ := by
    rw [integral_indicator (hS n)]
    rw [Measure.restrict_restrict (hS n)]
    congr 2
    exact inter_comm _ _
  simpa only [heq, integral_zero] using h

theorem integral_closedBall_sdiff_eq_integral_norm_annulus_complex
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℂ → F) (c : ℂ) (a R : ℝ) :
    (∫ z in Metric.closedBall c R \ Metric.closedBall c a, f z) =
      ∫ z in {z : ℂ | dist z c ∈ Icc a R}, f z := by
  apply setIntegral_congr_set
  have hzero : ∀ᵐ z : ℂ ∂volume, z ∉ Metric.sphere c a :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume c a)
  filter_upwards [hzero] with z hz
  change (dist z c ≤ R ∧ ¬dist z c ≤ a) ↔ (a ≤ dist z c ∧ dist z c ≤ R)
  have hne : dist z c ≠ a := hz
  exact ⟨fun h => ⟨(lt_of_not_ge h.2).le, h.1⟩,
    fun h => ⟨h.2, not_le.mpr (lt_of_le_of_ne h.1 hne.symm)⟩⟩

end MeasureTheory

end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [SecondCountableTopology F]

private theorem integrable_quadratic_fderiv_on_closedBall
    {f : ℂ → F} {L : ℝ≥0} (hf : LipschitzWith L f) {c : ℂ} {R : ℝ}
    {K : Set F} (hK : IsCompact K) (hfK : MapsTo f (Metric.closedBall c R) K)
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (hA : ContinuousOn A K) :
    IntegrableOn (fun x =>
      (A (f x) (fderiv ℝ f x 1) (fderiv ℝ f x 1) +
        A (f x) (fderiv ℝ f x Complex.I) (fderiv ℝ f x Complex.I)) / 2)
      (Metric.closedBall c R) := by
  borelize F
  let μ := volume.restrict (Metric.closedBall c R)
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall c R).measure_ne_top
  have hm (v : ℂ) : MemLp (fun x => fderiv ℝ f x v) 2 μ := by
    apply MemLp.of_bound (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
      ((L : ℝ) * ‖v‖)
    exact Eventually.of_forall fun x => ((fderiv ℝ f x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))
  have hAc : ContinuousOn (fun x => A (f x)) (Metric.closedBall c R) :=
    hA.comp hf.continuous.continuousOn hfK
  have hAm (v w : F) : AEStronglyMeasurable (fun x => A (f x) v w) μ :=
    ((hAc.clm_apply continuousOn_const).clm_apply continuousOn_const).aestronglyMeasurable
      measurableSet_closedBall
  have hnormA : ContinuousOn (fun y => ‖A y‖) K :=
    (@continuous_norm (F →L[ℝ] F →L[ℝ] ℝ) inferInstance).comp_continuousOn hA
  obtain ⟨C, hC⟩ := hK.bddAbove_image hnormA
  have hbound : ∀ᵐ x ∂μ, ‖A (f x)‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact hC (mem_image_of_mem _ (hfK hx))
  exact ((integrable_bilinear_of_apply_aestronglyMeasurable (fun x => A (f x)) hAm hbound
    (hm 1) (hm 1)).add
      (integrable_bilinear_of_apply_aestronglyMeasurable (fun x => A (f x)) hAm hbound
        (hm Complex.I) (hm Complex.I))).div_const 2

theorem tendsto_integral_quadratic_fderiv_of_eqOn_exhausting_closedBall
    {c : ℂ} {R : ℝ} {rn : ℕ → ℝ} (hr : Tendsto rn atTop (𝓝 R))
    (hrR : ∀ᶠ n in atTop, rn n ≤ R)
    (f : ℂ → F) (fn : ℕ → ℂ → F)
    {K : Set F} (hK : IsCompact K) (A : F → F →L[ℝ] F →L[ℝ] ℝ)
    (hA : ContinuousOn A K)
    (hfn : ∀ᶠ n in atTop,
      (∃ L : ℝ≥0, LipschitzWith L (fn n)) ∧ MapsTo (fn n) (Metric.closedBall c R) K)
    (hcore : ∀ᶠ n in atTop, EqOn (fn n) f (Metric.closedBall c (rn n)))
    (hf : IntegrableOn (fun x =>
      (A (f x) (fderiv ℝ f x 1) (fderiv ℝ f x 1) +
        A (f x) (fderiv ℝ f x Complex.I) (fderiv ℝ f x Complex.I)) / 2)
      (Metric.closedBall c R))
    (hshell : Tendsto (fun n => ∫ x in {x : ℂ | dist x c ∈ Icc (rn n) R},
      (‖fderiv ℝ (fn n) x 1‖ ^ 2 + ‖fderiv ℝ (fn n) x Complex.I‖ ^ 2) / 2)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Metric.closedBall c R,
      (A (fn n x) (fderiv ℝ (fn n) x 1) (fderiv ℝ (fn n) x 1) +
        A (fn n x) (fderiv ℝ (fn n) x Complex.I) (fderiv ℝ (fn n) x Complex.I)) / 2)
      atTop (𝓝 (∫ x in Metric.closedBall c R,
        (A (f x) (fderiv ℝ f x 1) (fderiv ℝ f x 1) +
          A (f x) (fderiv ℝ f x Complex.I) (fderiv ℝ f x Complex.I)) / 2)) := by
  let e (g : ℂ → F) (x : ℂ) :=
    (A (g x) (fderiv ℝ g x 1) (fderiv ℝ g x 1) +
      A (g x) (fderiv ℝ g x Complex.I) (fderiv ℝ g x Complex.I)) / 2
  let S (n : ℕ) := {x : ℂ | dist x c ∈ Icc (rn n) R}
  have hSsub (n : ℕ) : S n ⊆ Metric.closedBall c R := fun x hx => hx.2
  have hSc (n : ℕ) : IsCompact (S n) :=
    (isCompact_closedBall c R).of_isClosed_subset
      (isClosed_Icc.preimage (continuous_id.dist continuous_const)) (hSsub n)
  have hquad : Tendsto (fun n => ∫ x in S n, e (fn n) x) atTop (𝓝 0) :=
    tendsto_integral_quadratic_fderiv_of_eventually_lipschitz fn S hSc hK A hA
      (hfn.mono fun n hn => ⟨hn.1, hn.2.mono_left (hSsub n)⟩) hshell
  have hfixed : Tendsto (fun n => ∫ x in Metric.closedBall c R \ Metric.closedBall c (rn n),
      e f x) atTop (𝓝 0) :=
    tendsto_integral_closedBall_sdiff_of_tendsto_radius hf (Measure.addHaar_sphere volume c R) hr
  have hcoreEq : ∀ᶠ n in atTop,
      (∫ x in Metric.closedBall c (rn n), e (fn n) x) =
        ∫ x in Metric.closedBall c (rn n), e f x := by
    filter_upwards [hcore] with n hn
    apply integral_congr_ae
    filter_upwards [ae_mem_ball_of_measure_sphere_eq_zero
      (Measure.addHaar_sphere volume c (rn n))] with x hx
    have hgerm : fn n =ᶠ[𝓝 x] f := by
      filter_upwards [Metric.closedBall_mem_nhds_of_mem hx] with y hy
      exact hn hy
    simp only [e, hgerm.eq_of_nhds, hgerm.fderiv_eq]
  have hidentity : ∀ᶠ n in atTop,
      (∫ x in Metric.closedBall c R, e (fn n) x) =
        (∫ x in Metric.closedBall c R, e f x) -
          (∫ x in Metric.closedBall c R \ Metric.closedBall c (rn n), e f x) +
          ∫ x in S n, e (fn n) x := by
    filter_upwards [hfn, hrR, hcoreEq] with n hn hnR heq
    obtain ⟨L, hL⟩ := hn.1
    have hi := integrable_quadratic_fderiv_on_closedBall hL hK hn.2 A hA
    have hsub : Metric.closedBall c (rn n) ⊆ Metric.closedBall c R :=
      Metric.closedBall_subset_closedBall hnR
    have hfnSplit := setIntegral_sdiff measurableSet_closedBall hi hsub
    have hfSplit := setIntegral_sdiff measurableSet_closedBall hf hsub
    rw [integral_closedBall_sdiff_eq_integral_norm_annulus_complex] at hfnSplit
    change (∫ x in S n, e (fn n) x) =
      (∫ x in Metric.closedBall c R, e (fn n) x) -
        ∫ x in Metric.closedBall c (rn n), e (fn n) x at hfnSplit
    rw [heq] at hfnSplit
    linarith
  have hlim :=
    ((tendsto_const_nhds (x := ∫ x in Metric.closedBall c R, e f x)).sub hfixed).add hquad
  simp only [sub_zero, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [hidentity] with n hn
  exact hn.symm

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/ExhaustingBalls.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/RadialEnergy.lean ======
section


noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem continuous_circle_radius_angle :
    Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 (2 * Real.pi * p.2 - Real.pi)) := by
  unfold circleMap
  fun_prop

private theorem radial_displacement_sq_le
    {f : ℂ → F} (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (θ : ℝ) :
    ‖f (circleMap 0 a θ) - f (circleMap 0 b θ)‖ ^ 2 ≤
      (b - a) * ∫ ρ in Icc a b, ‖fderiv ℝ f (circleMap 0 ρ θ)‖ ^ 2 := by
  let c (ρ : ℝ) := circleMap 0 ρ θ
  let w : ℂ := Complex.exp (θ * Complex.I)
  have hw : ‖w‖ = 1 := by simp [w]
  have hc (ρ : ℝ) : HasDerivAt c w ρ := by
    have h := (hasDerivAt_id ρ).smul_const w
    simpa only [c, w, circleMap_zero, Complex.real_smul, id_eq, Complex.ofReal_one, one_mul] using h
  have hcD (ρ : ℝ) (hρ : ρ ∈ Icc a b) : c ρ ∈ ball (0 : ℂ) 1 := by
    dsimp only [c]
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos (ha.trans_le hρ.1)]
    exact hρ.2.trans_lt hb
  have hdf := hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hdc : ContinuousOn (fun ρ => fderiv ℝ f (c ρ)) (Icc a b) :=
    hdf.comp (fun ρ _ => (hc ρ).continuousAt.continuousWithinAt) hcD
  have hd (ρ : ℝ) (hρ : ρ ∈ Icc a b) :
      HasDerivAt (f ∘ c) (fderiv ℝ f (c ρ) w) ρ :=
    ((hf.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds (hcD ρ hρ))).hasFDerivAt.comp_hasDerivAt
      ρ (hc ρ)
  have hi : IntervalIntegrable (fun ρ => fderiv ℝ f (c ρ) w) volume a b :=
    (hdc.clm_apply continuousOn_const).intervalIntegrable_of_Icc hab
  have hnormc : ContinuousOn (fun ρ => ‖fderiv ℝ f (c ρ)‖) (Icc a b) :=
    (@continuous_norm (ℂ →L[ℝ] F) inferInstance).comp_continuousOn hdc
  have heq : (∫ ρ in a..b, fderiv ℝ f (c ρ) w) = f (c b) - f (c a) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ρ hρ => hd ρ (by simpa only [uIcc_of_le hab] using hρ)) hi
  have hnorm : ‖f (c b) - f (c a)‖ ≤ ∫ ρ in a..b, ‖fderiv ℝ f (c ρ)‖ := by
    rw [← heq]
    apply intervalIntegral.norm_integral_le_of_norm_le hab _
      (hnormc.intervalIntegrable_of_Icc hab)
    exact Eventually.of_forall fun ρ _ => by
      simpa only [hw, mul_one] using (fderiv ℝ f (c ρ)).le_opNorm w
  have hm : MemLp (fun ρ => ‖fderiv ℝ f (c ρ)‖) 2 (volume.restrict (Icc a b)) := by
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hnormc).isBounded.exists_norm_le
    apply MemLp.of_bound (hnormc.integrableOn_Icc.aestronglyMeasurable) R
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ρ hρ
    exact hR _ (mem_image_of_mem _ hρ)
  have hcs := integral_sq_le_measure_mul_integral_sq hm
  have hmeasure : (volume.restrict (Icc a b)).real univ = b - a := by
    simp [Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [hmeasure] at hcs
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hnorm
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  simpa only [c, norm_sub_rev] using hs.trans hcs

private theorem integral_radial_displacement_sq_le_interior
    {f : ℂ → F} (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    {a b : ℝ} (ha : (1 / 2 : ℝ) < a) (hab : a ≤ b) (hb : b < 1) :
    (∫ t in Icc (0 : ℝ) 1,
      ‖f (circleMap 0 a (2 * Real.pi * t - Real.pi)) -
        f (circleMap 0 b (2 * Real.pi * t - Real.pi))‖ ^ 2) ≤
      2 * (b - a) * ∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, ‖fderiv ℝ f z‖ ^ 2 := by
  have ha0 : 0 < a := by linarith
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let c (p : ℝ × ℝ) := circleMap 0 p.1 (2 * Real.pi * p.2 - Real.pi)
  let Q (p : ℝ × ℝ) := ‖fderiv ℝ f (c p)‖ ^ 2
  let W (p : ℝ × ℝ) := p.1 * Q p
  let S := Icc a b ×ˢ Icc (0 : ℝ) 1
  have hcD : MapsTo c S (ball (0 : ℂ) 1) := by
    intro p hp
    dsimp only [c]
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos (ha0.trans_le hp.1.1)]
    exact hp.1.2.trans_lt hb
  have hdc : ContinuousOn (fun p => fderiv ℝ f (c p)) S :=
    (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp
      continuous_circle_radius_angle.continuousOn hcD
  have hQc : ContinuousOn Q S :=
    ((@continuous_norm (ℂ →L[ℝ] F) inferInstance).comp_continuousOn hdc).pow 2
  have hWc : ContinuousOn W S := continuous_fst.continuousOn.mul hQc
  have hQi : Integrable Q (μ.prod ν) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hQc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hWi : Integrable W (μ.prod ν) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hWc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hgradc : ContinuousOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (closedBall (0 : ℂ) b) := by
    apply ((@continuous_norm (ℂ →L[ℝ] F) inferInstance).comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).pow 2 |>.mono
    intro z hz
    exact lt_of_le_of_lt hz hb
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) b).image_of_continuousOn hgradc).isBounded
    |>.exists_norm_le
  have hgradm : Measurable (fun z => ‖fderiv ℝ f z‖ ^ 2) :=
    (measurable_fderiv ℝ f).norm.pow_const 2
  have hpolar := integral_annulus_eq_integral_normalized_polar_of_bounded hgradm ha0
    (fun z hz => hR _ (mem_image_of_mem _ (show z ∈ closedBall (0 : ℂ) b from by
      simpa only [mem_closedBall, dist_zero_right] using hz.2)))
  have hp₀ (ρ θ : ℝ) : Complex.polarCoord.symm (ρ, θ) = circleMap 0 ρ θ := by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  have hp (p : ℝ × ℝ) :
      Complex.polarCoord.symm (p.1, 2 * Real.pi * p.2 - Real.pi) = c p :=
    hp₀ p.1 (2 * Real.pi * p.2 - Real.pi)
  simp only [hp] at hpolar
  have hE : (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, ‖fderiv ℝ f z‖ ^ 2) =
      (2 * Real.pi) * ∫ p, W p ∂μ.prod ν := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hpolar
  have hQW : (∫ p, Q p ∂μ.prod ν) ≤ 2 * ∫ p, W p ∂μ.prod ν := by
    rw [← integral_const_mul]
    apply integral_mono_ae hQi (hWi.const_mul 2)
    have hrad : ∀ᵐ p ∂μ.prod ν, p.1 ∈ Icc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hrad] with p hp
    dsimp only [W]
    nlinarith [sq_nonneg ‖fderiv ℝ f (c p)‖, hp.1]
  have hW0 : 0 ≤ ∫ p, W p ∂μ.prod ν := by
    have hrad : ∀ᵐ p ∂μ.prod ν, p.1 ∈ Icc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    apply integral_nonneg_of_ae
    filter_upwards [hrad] with p hp
    exact mul_nonneg (ha0.le.trans hp.1) (sq_nonneg _)
  have hQE : (∫ p, Q p ∂μ.prod ν) ≤
      2 * ∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, ‖fderiv ℝ f z‖ ^ 2 := by
    rw [hE]
    nlinarith [Real.pi_gt_three]
  have hci (ρ : ℝ) (hρ : ρ ∈ Icc a b) :
      ContinuousOn (fun t => f (c (ρ, t))) (Icc (0 : ℝ) 1) := by
    apply hf.continuousOn.comp
    · exact (continuous_circle_radius_angle.comp
        (continuous_const.prodMk continuous_id)).continuousOn
    · intro t ht
      exact hcD ⟨hρ, ht⟩
  have hdiffi : Integrable (fun t => ‖f (c (a, t)) - f (c (b, t))‖ ^ 2) ν :=
    (((hci a ⟨le_rfl, hab⟩).sub (hci b ⟨hab, le_rfl⟩)).norm.pow 2).integrableOn_Icc
  calc
    _ ≤ ∫ t, (b - a) * ∫ ρ, Q (ρ, t) ∂μ ∂ν := by
      apply integral_mono_ae hdiffi (hQi.integral_prod_right.const_mul (b - a))
      exact Eventually.of_forall fun t => radial_displacement_sq_le hf ha0 hab hb _
    _ = (b - a) * ∫ p, Q p ∂μ.prod ν := by
      rw [integral_const_mul, ← integral_prod_symm _ hQi]
    _ ≤ 2 * (b - a) * ∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, ‖fderiv ℝ f z‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hQE (sub_nonneg.mpr hab)]

theorem integral_norm_radial_boundary_sub_sq_le
    {f : ℂ → F} (hf : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hfs : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    (hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (ball (0 : ℂ) 1))
    {a : ℝ} (ha : (1 / 2 : ℝ) < a) (ha1 : a < 1) :
    (∫ t in Icc (0 : ℝ) 1,
      ‖f (circleMap 0 a (2 * Real.pi * t - Real.pi)) -
        f (circleMap 0 1 (2 * Real.pi * t - Real.pi))‖ ^ 2) ≤
      2 * (1 - a) * ∫ z in {z : ℂ | ‖z‖ ∈ Icc a 1}, ‖fderiv ℝ f z‖ ^ 2 := by
  have ha0 : 0 < a := by linarith
  let b (n : ℕ) := 1 - (1 - a) * (1 / 2 : ℝ) ^ (n + 1)
  have hab (n : ℕ) : a ≤ b n := by
    have hp : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [b]
    nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ha1.le)]
  have hb1 (n : ℕ) : b n < 1 := by
    dsimp only [b]
    exact sub_lt_self _ (mul_pos (sub_pos.mpr ha1) (pow_pos (by norm_num) _))
  have hblim : Tendsto b atTop (𝓝 1) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2)
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub (hp.const_mul (1 - a))
    simpa only [b, pow_succ, zero_mul, mul_zero, sub_zero] using hh
  let c (ρ t : ℝ) := circleMap 0 ρ (2 * Real.pi * t - Real.pi)
  have hcmem (ρ t : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) : c ρ t ∈ closedBall (0 : ℂ) 1 := by
    simp only [c, mem_closedBall, dist_zero_right, norm_circleMap_zero,
      abs_of_nonneg hρ.1, hρ.2]
  have hcc (ρ : ℝ) : Continuous (c ρ) := by
    exact continuous_circle_radius_angle.comp (f := fun t : ℝ => (ρ, t)) (continuous_const.prodMk continuous_id)
  have hfc (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) : Continuous (fun t => f (c ρ t)) := by
    exact hf.comp_continuous (hcc ρ) (fun t => hcmem ρ t hρ)
  let Q (n : ℕ) (t : ℝ) := ‖f (c a t) - f (c (b n) t)‖ ^ 2
  let Q₀ (t : ℝ) := ‖f (c a t) - f (c 1 t)‖ ^ 2
  have hQc (n : ℕ) : Continuous (Q n) :=
    ((hfc a ⟨ha0.le, ha1.le⟩).sub (hfc (b n) ⟨ha0.le.trans (hab n), (hb1 n).le⟩)).norm.pow 2
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hf).isBounded
    |>.exists_norm_le
  have hnorm (ρ t : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) : ‖f (c ρ t)‖ ≤ R :=
    hR _ (mem_image_of_mem f (hcmem ρ t hρ))
  have hQbound (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ‖Q n t‖ ≤ (2 * R) ^ 2 := by
    apply Eventually.of_forall
    intro t
    dsimp only [Q]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by
      linarith [hnorm a t ⟨ha0.le, ha1.le⟩,
        hnorm (b n) t ⟨ha0.le.trans (hab n), (hb1 n).le⟩])
  have hQlim : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Tendsto (fun n => Q n t) atTop (𝓝 (Q₀ t)) := by
    apply Eventually.of_forall
    intro t
    have hradius : Continuous (fun ρ : ℝ => c ρ t) :=
      continuous_circle_radius_angle.comp (f := fun ρ : ℝ => (ρ, t)) (continuous_id.prodMk continuous_const)
    have hcir : Tendsto (fun n => c (b n) t) atTop (𝓝 (c 1 t)) :=
      (hradius.tendsto 1).comp hblim
    have hwithin : Tendsto (fun n => c (b n) t) atTop
        (𝓝[closedBall (0 : ℂ) 1] (c 1 t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcir, Eventually.of_forall fun n =>
        hcmem (b n) t ⟨ha0.le.trans (hab n), (hb1 n).le⟩⟩
    have hfv := (hf (c 1 t) (hcmem 1 t ⟨zero_le_one, le_rfl⟩)).tendsto.comp hwithin
    exact (((tendsto_const_nhds (x := f (c a t))).sub hfv).norm).pow 2
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (2 * R) ^ 2)
    (fun n => (hQc n).aestronglyMeasurable) (integrableOn_const (by simp)) hQbound hQlim
  have hno : ∀ᵐ z : ℂ, z ∉ sphere (0 : ℂ) 1 := by
    rw [ae_iff]
    convert Measure.addHaar_sphere volume (0 : ℂ) 1 using 1
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq, not_not]
  have hEi : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) {z : ℂ | ‖z‖ ∈ Icc a 1} := by
    apply hE.mono_set_ae
    change ∀ᵐ z : ℂ, ‖z‖ ∈ Icc a 1 → z ∈ ball (0 : ℂ) 1
    filter_upwards [hno] with z hz
    intro hza
    have hne : ‖z‖ ≠ 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    exact mem_ball_zero_iff.mpr (lt_of_le_of_ne hza.2 hne)
  have hE0 : 0 ≤ ∫ z in {z : ℂ | ‖z‖ ∈ Icc a 1}, ‖fderiv ℝ f z‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  have he := integral_radial_displacement_sq_le_interior hfs ha (hab n) (hb1 n)
  have hsub : {z : ℂ | ‖z‖ ∈ Icc a (b n)} ⊆ {z : ℂ | ‖z‖ ∈ Icc a 1} := by
    intro z hz
    exact ⟨hz.1, hz.2.trans (hb1 n).le⟩
  have hmono : (∫ z in {z : ℂ | ‖z‖ ∈ Icc a (b n)}, ‖fderiv ℝ f z‖ ^ 2) ≤
      ∫ z in {z : ℂ | ‖z‖ ∈ Icc a 1}, ‖fderiv ℝ f z‖ ^ 2 :=
    setIntegral_mono_set hEi (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallySubset
  exact he.trans ((mul_le_mul_of_nonneg_left hmono (by nlinarith [hab n])).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [hb1 n]) hE0))

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_inner_circle_energy_le_collar_energy
    {f : ℂ → F} (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    (hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (ball (0 : ℂ) 1))
    {h : ℝ} (hh : 0 < h) (hhhalf : h < 1 / 2) :
    ∃ a ∈ Icc (1 - h) (1 - h / 2),
      h * (∫ t in Icc (0 : ℝ) 1,
        ‖deriv (fun t => f (circleMap 0 a (2 * Real.pi * t - Real.pi))) t‖ ^ 2) ≤
        4 * Real.pi * ∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h) 1}, ‖fderiv ℝ f z‖ ^ 2 := by
  let R := 1 - h / 4
  have hR0 : 0 < R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hRbound : 1 - h / 2 < R := by dsimp only [R]; linarith
  have hlo : 0 < 1 - h := by linarith
  have horder : 1 - h < 1 - h / 2 := by linarith
  have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR1
  obtain ⟨L, hL⟩ := (hf.mono hsub).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℂ) R) (isCompact_closedBall (0 : ℂ) R)
  obtain ⟨g, K, hg, hfg⟩ := hL.exists_lipschitz_extension
  have hderiv {z : ℂ} (hz : ‖z‖ < R) : fderiv ℝ f z = fderiv ℝ g z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_ball.mem_nhds
      (show z ∈ ball (0 : ℂ) R from by simpa only [mem_ball, dist_zero_right] using hz)] with y hy
    exact hfg (ball_subset_closedBall hy)
  have hloop {a : ℝ} (ha : a ∈ Icc (1 - h) (1 - h / 2)) :
      (fun t : ℝ => f (circleMap 0 a (2 * Real.pi * t - Real.pi))) =
        (fun t : ℝ => g (circleMap 0 a (2 * Real.pi * t - Real.pi))) := by
    funext t
    apply hfg
    rw [mem_closedBall, dist_zero_right, norm_circleMap_zero,
      abs_of_pos (hlo.trans_le ha.1)]
    exact ha.2.trans hRbound.le
  let Eg : ℝ → ℝ := fun a => ∫ t in Icc (0 : ℝ) 1,
    ‖deriv (fun t => g (circleMap 0 a (2 * Real.pi * t - Real.pi))) t‖ ^ 2
  have hEg : IntegrableOn Eg (Icc (1 - h) (1 - h / 2)) :=
    integrableOn_integral_norm_sq_deriv_circleMap hg hlo horder.le
  have hmeasure : volume (Icc (1 - h) (1 - h / 2)) ≠ 0 := by
    rw [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  obtain ⟨a, ha, hEa⟩ := exists_le_setAverage hmeasure isCompact_Icc.measure_ne_top hEg
  have hlength : (1 - h / 2) - (1 - h) = h / 2 := by ring
  have hmean : (⨍ a in Icc (1 - h) (1 - h / 2), Eg a) =
      (h / 2)⁻¹ * ∫ a in Icc (1 - h) (1 - h / 2), Eg a := by
    rw [setAverage_eq]
    simp only [Measure.real, Real.volume_Icc, hlength, ENNReal.toReal_ofReal (half_pos hh).le,
      smul_eq_mul]
  rw [hmean] at hEa
  have hchosen : h * Eg a ≤ 2 * ∫ a in Icc (1 - h) (1 - h / 2), Eg a := by
    have hx := mul_le_mul_of_nonneg_left hEa hh.le
    apply hx.trans_eq
    field_simp
  have hpolar : (∫ a in Icc (1 - h) (1 - h / 2), Eg a) ≤
      (2 * Real.pi * (1 - h / 2)) *
        ∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h) (1 - h / 2)}, ‖fderiv ℝ g z‖ ^ 2 :=
    integral_norm_sq_deriv_circleMap_radial_le hg hlo horder.le
  have hannulus :
      (∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h) (1 - h / 2)}, ‖fderiv ℝ g z‖ ^ 2) =
        ∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h) (1 - h / 2)}, ‖fderiv ℝ f z‖ ^ 2 := by
    apply setIntegral_congr_fun
      ((isClosed_Icc.preimage continuous_norm).measurableSet)
    intro z hz
    change ‖fderiv ℝ g z‖ ^ 2 = ‖fderiv ℝ f z‖ ^ 2
    rw [hderiv (hz.2.trans_lt hRbound)]
  rw [hannulus] at hpolar
  have hzero : ∀ᵐ z : ℂ ∂volume, z ∉ sphere (0 : ℂ) 1 := by
    rw [ae_iff]
    convert Measure.addHaar_sphere volume (0 : ℂ) 1 using 1
    congr 1
    ext z
    simp only [mem_ofPred_eq, not_not]
  have hcollarInt : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2)
      {z : ℂ | ‖z‖ ∈ Icc (1 - h) 1} := by
    apply hE.mono_set_ae
    filter_upwards [hzero] with z hz hzc
    change dist z 0 < 1
    rw [dist_zero_right]
    have hne : ‖z‖ ≠ 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    exact lt_of_le_of_ne hzc.2 hne
  have hmono :
      (∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h) (1 - h / 2)}, ‖fderiv ℝ f z‖ ^ 2) ≤
        ∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h) 1}, ‖fderiv ℝ f z‖ ^ 2 :=
    setIntegral_mono_set hcollarInt (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun z hz => ⟨hz.1, hz.2.trans (by linarith)⟩)
  have hcollar0 : 0 ≤ ∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h) 1}, ‖fderiv ℝ f z‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  refine ⟨a, ha, ?_⟩
  rw [hloop ha]
  change h * Eg a ≤ _
  have hpolarmul := mul_le_mul_of_nonneg_left hpolar (by norm_num : (0 : ℝ) ≤ 2)
  have hcoeff : 0 ≤ 4 * Real.pi * (1 - h / 2) :=
    mul_nonneg (by positivity) (by linarith)
  have hmonomul := mul_le_mul_of_nonneg_left hmono hcoeff
  have hRle : 4 * Real.pi * (1 - h / 2) ≤ 4 * Real.pi := by
    nlinarith [Real.pi_pos]
  exact hchosen.trans (hpolarmul.trans (by
    calc
      _ = (4 * Real.pi * (1 - h / 2)) *
          (∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h) (1 - h / 2)}, ‖fderiv ℝ f z‖ ^ 2) := by ring
      _ ≤ (4 * Real.pi * (1 - h / 2)) *
          (∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h) 1}, ‖fderiv ℝ f z‖ ^ 2) := hmonomul
      _ ≤ _ := mul_le_mul_of_nonneg_right hRle hcollar0))

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_inner_radii_tendsto_scaled_boundary_rates
    {f : ℂ → F} (hf : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hfs : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    (hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (ball (0 : ℂ) 1))
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n ∧ h n < 1 / 2)
    (hh0 : Tendsto h atTop (𝓝 0))
    (b : ℕ → ℝ → F) (Kb : ℕ → ℝ≥0) (hb : ∀ n, LipschitzWith (Kb n) (b n))
    (hgap : Tendsto (fun n => (h n)⁻¹ * ∫ t in Icc (0 : ℝ) 1,
      ‖f (circleMap 0 1 (2 * Real.pi * t - Real.pi)) - b n t‖ ^ 2) atTop (𝓝 0))
    (hder : Tendsto (fun n => h n * ∫ t in Icc (0 : ℝ) 1, ‖deriv (b n) t‖ ^ 2)
      atTop (𝓝 0)) :
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ Icc (1 - h n) (1 - h n / 2)) ∧
      Tendsto a atTop (𝓝 1) ∧
      Tendsto (fun n => (1 - a n)⁻¹ * ∫ t in Icc (0 : ℝ) 1,
        ‖f (circleMap 0 (a n) (2 * Real.pi * t - Real.pi)) - b n t‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (1 - a n) * ∫ t in Icc (0 : ℝ) 1,
        ‖deriv (fun t => f (circleMap 0 (a n) (2 * Real.pi * t - Real.pi))) t‖ ^ 2 +
          ‖deriv (b n) t‖ ^ 2) atTop (𝓝 0) := by
  let e (z : ℂ) := ‖fderiv ℝ f z‖ ^ 2
  have hno : ∀ᵐ z : ℂ ∂volume, z ∉ sphere (0 : ℂ) 1 :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : ℂ) 1)
  have hEc : IntegrableOn e (closedBall (0 : ℂ) 1) := by
    apply hE.mono_set_ae
    filter_upwards [hno] with z hz hzc
    exact lt_of_le_of_ne hzc hz
  let E (n : ℕ) := ∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h n) 1}, e z
  have hE0 (n : ℕ) : 0 ≤ E n := integral_nonneg fun z => sq_nonneg _
  have hElim : Tendsto E atTop (𝓝 0) := by
    have hr : Tendsto (fun n => 1 - h n) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hh0
    have hlim := tendsto_integral_closedBall_sdiff_of_tendsto_radius hEc
      (Measure.addHaar_sphere volume (0 : ℂ) 1) hr
    simpa only [integral_closedBall_sdiff_eq_integral_norm_annulus_complex,
      dist_zero_right, E] using hlim
  choose a ha hchosen using fun n => exists_inner_circle_energy_le_collar_energy hfs hE
    (hh n).1 (hh n).2
  have ha0 (n : ℕ) : 0 < a n := by linarith [(ha n).1, (hh n).2]
  have ha1 (n : ℕ) : a n < 1 := by linarith [(ha n).2, (hh n).1]
  have hahalf (n : ℕ) : 1 / 2 < a n := by linarith [(ha n).1, (hh n).2]
  have halim : Tendsto a atTop (𝓝 1) := by
    have hlo : Tendsto (fun n => 1 - h n) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hh0
    have hhi : Tendsto (fun n => 1 - h n / 2) atTop (𝓝 1) := by
      simpa only [zero_div, sub_zero] using tendsto_const_nhds.sub (hh0.div_const 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => (ha n).1) (fun n => (ha n).2)
  let width (n : ℕ) := 1 - a n
  have hw0 (n : ℕ) : 0 < width n := sub_pos.mpr (ha1 n)
  have hwh (n : ℕ) : width n ≤ h n := by dsimp only [width]; linarith [(ha n).1]
  have hhw (n : ℕ) : h n / 2 ≤ width n := by dsimp only [width]; linarith [(ha n).2]
  let inn (n : ℕ) (t : ℝ) := f (circleMap 0 (a n) (2 * Real.pi * t - Real.pi))
  let out (t : ℝ) := f (circleMap 0 1 (2 * Real.pi * t - Real.pi))
  let gap (n : ℕ) := ∫ t in Icc (0 : ℝ) 1, ‖out t - b n t‖ ^ 2
  have hcont (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
      Continuous (fun t => f (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) := by
    apply hf.comp_continuous (by unfold circleMap; fun_prop)
    intro t
    rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hρ.1]
    exact hρ.2
  have hrad (n : ℕ) :
      (width n)⁻¹ * (∫ t in Icc (0 : ℝ) 1, ‖inn n t - out t‖ ^ 2) ≤ 2 * E n := by
    have hbound := integral_norm_radial_boundary_sub_sq_le hf hfs hE (hahalf n) (ha1 n)
    have hmono : (∫ z in {z : ℂ | ‖z‖ ∈ Icc (a n) 1}, e z) ≤ E n := by
      apply setIntegral_mono_set (s := {z : ℂ | ‖z‖ ∈ Icc (a n) 1}) (t := {z : ℂ | ‖z‖ ∈ Icc (1 - h n) 1})
        (hEc.mono_set (fun z hz => by
        simpa only [mem_closedBall, dist_zero_right] using hz.2))
        (Eventually.of_forall fun z => sq_nonneg _) (Eventually.of_forall fun z hz => ⟨
          (ha n).1.trans hz.1, hz.2⟩)
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (hw0 n).le)
    have hwne : width n ≠ 0 := (hw0 n).ne'
    change (width n)⁻¹ * _ ≤ _
    calc
      _ ≤ (width n)⁻¹ * (2 * width n * ∫ z in {z : ℂ | ‖z‖ ∈ Icc (a n) 1}, e z) := hmul
      _ = 2 * ∫ z in {z : ℂ | ‖z‖ ∈ Icc (a n) 1}, e z := by field_simp
      _ ≤ 2 * E n := mul_le_mul_of_nonneg_left hmono (by norm_num)
  have hgap0 (n : ℕ) : 0 ≤ gap n := integral_nonneg fun t => sq_nonneg _
  have hgaplim : Tendsto (fun n => (width n)⁻¹ * ∫ t in Icc (0 : ℝ) 1,
      ‖inn n t - b n t‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (inv_nonneg.mpr (hw0 n).le)
      (integral_nonneg fun t => sq_nonneg _)) ?_
      (by simpa only [mul_zero, add_zero] using (hElim.const_mul 4).add (hgap.const_mul 4))
    intro n
    have hi : IntegrableOn (fun t => ‖inn n t - b n t‖ ^ 2) (Icc (0 : ℝ) 1) :=
      (((hcont (a n) ⟨(ha0 n).le, (ha1 n).le⟩).sub (hb n).continuous).norm.pow 2).integrableOn_Icc
    have hir : IntegrableOn (fun t => ‖inn n t - out t‖ ^ 2) (Icc (0 : ℝ) 1) :=
      (((hcont (a n) ⟨(ha0 n).le, (ha1 n).le⟩).sub
        (hcont 1 ⟨zero_le_one, le_rfl⟩)).norm.pow 2).integrableOn_Icc
    have hob : IntegrableOn (fun t => ‖out t - b n t‖ ^ 2) (Icc (0 : ℝ) 1) :=
      (((hcont 1 ⟨zero_le_one, le_rfl⟩).sub (hb n).continuous).norm.pow 2).integrableOn_Icc
    have htri : (∫ t in Icc (0 : ℝ) 1, ‖inn n t - b n t‖ ^ 2) ≤
        2 * (∫ t in Icc (0 : ℝ) 1, ‖inn n t - out t‖ ^ 2) + 2 * gap n := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hir.const_mul 2) (hob.const_mul 2)]
      apply integral_mono hi ((hir.const_mul 2).add (hob.const_mul 2))
      intro t
      have ht := norm_sub_le_norm_sub_add_norm_sub (inn n t) (out t) (b n t)
      change ‖inn n t - b n t‖ ^ 2 ≤ 2 * ‖inn n t - out t‖ ^ 2 + 2 * ‖out t - b n t‖ ^ 2
      have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
      nlinarith [sq_nonneg (‖inn n t - out t‖ - ‖out t - b n t‖)]
    have hinv : (width n)⁻¹ ≤ 2 * (h n)⁻¹ := by
      calc
        _ ≤ (h n / 2)⁻¹ := inv_anti₀ (half_pos (hh n).1) (hhw n)
        _ = 2 * (h n)⁻¹ := by rw [inv_div, div_eq_mul_inv]
    have hm := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (hw0 n).le)
    have hg := mul_le_mul_of_nonneg_right hinv (hgap0 n)
    nlinarith [hrad n]
  have hinnerlim : Tendsto (fun n => width n * ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (inn n) t‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (hw0 n).le (integral_nonneg fun t => sq_nonneg _)) ?_
      (by simpa only [mul_zero] using hElim.const_mul (4 * Real.pi))
    intro n
    exact (mul_le_mul_of_nonneg_right (hwh n) (integral_nonneg fun t => sq_nonneg _)).trans
      (hchosen n)
  have houterlim : Tendsto (fun n => width n * ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (b n) t‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (hw0 n).le (integral_nonneg fun t => sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_right (hwh n) (integral_nonneg fun t => sq_nonneg _)) hder
  refine ⟨a, ha, halim, hgaplim, ?_⟩
  have hinni (n : ℕ) : IntegrableOn (fun t => ‖deriv (inn n) t‖ ^ 2) (Icc (0 : ℝ) 1) := by
    have hsm : ContDiff ℝ 1 (inn n) := by
      have hθ : ContDiff ℝ 1 (fun t : ℝ => (2 * Real.pi * t - Real.pi)) := by fun_prop
      have hcomplex : ContDiff ℝ 1 (fun t : ℝ =>
          (↑(2 * Real.pi * t - Real.pi) : ℂ)) := Complex.ofRealCLM.contDiff.comp hθ
      have hc : ContDiff ℝ 1 (fun t : ℝ => circleMap 0 (a n) (2 * Real.pi * t - Real.pi)) := by
        simpa only [circleMap, zero_add] using
          contDiff_const.mul (hcomplex.mul contDiff_const).cexp
      apply hfs.comp_contDiff hc
      intro t
      rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos (ha0 n)]
      exact ha1 n
    exact (hsm.continuous_deriv le_rfl).norm.pow 2 |>.integrableOn_Icc
  have hbni (n : ℕ) : IntegrableOn (fun t => ‖deriv (b n) t‖ ^ 2) (Icc (0 : ℝ) 1) := by
    have hm : MemLp (deriv (b n)) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
      MemLp.of_bound (aestronglyMeasurable_deriv _ _) (Kb n)
        (Eventually.of_forall fun t => norm_deriv_le_of_lipschitz (hb n))
    exact hm.norm.integrable_sq
  have ht := hinnerlim.add houterlim
  simp only [add_zero] at ht
  convert ht using 1
  funext n
  rw [integral_add (hinni n) (hbni n), mul_add]

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/RadialEnergy.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Interpolation/MonotoneBoundary.lean ======
section


noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem intervalIntegrable_norm_deriv_sq_of_lipschitz
    {f : ℝ → F} {K : ℝ≥0} (hf : LipschitzWith K f) (a b : ℝ) :
    IntervalIntegrable (fun t => ‖deriv f t‖ ^ 2) volume a b := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : IsFiniteMeasure (volume.restrict (uIcc a b)) :=
    isFiniteMeasure_restrict.mpr isCompact_uIcc.measure_lt_top.ne
  have hLp : MemLp (deriv f) 2 (volume.restrict (uIcc a b)) := by
    apply MemLp.of_bound (aestronglyMeasurable_deriv f _) (K : ℝ)
    exact Filter.Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hf
  exact (intervalIntegrable_iff').mpr hLp.norm.integrable_sq

theorem integral_deriv_comp_piecewise_affine_lift_sq_le
    (ψ g : CircleDeg1Lift) {N : ℕ} (hN : 0 < N)
    (hcell : ∀ i < N, ∀ t ∈ Icc (i / (N : ℝ)) ((i + 1 : ℕ) / (N : ℝ)),
      g t = ψ (i / (N : ℝ)) +
        (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) * ((N : ℝ) * t - i))
    {Kg KΓ : ℝ≥0} (hg : LipschitzWith Kg g) {Γ : ℝ → F} (hΓ : LipschitzWith KΓ Γ) :
    (N : ℝ)⁻¹ * (∫ t in Icc (0 : ℝ) 1, ‖deriv (Γ ∘ g) t‖ ^ 2) ≤
      (KΓ : ℝ) ^ 2 * ∑ i ∈ Finset.range N,
        (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) ^ 2 := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  let a := fun i : ℕ => i / (N : ℝ)
  let Δ := fun i : ℕ => ψ (a (i + 1)) - ψ (a i)
  let b : ℝ → F := Γ ∘ g
  have hb : LipschitzWith (KΓ * Kg) b := hΓ.comp hg
  have hai (i : ℕ) : a i ≤ a (i + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hNp.le
  have hint (i : ℕ) : IntervalIntegrable (fun t => ‖deriv b t‖ ^ 2) volume (a i) (a (i + 1)) :=
    intervalIntegrable_norm_deriv_sq_of_lipschitz hb _ _
  have hpart (i : ℕ) (hi : i < N) :
      (∫ t in a i..a (i + 1), ‖deriv b t‖ ^ 2) ≤ (KΓ : ℝ) ^ 2 * N * (Δ i) ^ 2 := by
    let L : ℝ≥0 := ⟨(KΓ : ℝ) * (N : ℝ) * Δ i, by
      have hd : 0 ≤ Δ i := ψ.uniform_partition_increment_nonneg N i
      positivity⟩
    have hlocal : LipschitzOnWith L b (Icc (a i) (a (i + 1))) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      apply (hΓ.dist_le_mul (g x) (g y)).trans
      rw [hcell i hi x hx, hcell i hi y hy]
      have heq : ψ (a i) + Δ i * ((N : ℝ) * x - i) -
          (ψ (a i) + Δ i * ((N : ℝ) * y - i)) = Δ i * (N : ℝ) * (x - y) := by ring
      rw [Real.dist_eq, heq, abs_mul, abs_mul,
        abs_of_nonneg (ψ.uniform_partition_increment_nonneg N i), abs_of_pos hNp]
      change (KΓ : ℝ) * (Δ i * (N : ℝ) * |x - y|) ≤
        ((KΓ : ℝ) * (N : ℝ) * Δ i) * dist x y
      rw [Real.dist_eq]
      ring_nf
      exact le_rfl
    have hpoint (t : ℝ) (ht : t ∈ Ioo (a i) (a (i + 1))) : ‖deriv b t‖ ^ 2 ≤ (L : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) L.coe_nonneg).mpr
        (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hlocal)
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (hai i) (hint i)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (L : ℝ) ^ 2) volume _ _) hpoint
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have heq : (a (i + 1) - a i) * (L : ℝ) ^ 2 = (KΓ : ℝ) ^ 2 * N * (Δ i) ^ 2 := by
      change (a (i + 1) - a i) * ((KΓ : ℝ) * (N : ℝ) * Δ i) ^ 2 = _
      dsimp only [a]
      push_cast
      field_simp
      ring
    exact h.trans_eq heq
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := a) (n := N) (fun i hi => hint i)
  have h01 : (∫ t in Icc (0 : ℝ) 1, ‖deriv b t‖ ^ 2) =
      ∑ i ∈ Finset.range N, ∫ t in a i..a (i + 1), ‖deriv b t‖ ^ 2 := by
    rw [hsum]
    simp only [a, Nat.cast_zero, zero_div, div_self hNp.ne']
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  change (N : ℝ)⁻¹ * (∫ t in Icc (0 : ℝ) 1, ‖deriv b t‖ ^ 2) ≤ _
  rw [h01]
  apply (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi => hpart i (Finset.mem_range.mp hi))
      (inv_nonneg.mpr hNp.le)).trans_eq
  rw [← Finset.mul_sum]
  change (N : ℝ)⁻¹ *
    (((KΓ : ℝ) ^ 2 * (N : ℝ)) * ∑ i ∈ Finset.range N, Δ i ^ 2) = _
  dsimp only [Δ, a]
  field_simp

omit [NormedSpace ℝ F] [CompleteSpace F] in
theorem integral_comp_monotone_lift_sub_sq_le_of_grid_knots
    (ψ g : CircleDeg1Lift) (hψ : Continuous ψ) {N : ℕ} (hN : 0 < N)
    (hknots : ∀ i ≤ N, g (i / (N : ℝ)) = ψ (i / (N : ℝ)))
    {Kg KΓ : ℝ≥0} (hg : LipschitzWith Kg g) {Γ : ℝ → F} (hΓ : LipschitzWith KΓ Γ) :
    (N : ℝ) * (∫ t in Icc (0 : ℝ) 1, ‖Γ (g t) - Γ (ψ t)‖ ^ 2) ≤
      (KΓ : ℝ) ^ 2 * ∑ i ∈ Finset.range N,
        (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) ^ 2 := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  let a := fun i : ℕ => i / (N : ℝ)
  let Δ := fun i : ℕ => ψ (a (i + 1)) - ψ (a i)
  let e := fun t => ‖Γ (g t) - Γ (ψ t)‖ ^ 2
  have he : Continuous e := ((hΓ.continuous.comp hg.continuous).sub
    (hΓ.continuous.comp hψ)).norm.pow 2
  have hai (i : ℕ) : a i ≤ a (i + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hNp.le
  have hpart (i : ℕ) (hi : i < N) :
      (∫ t in a i..a (i + 1), e t) ≤ (N : ℝ)⁻¹ * (KΓ : ℝ) ^ 2 * (Δ i) ^ 2 := by
    have hpoint (t : ℝ) (ht : t ∈ Icc (a i) (a (i + 1))) :
        e t ≤ (KΓ : ℝ) ^ 2 * (Δ i) ^ 2 := by
      have hglo := g.monotone ht.1
      have hghi := g.monotone ht.2
      rw [hknots i hi.le] at hglo
      rw [hknots (i + 1) (by omega)] at hghi
      have hψlo := ψ.monotone ht.1
      have hψhi := ψ.monotone ht.2
      have hdiff : dist (g t) (ψ t) ≤ Δ i := by
        rw [Real.dist_eq, abs_le]
        constructor <;> dsimp only [Δ] <;> linarith
      have hn : ‖Γ (g t) - Γ (ψ t)‖ ≤ (KΓ : ℝ) * Δ i := by
        rw [← dist_eq_norm]
        exact (hΓ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hdiff KΓ.coe_nonneg)
      have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg KΓ.coe_nonneg
        (ψ.uniform_partition_increment_nonneg N i))).mpr hn
      simpa only [mul_pow] using h
    have h := intervalIntegral.integral_mono_on (hai i) (he.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (KΓ : ℝ) ^ 2 * (Δ i) ^ 2)
        volume _ _) hpoint
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    apply h.trans_eq
    dsimp only [a]
    push_cast
    field_simp
    ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := a) (n := N) (fun _ _ => he.intervalIntegrable _ _)
  have h01 : (∫ t in Icc (0 : ℝ) 1, e t) =
      ∑ i ∈ Finset.range N, ∫ t in a i..a (i + 1), e t := by
    rw [hsum]
    simp only [a, Nat.cast_zero, zero_div, div_self hNp.ne']
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  change (N : ℝ) * (∫ t in Icc (0 : ℝ) 1, e t) ≤ _
  rw [h01]
  apply (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi => hpart i (Finset.mem_range.mp hi)) hNp.le).trans_eq
  rw [← Finset.mul_sum]
  dsimp only [Δ, a]
  field_simp

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

theorem integral_Icc_comp_sub_eq_of_periodic {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (d : ℝ) :
    (∫ t in Icc (0 : ℝ) 1, f (t - d)) = ∫ t in Icc (0 : ℝ) 1, f t := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right]
  have h := hf.intervalIntegral_add_eq (-d) 0
  simpa only [zero_add, add_zero, zero_sub, sub_eq_add_neg, add_comm] using h

theorem integral_deriv_comp_sub_sq_eq_of_periodic
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Function.Periodic f 1) (d : ℝ) :
    (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun s => f (s - d)) t‖ ^ 2) =
      ∫ t in Icc (0 : ℝ) 1, ‖deriv f t‖ ^ 2 := by
  have hder : Function.Periodic (deriv f) 1 := by
    intro t
    have heq : (fun s => f (s + 1)) = f := funext hf
    rw [← deriv_comp_add_const, heq]
  simp only [deriv_comp_sub_const]
  have hper : Function.Periodic (fun t => ‖deriv f t‖ ^ 2) 1 := by
    intro t
    change ‖deriv f (t + 1)‖ ^ 2 = ‖deriv f t‖ ^ 2
    rw [hder]
  exact integral_Icc_comp_sub_eq_of_periodic hper d

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_periodic_spline_boundary_approximation
    (ψ : CircleDeg1Lift) (hψ : Continuous ψ) {Γ : ℝ → F} {KΓ : ℝ≥0}
    (hΓ : LipschitzWith KΓ Γ) (hΓper : Function.Periodic Γ 1) :
    ∃ g : ℕ → CircleDeg1Lift,
      (∀ n, LipschitzWith ((3 * (n + 1) : ℕ) : ℝ≥0) (g n)) ∧
      (∀ (n i : ℕ), i < 3 * (n + 1) → ∀ t ∈ Icc (i / ((3 * (n + 1) : ℕ) : ℝ))
        ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)),
        g n t = ψ (i / ((3 * (n + 1) : ℕ) : ℝ)) +
          (ψ ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)) -
            ψ (i / ((3 * (n + 1) : ℕ) : ℝ))) * (((3 * (n + 1) : ℕ) : ℝ) * t - i)) ∧
      (∀ n, g n 0 = ψ 0 ∧ g n (1 / 3) = ψ (1 / 3) ∧ g n (2 / 3) = ψ (2 / 3)) ∧
      (∀ n, Function.Periodic (Γ ∘ g n) 1) ∧
      (∀ n, LipschitzWith (KΓ * ((3 * (n + 1) : ℕ) : ℝ≥0)) (Γ ∘ g n)) ∧
      TendstoUniformly (fun n t => Γ (g n t)) (Γ ∘ ψ) atTop ∧
      (∀ n,
        (((3 * (n + 1) : ℕ) : ℝ))⁻¹ *
          (∫ t in Icc (0 : ℝ) 1, ‖deriv (Γ ∘ g n) t‖ ^ 2) ≤
            (KΓ : ℝ) ^ 2 * ∑ i ∈ Finset.range (3 * (n + 1)),
              (ψ ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)) -
                ψ (i / ((3 * (n + 1) : ℕ) : ℝ))) ^ 2) ∧
      (∀ n,
        (((3 * (n + 1) : ℕ) : ℝ)) *
          (∫ t in Icc (0 : ℝ) 1, ‖Γ (g n t) - Γ (ψ t)‖ ^ 2) ≤
            (KΓ : ℝ) ^ 2 * ∑ i ∈ Finset.range (3 * (n + 1)),
              (ψ ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)) -
                ψ (i / ((3 * (n + 1) : ℕ) : ℝ))) ^ 2) ∧
      Tendsto (fun n => (((3 * (n + 1) : ℕ) : ℝ))⁻¹ *
        (∫ t in Icc (0 : ℝ) 1, ‖deriv (Γ ∘ g n) t‖ ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun n => (((3 * (n + 1) : ℕ) : ℝ)) *
        (∫ t in Icc (0 : ℝ) 1, ‖Γ (g n t) - Γ (ψ t)‖ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨g, hLip, hcell, hknots, hmarks, hconv, hsum⟩ :=
    ψ.exists_uniform_piecewise_affine_sequence hψ
  have hper (n : ℕ) : Function.Periodic (Γ ∘ g n) 1 := by
    intro t
    change Γ (g n (t + 1)) = Γ (g n t)
    rw [(g n).map_add_one, hΓper]
  have hder (n : ℕ) := integral_deriv_comp_piecewise_affine_lift_sq_le ψ (g n)
    (show 0 < 3 * (n + 1) by omega) (hcell n) (hLip n) hΓ
  have herr (n : ℕ) := integral_comp_monotone_lift_sub_sq_le_of_grid_knots ψ (g n) hψ
    (show 0 < 3 * (n + 1) by omega) (hknots n) (hLip n) hΓ
  have hlim := hsum.const_mul ((KΓ : ℝ) ^ 2)
  simp only [mul_zero] at hlim
  refine ⟨g, hLip, hcell, hmarks, hper, (fun n => hΓ.comp (hLip n)),
    hΓ.uniformContinuous.comp_tendstoUniformly hconv, hder, herr, ?_, ?_⟩
  · exact squeeze_zero (fun n => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (integral_nonneg fun t => sq_nonneg _)) hder hlim
  · exact squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _)
      (integral_nonneg fun t => sq_nonneg _)) herr hlim

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Interpolation/MonotoneBoundary.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Interpolation/BoundaryRecovery.lean ======
section


section

noncomputable section

open Set Metric
open scoped NNReal ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_lipschitz_inner_disk_rescaling
    {f : ℂ → F} (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ (v : ℂ → F) (L : ℝ≥0), LipschitzWith L v ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, v z = f (a • z) := by
  have hfa : ContDiffOn ℝ 1 f (closedBall (0 : ℂ) a) :=
    hf.mono (closedBall_subset_ball ha1)
  obtain ⟨K, hK⟩ := hfa.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℂ) a) (isCompact_closedBall (0 : ℂ) a)
  let e : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ
  have he : MapsTo e (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) a) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    change ‖a • z‖ ≤ a
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    have hz1 : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    nlinarith
  have hfe : LipschitzOnWith (K * ‖e‖₊) (f ∘ e) (closedBall (0 : ℂ) 1) :=
    hK.comp e.lipschitzWith.lipschitzOnWith he
  obtain ⟨v, L, hv, heq⟩ := hfe.exists_lipschitz_extension
  exact ⟨v, L, hv, fun z hz => (heq hz).symm⟩

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Filter Metric
open DifferentialGeometry.Topology
open scoped NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis

private theorem exists_circle_phase {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℝ, circleMap 0 1 (2 * Real.pi * t - Real.pi) = z := by
  refine ⟨(Complex.arg z + Real.pi) / (2 * Real.pi), ?_⟩
  have heq : 2 * Real.pi * ((Complex.arg z + Real.pi) / (2 * Real.pi)) - Real.pi =
      Complex.arg z := by field_simp; ring
  rw [heq]
  have h := Complex.norm_mul_exp_arg_mul_I z
  simpa only [circleMap, zero_add, Complex.ofReal_one, one_mul, hz] using h

private theorem shell_projection_distances {a : ℝ} {z : ℂ}
    (haz : a ≤ ‖z‖) (hz : ‖z‖ ≤ 1) :
    dist (thinAnnulusProjection 1 z) z ≤ 1 - a ∧
      dist (a • thinAnnulusProjection 1 z) z ≤ 1 - a := by
  have hp : ‖(radialDirection z : ℂ)‖ = 1 := Circle.norm_coe _
  have heq : z = ‖z‖ • (radialDirection z : ℂ) := (radialDirection_reconstruct z).symm
  have hsub1 : thinAnnulusProjection 1 z - z =
      (1 - ‖z‖) • (radialDirection z : ℂ) := by
    calc
      _ = (1 : ℝ) • (radialDirection z : ℂ) -
          ‖z‖ • (radialDirection z : ℂ) := congrArg₂ (fun x y : ℂ => x - y) rfl heq
      _ = _ := (sub_smul _ _ _).symm
  have hsub2 : a • thinAnnulusProjection 1 z - z =
      (a - ‖z‖) • (radialDirection z : ℂ) := by
    calc
      _ = a • (radialDirection z : ℂ) - ‖z‖ • (radialDirection z : ℂ) := by
        rw [thinAnnulusProjection, one_smul]
        exact congrArg (fun y : ℂ => a • (radialDirection z : ℂ) - y) heq
      _ = _ := (sub_smul _ _ _).symm
  have h1 : dist (thinAnnulusProjection 1 z) z = 1 - ‖z‖ := by
    rw [dist_eq_norm, hsub1, norm_smul,
      Real.norm_eq_abs, hp, mul_one, abs_of_nonneg (sub_nonneg.mpr hz)]
  have h2 : dist (a • thinAnnulusProjection 1 z) z = ‖z‖ - a := by
    rw [dist_eq_norm, hsub2, norm_smul, Real.norm_eq_abs, hp, mul_one,
      abs_of_nonpos (sub_nonpos.mpr haz), neg_sub]
  constructor <;> linarith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_thin_annulus_recovery_maps
    {K U : Set F} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : ℂ → F) (hf : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hfD : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    (hfK : MapsTo f (closedBall (0 : ℂ) 1) K)
    (T : F → F) (hT : Differentiable ℝ T) {LT : ℝ≥0}
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hTK : ∀ y ∈ K, T y = y)
    (hTU : MapsTo T U K)
    (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 1) (halim : Tendsto a atTop (𝓝 1))
    (b : ℕ → ℝ → F) (hb : ∀ n, Function.Periodic (b n) 1)
    (Lb : ℕ → ℝ≥0) (hbLip : ∀ n, LipschitzWith (Lb n) (b n))
    (hbK : ∀ n t, b n t ∈ K)
    (hblim : TendstoUniformly b (fun t => f (circleMap 0 1 (2 * Real.pi * t - Real.pi))) atTop)
    (p : F) :
    ∃ (v : ℕ → ℂ → F) (Lv : ℕ → ℝ≥0),
      (∀ n, LipschitzWith (Lv n) (v n)) ∧
      (∀ n z, z ∈ closedBall (0 : ℂ) 1 → v n z = f (a n • z)) ∧
      let u : ℕ → ℂ → F := fun n => periodicLoopCone p (hb n)
      let W : ℕ → ℂ → F := fun n => attachThinAnnulus (u n) (v n) T 1 (1 - a n)
      (∀ n, ∃ L : ℝ≥0, LipschitzWith L (W n)) ∧
      (∀ n z, ‖z‖ ≤ a n → W n z = f z) ∧
      (∀ n t, W n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) = b n t) ∧
      (∀ᶠ n in atTop, MapsTo (W n) (closedBall (0 : ℂ) 1) K) ∧
      TendstoUniformlyOn W f atTop (closedBall (0 : ℂ) 1) := by
  choose v Lv hv hveq using fun n => exists_lipschitz_inner_disk_rescaling hfD (ha n).1 (ha n).2
  let u : ℕ → ℂ → F := fun n => periodicLoopCone p (hb n)
  let W : ℕ → ℂ → F := fun n => attachThinAnnulus (u n) (v n) T 1 (1 - a n)
  have hTLip : LipschitzWith LT T := lipschitzWith_of_nnnorm_fderiv_le hT hLT
  have hau (n : ℕ) : 0 < 1 - a n := sub_pos.mpr (ha n).2
  have hal (n : ℕ) : 1 - a n < 1 := by linarith [(ha n).1]
  have huLip (n : ℕ) : ∃ L : ℝ≥0, LipschitzWith L (u n) :=
    exists_lipschitzWith_periodicLoopCone p (hb n) (hbLip n)
  have huK (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : u n z ∈ K := by
    obtain ⟨t, rfl⟩ := exists_circle_phase hz
    rw [show u n = periodicLoopCone p (hb n) from rfl, periodicLoopCone_boundary]
    exact hbK n t
  have hvK (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : v n z ∈ K := by
    rw [hveq n z (by simpa only [mem_closedBall, dist_zero_right] using hz)]
    apply hfK
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (ha n).1.le]
    exact (mul_le_mul_of_nonneg_left hz (ha n).1.le).trans (by simpa using (ha n).2.le)
  have hfixu (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : T (u n z) = u n z := hTK _ (huK n hz)
  have hfixv (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : T (v n z) = v n z := hTK _ (hvK n hz.le)
  have hWLip (n : ℕ) : ∃ L : ℝ≥0, LipschitzWith L (W n) := by
    obtain ⟨L, hL⟩ := huLip n
    exact attachThinAnnulus_lipschitz (hau n) (hal n) hL (hv n) hTLip (hfixu n) (hfixv n)
  have hinner (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ a n) : W n z = f z := by
    have hin : ‖z‖ ≤ 1 - (1 - a n) := by linarith
    rw [show W n = attachThinAnnulus (u n) (v n) T 1 (1 - a n) from rfl,
      attachThinAnnulus_inner _ _ _ _ _ hin]
    have hcoef : 1 / (1 - (1 - a n)) = (a n)⁻¹ := by simp only [sub_sub_cancel, one_div]
    rw [hcoef, hveq]
    · congr 1
      rw [smul_smul, mul_inv_cancel₀ (ha n).1.ne', one_smul]
    · rw [mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (ha n).1.le)]
      exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr (ha n).1.le)).trans_eq
        (inv_mul_cancel₀ (ha n).1.ne')
  have houter (n : ℕ) (t : ℝ) :
      W n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) = b n t := by
    rw [show W n = attachThinAnnulus (u n) (v n) T 1 (1 - a n) from rfl,
      attachThinAnnulus_outer _ _ _ (hau n)
        (by simp only [norm_circleMap_zero, abs_one, le_refl])]
    exact periodicLoopCone_boundary p (hb n) t
  have husphere (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ = 1 → dist (u n z) (f z) < ε := by
    filter_upwards [(Metric.tendstoUniformly_iff.mp hblim) ε hε] with n hn z hz
    obtain ⟨t, rfl⟩ := exists_circle_phase hz
    rw [show u n = periodicLoopCone p (hb n) from rfl, periodicLoopCone_boundary, dist_comm]
    exact hn t
  have hfuc : UniformContinuousOn f (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hf
  have hwidth : Tendsto (fun n => 1 - a n) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub halim
  have hnear (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z : ℂ,
      a n ≤ ‖z‖ → ‖z‖ ≤ 1 →
      dist (thinAnnulusInterpolation (u n) (v n) 1 (1 - a n) z) (f z) < ε := by
    obtain ⟨δ, hδ, hfδ⟩ := (Metric.uniformContinuousOn_iff.mp hfuc) (ε / 2) (half_pos hε)
    filter_upwards [husphere (ε / 2) (half_pos hε), hwidth.eventually (gt_mem_nhds hδ)]
      with n hn hnδ z haz hz
    let y := thinAnnulusProjection 1 z
    have hy : ‖y‖ = 1 := thinAnnulusProjection_norm (by norm_num) z
    have hyD : y ∈ closedBall (0 : ℂ) 1 := by
      simpa only [mem_closedBall, dist_zero_right] using hy.le
    have hzD : z ∈ closedBall (0 : ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    have hayD : a n • y ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (ha n).1.le, hy, mul_one]
      exact (ha n).2.le
    have hd := shell_projection_distances haz hz
    have hfyz : dist (f y) (f z) < ε / 2 := hfδ y hyD z hzD (hd.1.trans_lt hnδ)
    have hfayz : dist (f (a n • y)) (f z) < ε / 2 :=
      hfδ (a n • y) hayD z hzD (hd.2.trans_lt hnδ)
    have hvnear : v n y ∈ ball (f z) ε := by
      rw [mem_ball, hveq n y hyD]
      exact hfayz.trans (half_lt_self hε)
    have hunear : u n y ∈ ball (f z) ε :=
      (dist_triangle (u n y) (f y) (f z)).trans_lt
        ((add_lt_add (hn y hy) hfyz).trans_eq (add_halves ε))
    have ht : thinAnnulusParameter 1 (1 - a n) z ∈ Icc (0 : ℝ) 1 :=
      thinAnnulusParameter_mem_Icc (hau n) ⟨by linarith, hz⟩
    have hc := (convex_ball (f z) ε) hvnear hunear (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 (thinAnnulusParameter 1 (1 - a n) z))
    exact hc
  have htarget : ∀ᶠ n in atTop, MapsTo (W n) (closedBall (0 : ℂ) 1) K := by
    obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open hU hKU
    filter_upwards [hnear ε hε] with n hn z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    by_cases hzi : ‖z‖ ≤ a n
    · rw [hinner n z hzi]
      exact hfK hz
    · rw [show W n = attachThinAnnulus (u n) (v n) T 1 (1 - a n) from rfl,
        attachThinAnnulus_shell _ _ _ (hau n) (hal n) (hfixu n) (hfixv n)
          ⟨by linarith [lt_of_not_ge hzi], hz1⟩]
      apply hTU
      apply hεU
      exact Metric.mem_thickening_iff.mpr ⟨f z, hfK hz, hn z (lt_of_not_ge hzi).le hz1⟩
  have hlim : TendstoUniformlyOn W f atTop (closedBall (0 : ℂ) 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let δ := ε / ((LT : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hnear δ hδ] with n hn z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    by_cases hzi : ‖z‖ ≤ a n
    · rw [hinner n z hzi, dist_self]
      exact hε
    · rw [show W n = attachThinAnnulus (u n) (v n) T 1 (1 - a n) from rfl,
        attachThinAnnulus_shell _ _ _ (hau n) (hal n) (hfixu n) (hfixv n)
          ⟨by linarith [lt_of_not_ge hzi], hz1⟩]
      have h := hTLip.dist_le_mul (f z)
        (thinAnnulusInterpolation (u n) (v n) 1 (1 - a n) z)
      rw [hTK _ (hfK hz)] at h
      have he := hn z (lt_of_not_ge hzi).le hz1
      rw [dist_comm] at he
      have hprod := mul_le_mul_of_nonneg_left he.le LT.coe_nonneg
      have hδeq : ((LT : ℝ) + 1) * δ = ε := by dsimp [δ]; field_simp
      exact h.trans_lt (by nlinarith)
  exact ⟨v, Lv, hv, hveq, hWLip, hinner, houter, htarget, hlim⟩

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis.Sobolev
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis

private theorem lipschitzWith_unit_circle_parameter :
    LipschitzWith ⟨2 * Real.pi, by positivity⟩
      (fun t : ℝ => circleMap 0 1 (2 * Real.pi * t - Real.pi)) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => circleMap 0 1 (2 * Real.pi * t - Real.pi))
      ((2 * Real.pi) • (circleMap 0 1 (2 * Real.pi * t - Real.pi) * Complex.I)) t := by
    have hθ : HasDerivAt (fun t : ℝ => 2 * Real.pi * t - Real.pi) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sub_const Real.pi
    exact (hasDerivAt_circleMap 0 1 (2 * Real.pi * t - Real.pi)).scomp (h := fun t : ℝ => 2 * Real.pi * t - Real.pi) t hθ
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hd t).differentiableAt)
  intro t
  change ‖deriv (fun t : ℝ => circleMap 0 1 (2 * Real.pi * t - Real.pi)) t‖ ≤ _
  rw [(hd t).deriv]
  simp [abs_of_pos Real.pi_pos]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem tendsto_annulus_energy_attachThinAnnulus_of_scaled_boundary_rates
    (u v : ℕ → ℂ → F) (Ku Kv : ℕ → ℝ≥0)
    (hu : ∀ n, LipschitzWith (Ku n) (u n)) (hv : ∀ n, LipschitzWith (Kv n) (v n))
    (h : ℕ → ℝ) (hh : ∀ᶠ n in atTop, 0 < h n ∧ h n ≤ 1 / 2)
    (hgap : Tendsto (fun n => (h n)⁻¹ * ∫ t in Icc (0 : ℝ) 1,
      ‖v n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) -
        u n (circleMap 0 1 (2 * Real.pi * t - Real.pi))‖ ^ 2) atTop (𝓝 0))
    (hder : Tendsto (fun n => h n * ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => v n (circleMap 0 1 (2 * Real.pi * t - Real.pi))) t‖ ^ 2 +
        ‖deriv (fun t => u n (circleMap 0 1 (2 * Real.pi * t - Real.pi))) t‖ ^ 2)
      atTop (𝓝 0))
    (T : F → F) (hT : Differentiable ℝ T) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ T x‖ ≤ L)
    (hTu : ∀ n z, ‖z‖ = 1 → T (u n z) = u n z)
    (hTv : ∀ n z, ‖z‖ = 1 → T (v n z) = v n z) :
    Tendsto (fun n => ∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h n) 1},
      (‖fderiv ℝ (attachThinAnnulus (u n) (v n) T 1 (h n)) z 1‖ ^ 2 +
        ‖fderiv ℝ (attachThinAnnulus (u n) (v n) T 1 (h n)) z Complex.I‖ ^ 2) / 2)
      atTop (𝓝 0) := by
  let a (n : ℕ) (t : ℝ) := v n (circleMap 0 1 (2 * Real.pi * t - Real.pi))
  let b (n : ℕ) (t : ℝ) := u n (circleMap 0 1 (2 * Real.pi * t - Real.pi))
  have ha (n : ℕ) : LipschitzWith (Kv n * ⟨2 * Real.pi, by positivity⟩) (a n) :=
    (hv n).comp lipschitzWith_unit_circle_parameter
  have hb (n : ℕ) : LipschitzWith (Ku n * ⟨2 * Real.pi, by positivity⟩) (b n) :=
    (hu n).comp lipschitzWith_unit_circle_parameter
  let D (n : ℕ) := ∫ t in Icc (0 : ℝ) 1, ‖a n t - b n t‖ ^ 2
  let J (n : ℕ) := ∫ t in Icc (0 : ℝ) 1, ‖deriv (a n) t‖ ^ 2 + ‖deriv (b n) t‖ ^ 2
  let E (n : ℕ) := ∫ p in Icc (0 : ℝ) (h n) ×ˢ Icc (0 : ℝ) 1,
    (‖fderiv ℝ (affineCylinderInterpolation (h n) (a n) (b n)) p (1, 0)‖ ^ 2 +
      ‖fderiv ℝ (affineCylinderInterpolation (h n) (a n) (b n)) p (0, 1)‖ ^ 2) / 2
  have hboundlim : Tendsto (fun n => ((h n)⁻¹ * D n + h n * J n) / 2) atTop (𝓝 0) := by
    simpa only [add_zero, zero_div] using (hgap.add hder).div_const 2
  have hE0 : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun p => by positivity)
      ?_ hboundlim
    filter_upwards [hh] with n hn
    have hbase := integral_energy_affineCylinderInterpolation_le hn.1 (ha n) (hb n)
    apply hbase.trans_eq
    change 1 / (2 * h n) * D n + h n / 2 * J n = _
    ring
  have hTl : LipschitzWith (Real.toNNReal L) T := by
    apply lipschitzWith_of_nnnorm_fderiv_le hT
    intro x
    change ‖fderiv ℝ T x‖ ≤ _
    exact (hL x).trans (Real.le_coe_toNNReal L)
  let Er (n : ℕ) := ∫ p in Icc (0 : ℝ) (h n) ×ˢ Icc (0 : ℝ) 1,
    (‖fderiv ℝ (T ∘ affineCylinderInterpolation (h n) (a n) (b n)) p (1, 0)‖ ^ 2 +
      ‖fderiv ℝ (T ∘ affineCylinderInterpolation (h n) (a n) (b n)) p (0, 1)‖ ^ 2) / 2
  let C : ℝ := (2 * Real.pi) * max 1 (((2 * Real.pi) ^ 2 * (1 / 2))⁻¹)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlim : Tendsto (fun n => C * (L ^ 2 * E n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hE0.const_mul (L ^ 2)).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun z => by positivity)
    ?_ hlim
  filter_upwards [hh] with n hn
  have hn1 : h n < 1 := by linarith [hn.2]
  have hAnn := integral_annulus_energy_attachThinAnnulus_le_of_lipschitz
    hn.1 hn1 (hu n) (hv n) hTl (hTu n) (hTv n)
  have hEr : Er n ≤ L ^ 2 * E n :=
    integral_energy_comp_affineCylinderInterpolation_le (h n) (ha n) (hb n) T hT hL
  have hcoef : (2 * Real.pi) * max 1 (((2 * Real.pi) ^ 2 * (1 - h n))⁻¹) ≤ C := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply max_le_max le_rfl
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith [hn.2] : (1 / 2 : ℝ) ≤ 1 - h n) (sq_nonneg _))
  exact hAnn.trans ((mul_le_mul_of_nonneg_right hcoef
    (integral_nonneg fun p => by positivity)).trans (mul_le_mul_of_nonneg_left hEr hC))

theorem tendsto_annulus_energy_attachThinAnnulus_of_tendsto_width_and_scaled_boundary_rates
    (u v : ℕ → ℂ → F) (Ku Kv : ℕ → ℝ≥0)
    (hu : ∀ n, LipschitzWith (Ku n) (u n)) (hv : ∀ n, LipschitzWith (Kv n) (v n))
    (h : ℕ → ℝ) (hh : ∀ᶠ n in atTop, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hgap : Tendsto (fun n => (h n)⁻¹ * ∫ t in Icc (0 : ℝ) 1,
      ‖v n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) -
        u n (circleMap 0 1 (2 * Real.pi * t - Real.pi))‖ ^ 2) atTop (𝓝 0))
    (hder : Tendsto (fun n => h n * ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => v n (circleMap 0 1 (2 * Real.pi * t - Real.pi))) t‖ ^ 2 +
        ‖deriv (fun t => u n (circleMap 0 1 (2 * Real.pi * t - Real.pi))) t‖ ^ 2)
      atTop (𝓝 0))
    (T : F → F) (hT : Differentiable ℝ T) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ T x‖ ≤ L)
    (hTu : ∀ n z, ‖z‖ = 1 → T (u n z) = u n z)
    (hTv : ∀ n z, ‖z‖ = 1 → T (v n z) = v n z) :
    Tendsto (fun n => ∫ z in {z : ℂ | ‖z‖ ∈ Icc (1 - h n) 1},
      (‖fderiv ℝ (attachThinAnnulus (u n) (v n) T 1 (h n)) z 1‖ ^ 2 +
        ‖fderiv ℝ (attachThinAnnulus (u n) (v n) T 1 (h n)) z Complex.I‖ ^ 2) / 2)
      atTop (𝓝 0) := by
  apply tendsto_annulus_energy_attachThinAnnulus_of_scaled_boundary_rates u v Ku Kv hu hv h
    (hh.and (hh0.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)))
    hgap hder T hT hL hTu hTv

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Topology NNReal ENNReal ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private theorem integrable_quadratic_of_compact_image_energy
    {f : ℂ → F} (hf : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hfs : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    (hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (ball (0 : ℂ) 1))
    {K : Set F} (hK : IsCompact K) (hfK : MapsTo f (closedBall (0 : ℂ) 1) K)
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (hA : ContinuousOn A K) :
    IntegrableOn (fun z =>
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2)
      (closedBall (0 : ℂ) 1) := by
  have hAfc : ContinuousOn (fun z => A (f z)) (ball (0 : ℂ) 1) :=
    hA.comp (hf.mono ball_subset_closedBall) (hfK.mono_left ball_subset_closedBall)
  have hdfc : ContinuousOn (fderiv ℝ f) (ball (0 : ℂ) 1) :=
    hfs.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hc : ContinuousOn (fun z =>
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2)
      (ball (0 : ℂ) 1) :=
    (((hAfc.clm_apply (hdfc.clm_apply continuousOn_const)).clm_apply
        (hdfc.clm_apply continuousOn_const)).add
      ((hAfc.clm_apply (hdfc.clm_apply continuousOn_const)).clm_apply
        (hdfc.clm_apply continuousOn_const))).div_const 2
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    ((@continuous_norm (F →L[ℝ] F →L[ℝ] ℝ) inferInstance).comp_continuousOn hA)
  have hi : IntegrableOn (fun z =>
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2)
      (ball (0 : ℂ) 1) := by
    apply Integrable.mono' (hE.const_mul (max C 0))
      (hc.aestronglyMeasurable isOpen_ball.measurableSet)
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have hAz : ‖A (f z)‖ ≤ max C 0 :=
      (hC (mem_image_of_mem _ (hfK (ball_subset_closedBall hz)))).trans (le_max_left _ _)
    have h1 : ‖fderiv ℝ f z 1‖ ≤ ‖fderiv ℝ f z‖ := by
      simpa using (fderiv ℝ f z).le_opNorm (1 : ℂ)
    have hI : ‖fderiv ℝ f z Complex.I‖ ≤ ‖fderiv ℝ f z‖ := by
      simpa using (fderiv ℝ f z).le_opNorm Complex.I
    have hbil (v : F) : ‖A (f z) v v‖ ≤ max C 0 * ‖v‖ ^ 2 := by
      have hb := (A (f z)).le_opNorm₂ v v
      have hm := mul_le_mul_of_nonneg_right hAz (sq_nonneg ‖v‖)
      nlinarith
    rw [norm_div, Real.norm_ofNat]
    apply (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    have hb1 := hbil (fderiv ℝ f z 1)
    have hbI := hbil (fderiv ℝ f z Complex.I)
    have hs1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (le_max_right C 0)
    have hsI := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hI 2) (le_max_right C 0)
    nlinarith
  apply hi.mono_set_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : ℂ) 1)]
    with z hz hzc
  exact lt_of_le_of_ne hzc hz

theorem exists_periodic_boundary_energy_recovery
    {K U : Set F} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : ℂ → F) (hf : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hfs : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    (hfK : MapsTo f (closedBall (0 : ℂ) 1) K)
    (hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (ball (0 : ℂ) 1))
    (Γ : ℝ → F) {KΓ : ℝ≥0} (hΓ : LipschitzWith KΓ Γ)
    (hΓper : Function.Periodic Γ 1)
    (ψ : CircleDeg1Lift) (hψ : Continuous ψ)
    (htrace : ∀ s : ℝ, f (circleMap 0 1 (2 * Real.pi * s)) = Γ (ψ s))
    (T : F → F) (hT : Differentiable ℝ T) {LT : ℝ≥0}
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hfix : ∀ y ∈ K, T y = y)
    (hmap : MapsTo T U K) :
    ∃ (fn : ℕ → ℂ → F) (ψn : ℕ → CircleDeg1Lift) (a : ℕ → ℝ),
      (∀ n, ∃ L : ℝ≥0, LipschitzWith L (fn n)) ∧
      (∀ n, LipschitzWith ((3 * (n + 1) : ℕ) : ℝ≥0) (ψn n)) ∧
      (∀ (n i : ℕ), i < 3 * (n + 1) → ∀ t ∈ Icc (i / ((3 * (n + 1) : ℕ) : ℝ))
        ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)),
        ψn n t = ψ (i / ((3 * (n + 1) : ℕ) : ℝ)) +
          (ψ ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)) -
            ψ (i / ((3 * (n + 1) : ℕ) : ℝ))) * (((3 * (n + 1) : ℕ) : ℝ) * t - i)) ∧
      (∀ n, ψn n 0 = ψ 0 ∧ ψn n (1 / 3) = ψ (1 / 3) ∧ ψn n (2 / 3) = ψ (2 / 3)) ∧
      TendstoUniformly (fun n t => ψn n t) ψ atTop ∧
      (∀ n s, fn n (circleMap 0 1 (2 * Real.pi * s)) = Γ (ψn n s)) ∧
      (∀ n, a n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto a atTop (𝓝 1) ∧
      (∀ n, EqOn (fn n) f (closedBall (0 : ℂ) (a n))) ∧
      (∀ᶠ n in atTop, MapsTo (fn n) (closedBall (0 : ℂ) 1) K) ∧
      TendstoUniformlyOn fn f atTop (closedBall (0 : ℂ) 1) ∧
      ∀ (A : F → F →L[ℝ] F →L[ℝ] ℝ), ContinuousOn A K →
        Tendsto (fun n => ∫ z in closedBall (0 : ℂ) 1,
          (A (fn n z) (fderiv ℝ (fn n) z 1) (fderiv ℝ (fn n) z 1) +
            A (fn n z) (fderiv ℝ (fn n) z Complex.I) (fderiv ℝ (fn n) z Complex.I)) / 2)
          atTop (𝓝 (∫ z in closedBall (0 : ℂ) 1,
            (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
              A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2)) := by
  classical
  have hΓK (t : ℝ) : Γ t ∈ K := by
    obtain ⟨s, rfl⟩ := (ψ.continuous_iff_surjective.mp hψ) t
    rw [← htrace s]
    apply hfK
    simp only [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_one, le_refl]
  obtain ⟨ψn, hψLip, hcell, hknots, hmarks, hψconv, hsum⟩ :=
    ψ.exists_uniform_piecewise_affine_sequence hψ
  let N : ℕ → ℕ := fun n => 3 * (n + 1)
  let h : ℕ → ℝ := fun n => (N n : ℝ)⁻¹
  have hNp (n : ℕ) : 0 < (N n : ℝ) := by dsimp only [N]; positivity
  have hh (n : ℕ) : 0 < h n ∧ h n < 1 / 2 := by
    refine ⟨inv_pos.mpr (hNp n), ?_⟩
    dsimp only [h, N]
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < ↑(3 * (n + 1)))]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hNlim : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ N n by dsimp only [N]; omega) tendsto_id
  have hh0 : Tendsto h atTop (𝓝 0) := by
    simpa only [h, one_div, Function.comp_def] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hNlim
  let b := fun n t => Γ (ψn n (t - 1 / 2))
  let Kb := fun n => KΓ * (N n : ℝ≥0)
  have hbper (n : ℕ) : Function.Periodic (b n) 1 := by
    intro t
    change Γ (ψn n (t + 1 - 1 / 2)) = Γ (ψn n (t - 1 / 2))
    rw [show t + 1 - 1 / 2 = (t - 1 / 2) + 1 by ring, (ψn n).map_add_one, hΓper]
  have hb (n : ℕ) : LipschitzWith (Kb n) (b n) := by
    have hx := (hΓ.comp (hψLip n)).comp (isometry_add_right (-(1 / 2 : ℝ))).lipschitzWith
    simpa only [b, Kb, N, mul_one, Function.comp_def, sub_eq_add_neg] using hx
  have hbK (n : ℕ) (t : ℝ) : b n t ∈ K := hΓK _
  have hphase (t : ℝ) : f (circleMap 0 1 (2 * Real.pi * t - Real.pi)) =
      Γ (ψ (t - 1 / 2)) := by
    rw [show 2 * Real.pi * t - Real.pi = 2 * Real.pi * (t - 1 / 2) by ring, htrace]
  have hbconv : TendstoUniformly b
      (fun t => f (circleMap 0 1 (2 * Real.pi * t - Real.pi))) atTop := by
    have hc := (hΓ.uniformContinuous.comp_tendstoUniformly hψconv).comp (fun t : ℝ => t - 1 / 2)
    simpa only [Function.comp_def, b, hphase] using hc
  have hb0per (n : ℕ) : Function.Periodic (Γ ∘ ψn n) 1 := by
    intro t
    change Γ (ψn n (t + 1)) = Γ (ψn n t)
    rw [(ψn n).map_add_one, hΓper]
  have hsum0 := hsum.const_mul ((KΓ : ℝ) ^ 2)
  simp only [mul_zero] at hsum0
  have hder0 : Tendsto (fun n => h n * ∫ t in Icc (0 : ℝ) 1, ‖deriv (b n) t‖ ^ 2)
      atTop (𝓝 0) := by
    have he (n : ℕ) := integral_deriv_comp_sub_sq_eq_of_periodic (hb0per n) (1 / 2)
    have hbnd (n : ℕ) := integral_deriv_comp_piecewise_affine_lift_sq_le ψ (ψn n)
      (show 0 < N n by dsimp only [N]; omega) (hcell n) (hψLip n) hΓ
    apply squeeze_zero (fun n => mul_nonneg (hh n).1.le (integral_nonneg fun t => sq_nonneg _))
      (fun n => ?_) hsum0
    change h n * _ ≤ _
    rw [show (∫ t in Icc (0 : ℝ) 1, ‖deriv (b n) t‖ ^ 2) =
        ∫ t in Icc (0 : ℝ) 1, ‖deriv (Γ ∘ ψn n) t‖ ^ 2 from he n]
    exact hbnd n
  have hgap0 : Tendsto (fun n => (h n)⁻¹ * ∫ t in Icc (0 : ℝ) 1,
      ‖f (circleMap 0 1 (2 * Real.pi * t - Real.pi)) - b n t‖ ^ 2) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫ t in Icc (0 : ℝ) 1,
        ‖f (circleMap 0 1 (2 * Real.pi * t - Real.pi)) - b n t‖ ^ 2) =
        ∫ t in Icc (0 : ℝ) 1, ‖Γ (ψn n t) - Γ (ψ t)‖ ^ 2 := by
      simp only [hphase, b, norm_sub_rev (Γ (ψ _))]
      apply integral_Icc_comp_sub_eq_of_periodic
        (f := fun t => ‖Γ (ψn n t) - Γ (ψ t)‖ ^ 2) (d := 1 / 2)
      intro t
      change ‖Γ (ψn n (t + 1)) - Γ (ψ (t + 1))‖ ^ 2 = _
      rw [(ψn n).map_add_one, ψ.map_add_one, hΓper, hΓper]
    have hbnd (n : ℕ) := integral_comp_monotone_lift_sub_sq_le_of_grid_knots ψ (ψn n) hψ
      (show 0 < N n by dsimp only [N]; omega) (hknots n) (hψLip n) hΓ
    apply squeeze_zero (fun n => mul_nonneg (inv_nonneg.mpr (hh n).1.le)
      (integral_nonneg fun t => sq_nonneg _)) (fun n => ?_) hsum0
    rw [he n]
    simpa only [h, inv_inv] using hbnd n
  obtain ⟨a, ha, halim, hgap, hder⟩ := exists_inner_radii_tendsto_scaled_boundary_rates
    hf hfs hE h hh hh0 b Kb hb hgap0 hder0
  have ha01 (n : ℕ) : a n ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [(ha n).1, (ha n).2, (hh n).1, (hh n).2]
  obtain ⟨v, Lv, hv, hveq, hWLip, hcore, hWtrace, hWK, hWlim⟩ :=
    exists_thin_annulus_recovery_maps hK hU hKU f hf hfs hfK T hT hLT hfix hmap
      a ha01 halim b hbper Kb hb hbK hbconv (f 0)
  let u := fun n => periodicLoopCone (f 0) (hbper n)
  let W := fun n => attachThinAnnulus (u n) (v n) T 1 (1 - a n)
  have huLip (n : ℕ) : ∃ L : ℝ≥0, LipschitzWith L (u n) :=
    exists_lipschitzWith_periodicLoopCone (f 0) (hbper n) (hb n)
  choose Ku hKu using huLip
  have huBoundary (n : ℕ) (t : ℝ) : u n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) = b n t :=
    periodicLoopCone_boundary _ _ _
  have hvBoundary (n : ℕ) (t : ℝ) : v n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) =
      f (circleMap 0 (a n) (2 * Real.pi * t - Real.pi)) := by
    rw [hveq n _ (by
      simp only [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_one, le_refl])]
    congr 1
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.real_smul]
  have hfixu (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : T (u n z) = u n z := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, circleMap 0 1 (2 * Real.pi * t - Real.pi) = z := by
      refine ⟨(Complex.arg z + Real.pi) / (2 * Real.pi), ?_⟩
      have he := Complex.norm_mul_exp_arg_mul_I z
      have heq : 2 * Real.pi * ((Complex.arg z + Real.pi) / (2 * Real.pi)) - Real.pi =
          Complex.arg z := by field_simp; ring
      rw [heq]
      simpa only [circleMap, zero_add, Complex.ofReal_one, one_mul, hz] using he
    rw [← ht, huBoundary]
    exact hfix _ (hbK n t)
  have hfixv (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : T (v n z) = v n z := by
    apply hfix
    rw [hveq n z (by simpa only [mem_closedBall, dist_zero_right, hz] using (le_refl (1 : ℝ)))]
    apply hfK
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (ha01 n).1.le, hz, mul_one]
    exact (ha01 n).2.le
  have hwidth (n : ℕ) : 0 < 1 - a n ∧ 1 - a n ≤ 1 / 2 := by
    constructor <;> linarith [(ha n).1, (ha n).2, (hh n).1, (hh n).2]
  have hgap' : Tendsto (fun n => (1 - a n)⁻¹ * ∫ t in Icc (0 : ℝ) 1,
      ‖v n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) -
        u n (circleMap 0 1 (2 * Real.pi * t - Real.pi))‖ ^ 2) atTop (𝓝 0) := by
    simpa only [huBoundary, hvBoundary] using hgap
  have hder' : Tendsto (fun n => (1 - a n) * ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => v n (circleMap 0 1 (2 * Real.pi * t - Real.pi))) t‖ ^ 2 +
        ‖deriv (fun t => u n (circleMap 0 1 (2 * Real.pi * t - Real.pi))) t‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [huBoundary, hvBoundary] using hder
  have hshell := tendsto_annulus_energy_attachThinAnnulus_of_scaled_boundary_rates
    u v Ku Lv hKu hv (fun n => 1 - a n) (Eventually.of_forall hwidth) hgap' hder'
    T hT hLT hfixu hfixv
  refine ⟨W, ψn, a, hWLip, hψLip, hcell, hmarks, hψconv, ?_, ha01, halim, ?_, hWK, hWlim, ?_⟩
  · intro n s
    have hh := hWtrace n (s + 1 / 2)
    have heq : 2 * Real.pi * (s + 1 / 2) - Real.pi = 2 * Real.pi * s := by ring
    simpa only [heq, b, add_sub_cancel_right] using hh
  · intro n z hz
    exact hcore n z (by simpa only [mem_closedBall, dist_zero_right] using hz)
  · intro A hA
    apply tendsto_integral_quadratic_fderiv_of_eqOn_exhausting_closedBall halim
      (Eventually.of_forall fun n => (ha01 n).2.le) f W hK A hA
      (hWK.mono fun n hn => ⟨hWLip n, hn⟩)
      (Eventually.of_forall fun n z hz => hcore n z (by
        simpa only [mem_closedBall, dist_zero_right] using hz))
      (integrable_quadratic_of_compact_image_energy hf hfs hE hK hfK A hA)
    simpa only [sub_sub_cancel, dist_zero_right, W] using hshell

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

open Set Filter Metric
open DifferentialGeometry.Topology
open scoped NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_thin_annulus_recovery_maps_in_compact_neighborhood
    {K K' U : Set F} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : ℂ → F) (hf : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hfD : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    (hfK : MapsTo f (closedBall (0 : ℂ) 1) K)
    (T : F → F) (hT : Differentiable ℝ T) {LT : ℝ≥0}
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hTK : ∀ y ∈ K, T y = y)
    (hTU : MapsTo T U K')
    (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 1) (halim : Tendsto a atTop (𝓝 1))
    (b : ℕ → ℝ → F) (hb : ∀ n, Function.Periodic (b n) 1)
    (Lb : ℕ → ℝ≥0) (hbLip : ∀ n, LipschitzWith (Lb n) (b n))
    (hbK : ∀ n t, b n t ∈ K)
    (hblim : TendstoUniformly b (fun t => f (circleMap 0 1 (2 * Real.pi * t - Real.pi))) atTop)
    (p : F) :
    ∃ (v : ℕ → ℂ → F) (Lv : ℕ → ℝ≥0),
      (∀ n, LipschitzWith (Lv n) (v n)) ∧
      (∀ n z, z ∈ closedBall (0 : ℂ) 1 → v n z = f (a n • z)) ∧
      let u : ℕ → ℂ → F := fun n => periodicLoopCone p (hb n)
      let W : ℕ → ℂ → F := fun n => attachThinAnnulus (u n) (v n) T 1 (1 - a n)
      (∀ n, ∃ L : ℝ≥0, LipschitzWith L (W n)) ∧
      (∀ n z, ‖z‖ ≤ a n → W n z = f z) ∧
      (∀ n t, W n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) = b n t) ∧
      (∀ᶠ n in atTop, MapsTo (W n) (closedBall (0 : ℂ) 1) K') ∧
      TendstoUniformlyOn W f atTop (closedBall (0 : ℂ) 1) := by
  have hKK' : K ⊆ K' := fun y hy => by
    have hh := hTU (hKU hy)
    rwa [hTK y hy] at hh
  choose v Lv hv hveq using fun n => exists_lipschitz_inner_disk_rescaling hfD (ha n).1 (ha n).2
  let u : ℕ → ℂ → F := fun n => periodicLoopCone p (hb n)
  let W : ℕ → ℂ → F := fun n => attachThinAnnulus (u n) (v n) T 1 (1 - a n)
  have hTLip : LipschitzWith LT T := lipschitzWith_of_nnnorm_fderiv_le hT hLT
  have hau (n : ℕ) : 0 < 1 - a n := sub_pos.mpr (ha n).2
  have hal (n : ℕ) : 1 - a n < 1 := by linarith [(ha n).1]
  have huLip (n : ℕ) : ∃ L : ℝ≥0, LipschitzWith L (u n) :=
    exists_lipschitzWith_periodicLoopCone p (hb n) (hbLip n)
  have huK (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : u n z ∈ K := by
    obtain ⟨t, rfl⟩ := exists_circle_phase hz
    rw [show u n = periodicLoopCone p (hb n) from rfl, periodicLoopCone_boundary]
    exact hbK n t
  have hvK (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : v n z ∈ K := by
    rw [hveq n z (by simpa only [mem_closedBall, dist_zero_right] using hz)]
    apply hfK
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (ha n).1.le]
    exact (mul_le_mul_of_nonneg_left hz (ha n).1.le).trans (by simpa using (ha n).2.le)
  have hfixu (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : T (u n z) = u n z := hTK _ (huK n hz)
  have hfixv (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : T (v n z) = v n z := hTK _ (hvK n hz.le)
  have hWLip (n : ℕ) : ∃ L : ℝ≥0, LipschitzWith L (W n) := by
    obtain ⟨L, hL⟩ := huLip n
    exact attachThinAnnulus_lipschitz (hau n) (hal n) hL (hv n) hTLip (hfixu n) (hfixv n)
  have hinner (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ a n) : W n z = f z := by
    have hin : ‖z‖ ≤ 1 - (1 - a n) := by linarith
    rw [show W n = attachThinAnnulus (u n) (v n) T 1 (1 - a n) from rfl,
      attachThinAnnulus_inner _ _ _ _ _ hin]
    have hcoef : 1 / (1 - (1 - a n)) = (a n)⁻¹ := by simp only [sub_sub_cancel, one_div]
    rw [hcoef, hveq]
    · congr 1
      rw [smul_smul, mul_inv_cancel₀ (ha n).1.ne', one_smul]
    · rw [mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (ha n).1.le)]
      exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr (ha n).1.le)).trans_eq
        (inv_mul_cancel₀ (ha n).1.ne')
  have houter (n : ℕ) (t : ℝ) :
      W n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) = b n t := by
    rw [show W n = attachThinAnnulus (u n) (v n) T 1 (1 - a n) from rfl,
      attachThinAnnulus_outer _ _ _ (hau n)
        (by simp only [norm_circleMap_zero, abs_one, le_refl])]
    exact periodicLoopCone_boundary p (hb n) t
  have husphere (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ = 1 → dist (u n z) (f z) < ε := by
    filter_upwards [(Metric.tendstoUniformly_iff.mp hblim) ε hε] with n hn z hz
    obtain ⟨t, rfl⟩ := exists_circle_phase hz
    rw [show u n = periodicLoopCone p (hb n) from rfl, periodicLoopCone_boundary, dist_comm]
    exact hn t
  have hfuc : UniformContinuousOn f (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hf
  have hwidth : Tendsto (fun n => 1 - a n) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub halim
  have hnear (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z : ℂ,
      a n ≤ ‖z‖ → ‖z‖ ≤ 1 →
      dist (thinAnnulusInterpolation (u n) (v n) 1 (1 - a n) z) (f z) < ε := by
    obtain ⟨δ, hδ, hfδ⟩ := (Metric.uniformContinuousOn_iff.mp hfuc) (ε / 2) (half_pos hε)
    filter_upwards [husphere (ε / 2) (half_pos hε), hwidth.eventually (gt_mem_nhds hδ)]
      with n hn hnδ z haz hz
    let y := thinAnnulusProjection 1 z
    have hy : ‖y‖ = 1 := thinAnnulusProjection_norm (by norm_num) z
    have hyD : y ∈ closedBall (0 : ℂ) 1 := by
      simpa only [mem_closedBall, dist_zero_right] using hy.le
    have hzD : z ∈ closedBall (0 : ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    have hayD : a n • y ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (ha n).1.le, hy, mul_one]
      exact (ha n).2.le
    have hd := shell_projection_distances haz hz
    have hfyz : dist (f y) (f z) < ε / 2 := hfδ y hyD z hzD (hd.1.trans_lt hnδ)
    have hfayz : dist (f (a n • y)) (f z) < ε / 2 :=
      hfδ (a n • y) hayD z hzD (hd.2.trans_lt hnδ)
    have hvnear : v n y ∈ ball (f z) ε := by
      rw [mem_ball, hveq n y hyD]
      exact hfayz.trans (half_lt_self hε)
    have hunear : u n y ∈ ball (f z) ε :=
      (dist_triangle (u n y) (f y) (f z)).trans_lt
        ((add_lt_add (hn y hy) hfyz).trans_eq (add_halves ε))
    have ht : thinAnnulusParameter 1 (1 - a n) z ∈ Icc (0 : ℝ) 1 :=
      thinAnnulusParameter_mem_Icc (hau n) ⟨by linarith, hz⟩
    have hc := (convex_ball (f z) ε) hvnear hunear (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 (thinAnnulusParameter 1 (1 - a n) z))
    exact hc
  have htarget : ∀ᶠ n in atTop, MapsTo (W n) (closedBall (0 : ℂ) 1) K' := by
    obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open hU hKU
    filter_upwards [hnear ε hε] with n hn z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    by_cases hzi : ‖z‖ ≤ a n
    · rw [hinner n z hzi]
      exact hKK' (hfK hz)
    · rw [show W n = attachThinAnnulus (u n) (v n) T 1 (1 - a n) from rfl,
        attachThinAnnulus_shell _ _ _ (hau n) (hal n) (hfixu n) (hfixv n)
          ⟨by linarith [lt_of_not_ge hzi], hz1⟩]
      apply hTU
      apply hεU
      exact Metric.mem_thickening_iff.mpr ⟨f z, hfK hz, hn z (lt_of_not_ge hzi).le hz1⟩
  have hlim : TendstoUniformlyOn W f atTop (closedBall (0 : ℂ) 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let δ := ε / ((LT : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hnear δ hδ] with n hn z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    by_cases hzi : ‖z‖ ≤ a n
    · rw [hinner n z hzi, dist_self]
      exact hε
    · rw [show W n = attachThinAnnulus (u n) (v n) T 1 (1 - a n) from rfl,
        attachThinAnnulus_shell _ _ _ (hau n) (hal n) (hfixu n) (hfixv n)
          ⟨by linarith [lt_of_not_ge hzi], hz1⟩]
      have h := hTLip.dist_le_mul (f z)
        (thinAnnulusInterpolation (u n) (v n) 1 (1 - a n) z)
      rw [hTK _ (hfK hz)] at h
      have he := hn z (lt_of_not_ge hzi).le hz1
      rw [dist_comm] at he
      have hprod := mul_le_mul_of_nonneg_left he.le LT.coe_nonneg
      have hδeq : ((LT : ℝ) + 1) * δ = ε := by dsimp [δ]; field_simp
      exact h.trans_lt (by nlinarith)
  exact ⟨v, Lv, hv, hveq, hWLip, hinner, houter, htarget, hlim⟩

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Topology NNReal ENNReal ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_periodic_boundary_energy_recovery_in_compact_neighborhood
    {K K' U : Set F} (hK : IsCompact K) (hK' : IsCompact K') (hU : IsOpen U) (hKU : K ⊆ U)
    (f : ℂ → F) (hf : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hfs : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    (hfK : MapsTo f (closedBall (0 : ℂ) 1) K)
    (hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (ball (0 : ℂ) 1))
    (Γ : ℝ → F) {KΓ : ℝ≥0} (hΓ : LipschitzWith KΓ Γ)
    (hΓper : Function.Periodic Γ 1)
    (ψ : CircleDeg1Lift) (hψ : Continuous ψ)
    (htrace : ∀ s : ℝ, f (circleMap 0 1 (2 * Real.pi * s)) = Γ (ψ s))
    (T : F → F) (hT : Differentiable ℝ T) {LT : ℝ≥0}
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hfix : ∀ y ∈ K, T y = y)
    (hmap : MapsTo T U K') :
    ∃ (fn : ℕ → ℂ → F) (ψn : ℕ → CircleDeg1Lift) (a : ℕ → ℝ),
      (∀ n, ∃ L : ℝ≥0, LipschitzWith L (fn n)) ∧
      (∀ n, LipschitzWith ((3 * (n + 1) : ℕ) : ℝ≥0) (ψn n)) ∧
      (∀ (n i : ℕ), i < 3 * (n + 1) → ∀ t ∈ Icc (i / ((3 * (n + 1) : ℕ) : ℝ))
        ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)),
        ψn n t = ψ (i / ((3 * (n + 1) : ℕ) : ℝ)) +
          (ψ ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)) -
            ψ (i / ((3 * (n + 1) : ℕ) : ℝ))) * (((3 * (n + 1) : ℕ) : ℝ) * t - i)) ∧
      (∀ n, ψn n 0 = ψ 0 ∧ ψn n (1 / 3) = ψ (1 / 3) ∧ ψn n (2 / 3) = ψ (2 / 3)) ∧
      TendstoUniformly (fun n t => ψn n t) ψ atTop ∧
      (∀ n s, fn n (circleMap 0 1 (2 * Real.pi * s)) = Γ (ψn n s)) ∧
      (∀ n, a n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto a atTop (𝓝 1) ∧
      (∀ n, EqOn (fn n) f (closedBall (0 : ℂ) (a n))) ∧
      (∀ᶠ n in atTop, MapsTo (fn n) (closedBall (0 : ℂ) 1) K') ∧
      TendstoUniformlyOn fn f atTop (closedBall (0 : ℂ) 1) ∧
      ∀ (A : F → F →L[ℝ] F →L[ℝ] ℝ), ContinuousOn A K' →
        Tendsto (fun n => ∫ z in closedBall (0 : ℂ) 1,
          (A (fn n z) (fderiv ℝ (fn n) z 1) (fderiv ℝ (fn n) z 1) +
            A (fn n z) (fderiv ℝ (fn n) z Complex.I) (fderiv ℝ (fn n) z Complex.I)) / 2)
          atTop (𝓝 (∫ z in closedBall (0 : ℂ) 1,
            (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
              A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2)) := by
  classical
  have hKK' : K ⊆ K' := fun y hy => by
    have hh := hmap (hKU hy)
    rwa [hfix y hy] at hh
  have hΓK (t : ℝ) : Γ t ∈ K := by
    obtain ⟨s, rfl⟩ := (ψ.continuous_iff_surjective.mp hψ) t
    rw [← htrace s]
    apply hfK
    simp only [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_one, le_refl]
  obtain ⟨ψn, hψLip, hcell, hknots, hmarks, hψconv, hsum⟩ :=
    ψ.exists_uniform_piecewise_affine_sequence hψ
  let N : ℕ → ℕ := fun n => 3 * (n + 1)
  let h : ℕ → ℝ := fun n => (N n : ℝ)⁻¹
  have hNp (n : ℕ) : 0 < (N n : ℝ) := by dsimp only [N]; positivity
  have hh (n : ℕ) : 0 < h n ∧ h n < 1 / 2 := by
    refine ⟨inv_pos.mpr (hNp n), ?_⟩
    dsimp only [h, N]
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < ↑(3 * (n + 1)))]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hNlim : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ N n by dsimp only [N]; omega) tendsto_id
  have hh0 : Tendsto h atTop (𝓝 0) := by
    simpa only [h, one_div, Function.comp_def] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hNlim
  let b := fun n t => Γ (ψn n (t - 1 / 2))
  let Kb := fun n => KΓ * (N n : ℝ≥0)
  have hbper (n : ℕ) : Function.Periodic (b n) 1 := by
    intro t
    change Γ (ψn n (t + 1 - 1 / 2)) = Γ (ψn n (t - 1 / 2))
    rw [show t + 1 - 1 / 2 = (t - 1 / 2) + 1 by ring, (ψn n).map_add_one, hΓper]
  have hb (n : ℕ) : LipschitzWith (Kb n) (b n) := by
    have hx := (hΓ.comp (hψLip n)).comp (isometry_add_right (-(1 / 2 : ℝ))).lipschitzWith
    simpa only [b, Kb, N, mul_one, Function.comp_def, sub_eq_add_neg] using hx
  have hbK (n : ℕ) (t : ℝ) : b n t ∈ K := hΓK _
  have hphase (t : ℝ) : f (circleMap 0 1 (2 * Real.pi * t - Real.pi)) =
      Γ (ψ (t - 1 / 2)) := by
    rw [show 2 * Real.pi * t - Real.pi = 2 * Real.pi * (t - 1 / 2) by ring, htrace]
  have hbconv : TendstoUniformly b
      (fun t => f (circleMap 0 1 (2 * Real.pi * t - Real.pi))) atTop := by
    have hc := (hΓ.uniformContinuous.comp_tendstoUniformly hψconv).comp (fun t : ℝ => t - 1 / 2)
    simpa only [Function.comp_def, b, hphase] using hc
  have hb0per (n : ℕ) : Function.Periodic (Γ ∘ ψn n) 1 := by
    intro t
    change Γ (ψn n (t + 1)) = Γ (ψn n t)
    rw [(ψn n).map_add_one, hΓper]
  have hsum0 := hsum.const_mul ((KΓ : ℝ) ^ 2)
  simp only [mul_zero] at hsum0
  have hder0 : Tendsto (fun n => h n * ∫ t in Icc (0 : ℝ) 1, ‖deriv (b n) t‖ ^ 2)
      atTop (𝓝 0) := by
    have he (n : ℕ) := integral_deriv_comp_sub_sq_eq_of_periodic (hb0per n) (1 / 2)
    have hbnd (n : ℕ) := integral_deriv_comp_piecewise_affine_lift_sq_le ψ (ψn n)
      (show 0 < N n by dsimp only [N]; omega) (hcell n) (hψLip n) hΓ
    apply squeeze_zero (fun n => mul_nonneg (hh n).1.le (integral_nonneg fun t => sq_nonneg _))
      (fun n => ?_) hsum0
    change h n * _ ≤ _
    rw [show (∫ t in Icc (0 : ℝ) 1, ‖deriv (b n) t‖ ^ 2) =
        ∫ t in Icc (0 : ℝ) 1, ‖deriv (Γ ∘ ψn n) t‖ ^ 2 from he n]
    exact hbnd n
  have hgap0 : Tendsto (fun n => (h n)⁻¹ * ∫ t in Icc (0 : ℝ) 1,
      ‖f (circleMap 0 1 (2 * Real.pi * t - Real.pi)) - b n t‖ ^ 2) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫ t in Icc (0 : ℝ) 1,
        ‖f (circleMap 0 1 (2 * Real.pi * t - Real.pi)) - b n t‖ ^ 2) =
        ∫ t in Icc (0 : ℝ) 1, ‖Γ (ψn n t) - Γ (ψ t)‖ ^ 2 := by
      simp only [hphase, b, norm_sub_rev (Γ (ψ _))]
      apply integral_Icc_comp_sub_eq_of_periodic
        (f := fun t => ‖Γ (ψn n t) - Γ (ψ t)‖ ^ 2) (d := 1 / 2)
      intro t
      change ‖Γ (ψn n (t + 1)) - Γ (ψ (t + 1))‖ ^ 2 = _
      rw [(ψn n).map_add_one, ψ.map_add_one, hΓper, hΓper]
    have hbnd (n : ℕ) := integral_comp_monotone_lift_sub_sq_le_of_grid_knots ψ (ψn n) hψ
      (show 0 < N n by dsimp only [N]; omega) (hknots n) (hψLip n) hΓ
    apply squeeze_zero (fun n => mul_nonneg (inv_nonneg.mpr (hh n).1.le)
      (integral_nonneg fun t => sq_nonneg _)) (fun n => ?_) hsum0
    rw [he n]
    simpa only [h, inv_inv] using hbnd n
  obtain ⟨a, ha, halim, hgap, hder⟩ := exists_inner_radii_tendsto_scaled_boundary_rates
    hf hfs hE h hh hh0 b Kb hb hgap0 hder0
  have ha01 (n : ℕ) : a n ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [(ha n).1, (ha n).2, (hh n).1, (hh n).2]
  obtain ⟨v, Lv, hv, hveq, hWLip, hcore, hWtrace, hWK, hWlim⟩ :=
    exists_thin_annulus_recovery_maps_in_compact_neighborhood hK hU hKU
      f hf hfs hfK T hT hLT hfix hmap
      a ha01 halim b hbper Kb hb hbK hbconv (f 0)
  let u := fun n => periodicLoopCone (f 0) (hbper n)
  let W := fun n => attachThinAnnulus (u n) (v n) T 1 (1 - a n)
  have huLip (n : ℕ) : ∃ L : ℝ≥0, LipschitzWith L (u n) :=
    exists_lipschitzWith_periodicLoopCone (f 0) (hbper n) (hb n)
  choose Ku hKu using huLip
  have huBoundary (n : ℕ) (t : ℝ) : u n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) = b n t :=
    periodicLoopCone_boundary _ _ _
  have hvBoundary (n : ℕ) (t : ℝ) : v n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) =
      f (circleMap 0 (a n) (2 * Real.pi * t - Real.pi)) := by
    rw [hveq n _ (by
      simp only [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_one, le_refl])]
    congr 1
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.real_smul]
  have hfixu (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : T (u n z) = u n z := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, circleMap 0 1 (2 * Real.pi * t - Real.pi) = z := by
      refine ⟨(Complex.arg z + Real.pi) / (2 * Real.pi), ?_⟩
      have he := Complex.norm_mul_exp_arg_mul_I z
      have heq : 2 * Real.pi * ((Complex.arg z + Real.pi) / (2 * Real.pi)) - Real.pi =
          Complex.arg z := by field_simp; ring
      rw [heq]
      simpa only [circleMap, zero_add, Complex.ofReal_one, one_mul, hz] using he
    rw [← ht, huBoundary]
    exact hfix _ (hbK n t)
  have hfixv (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : T (v n z) = v n z := by
    apply hfix
    rw [hveq n z (by simpa only [mem_closedBall, dist_zero_right, hz] using (le_refl (1 : ℝ)))]
    apply hfK
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (ha01 n).1.le, hz, mul_one]
    exact (ha01 n).2.le
  have hwidth (n : ℕ) : 0 < 1 - a n ∧ 1 - a n ≤ 1 / 2 := by
    constructor <;> linarith [(ha n).1, (ha n).2, (hh n).1, (hh n).2]
  have hgap' : Tendsto (fun n => (1 - a n)⁻¹ * ∫ t in Icc (0 : ℝ) 1,
      ‖v n (circleMap 0 1 (2 * Real.pi * t - Real.pi)) -
        u n (circleMap 0 1 (2 * Real.pi * t - Real.pi))‖ ^ 2) atTop (𝓝 0) := by
    simpa only [huBoundary, hvBoundary] using hgap
  have hder' : Tendsto (fun n => (1 - a n) * ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => v n (circleMap 0 1 (2 * Real.pi * t - Real.pi))) t‖ ^ 2 +
        ‖deriv (fun t => u n (circleMap 0 1 (2 * Real.pi * t - Real.pi))) t‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [huBoundary, hvBoundary] using hder
  have hshell := tendsto_annulus_energy_attachThinAnnulus_of_scaled_boundary_rates
    u v Ku Lv hKu hv (fun n => 1 - a n) (Eventually.of_forall hwidth) hgap' hder'
    T hT hLT hfixu hfixv
  refine ⟨W, ψn, a, hWLip, hψLip, hcell, hmarks, hψconv, ?_, ha01, halim, ?_, hWK, hWlim, ?_⟩
  · intro n s
    have hh := hWtrace n (s + 1 / 2)
    have heq : 2 * Real.pi * (s + 1 / 2) - Real.pi = 2 * Real.pi * s := by ring
    simpa only [heq, b, add_sub_cancel_right] using hh
  · intro n z hz
    exact hcore n z (by simpa only [mem_closedBall, dist_zero_right] using hz)
  · intro A hA
    apply tendsto_integral_quadratic_fderiv_of_eqOn_exhausting_closedBall halim
      (Eventually.of_forall fun n => (ha01 n).2.le) f W hK' A hA
      (hWK.mono fun n hn => ⟨hWLip n, hn⟩)
      (Eventually.of_forall fun n z hz => hcore n z (by
        simpa only [mem_closedBall, dist_zero_right] using hz))
      (integrable_quadratic_of_compact_image_energy hf hfs hE hK' (hfK.mono_right hKK') A hA)
    simpa only [sub_sub_cancel, dist_zero_right, W] using hshell

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Interpolation/BoundaryRecovery.lean ======
