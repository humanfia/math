-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/DyadicScale.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/Scale/Collapse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Defs
import Submission.DG.Geometry.Comparison.Volume.SmallBall

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/DyadicScale.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_drop_lower
    (W : ℕ → ℝ) {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hW : ∀ j : ℕ, 0 ≤ W j) (hε : 0 < ε)
    (hlow : ∀ᶠ j : ℕ in Filter.atTop, ε ≤ W j) :
    ∃ j : ℕ, q * W j < W (j + 1) ∧ W j ≤ W 0 := by
  classical
  have hex : ∃ j : ℕ, q * W j < W (j + 1) := by
    by_contra hnone
    push Not at hnone
    have hbound : ∀ j : ℕ, W j ≤ q ^ j * W 0 := by
      intro j
      induction j with
      | zero =>
          simpa only [pow_zero, one_mul] using (le_refl (W 0))
      | succ j ih =>
          calc
            W (j + 1) ≤ q * W j := hnone j
            _ ≤ q * (q ^ j * W 0) := mul_le_mul_of_nonneg_left ih hq0
            _ = q ^ (j + 1) * W 0 := by rw [pow_succ]; ring
    have htend : Filter.Tendsto (fun j : ℕ => q ^ j * W 0)
        Filter.atTop (nhds 0) :=
      by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (W 0)
    have hsmall : ∀ᶠ j : ℕ in Filter.atTop, q ^ j * W 0 < ε :=
      htend.eventually_lt_const hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlow.and hsmall)
    obtain ⟨hNlow, hNsmall⟩ := hN N le_rfl
    exact (not_lt_of_ge hNlow) (lt_of_le_of_lt (hbound N) hNsmall)
  let j : ℕ := Nat.find hex
  have hj : q * W j < W (j + 1) := Nat.find_spec hex
  have hprefix : ∀ k : ℕ, k ≤ j → W k ≤ W 0 := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
        intro hk
        have hkj : k < j := Nat.lt_of_succ_le hk
        have hnot : ¬q * W k < W (k + 1) := Nat.find_min hex hkj
        have hstep : W (k + 1) ≤ W k := by
          calc
            W (k + 1) ≤ q * W k := le_of_not_gt hnot
            _ ≤ W k := by
              exact mul_le_of_le_one_left (hW k) (le_of_lt hq1)
        exact hstep.trans (ih (Nat.le_trans (Nat.le_succ k) hk))
  exact ⟨j, hj, hprefix j le_rfl⟩

theorem exists_ratio_cross
    (V a : ℕ → ℝ) {κ c : ℝ} (hc : 0 ≤ c)
    (hscale : ∀ j : ℕ, a j = c * a (j + 1))
    (hzero : V 0 < κ * a 0)
    (hhit : ∃ N : ℕ, κ * a N ≤ V N) :
    ∃ j : ℕ, V j < c * V (j + 1) := by
  classical
  let P : ℕ → Prop := fun j => κ * a j ≤ V j
  have hP : ∃ N : ℕ, P N := hhit
  let N : ℕ := Nat.find hP
  have hN : P N := Nat.find_spec hP
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hN' : P 0 := by simpa only [hN0] using hN
    exact (not_le_of_gt hzero) hN'
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_ne
  let j : ℕ := N - 1
  have hjN : j + 1 = N := by
    dsimp only [j]
    omega
  have hjlt : j < N := by omega
  have hj : ¬P j := Nat.find_min hP hjlt
  refine ⟨j, ?_⟩
  have hjlt' : V j < κ * a j := lt_of_not_ge hj
  calc
    V j < κ * a j := hjlt'
    _ = c * (κ * a (j + 1)) := by rw [hscale]; ring
    _ ≤ c * V (j + 1) := mul_le_mul_of_nonneg_left (by simpa only [hjN] using hN) hc

theorem exists_dyadic_scale
    (V : ℕ → ℝ) (n : ℕ) {κ r : ℝ}
    (hzero : V 0 < κ * r ^ n)
    (hhit : ∃ N : ℕ, κ * (r / (2 : ℝ) ^ N) ^ n ≤ V N) :
    ∃ j : ℕ, V j < (2 : ℝ) ^ n * V (j + 1) := by
  let a : ℕ → ℝ := fun j => (r / (2 : ℝ) ^ j) ^ n
  apply exists_ratio_cross V a (κ := κ) (c := (2 : ℝ) ^ n) (by positivity)
  · intro j
    dsimp only [a]
    rw [div_pow, div_pow]
    field_simp
    rw [pow_add, mul_pow]
    norm_num
    ring
  · simpa only [a, pow_zero, div_one] using hzero
  · simpa only [a] using hhit

end DifferentialGeometry.Analysis.Calculus
end
-- ====== end DifferentialGeometry/Analysis/Calculus/DyadicScale.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/Scale/Collapse.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle Set
open scoped Manifold ContDiff ENNReal

open DifferentialGeometry.Integral.Measure

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

namespace FlowMetricBall

variable {S : SolutionOn (I := I) (M := M) D}
variable {time : RealTimeInterval.FlowTime D}

def shrink (B : FlowMetricBall S time) (q : ℝ) (hq : 0 < q) :
    FlowMetricBall S time where
  center := B.center
  radius := q * B.radius
  radius_pos := mul_pos hq B.radius_pos

def dyadic (B : FlowMetricBall S time) (j : ℕ) : FlowMetricBall S time :=
  B.shrink ((1 / 2 : ℝ) ^ j) (by positivity)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I 1 M] in
@[simp] theorem dyadic_radius (B : FlowMetricBall S time) (j : ℕ) :
    (B.dyadic j).radius = (1 / 2 : ℝ) ^ j * B.radius := rfl

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I 1 M] in
theorem dyadic_succ_radius (B : FlowMetricBall S time) (j : ℕ) :
    (B.dyadic (j + 1)).radius = (B.dyadic j).radius / 2 := by
  simp only [dyadic_radius, pow_succ]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I 1 M] in
theorem shrink_setAt
    (B : FlowMetricBall S time) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (t : ℝ) :
    (B.shrink q hq).setAt t ⊆ B.setAt t := by
  intro x hx
  have hqr : q * B.radius ≤ B.radius := by
    nlinarith [B.radius_pos]
  exact lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hqr)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I 1 M] in
theorem shrink_nested
    (B : FlowMetricBall S time) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (B.shrink q hq).Nested B :=
  shrink_setAt B hq hq1 time

omit [SigmaCompactSpace M] in
theorem shrink_rm
    (B : FlowMetricBall S time) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hB : B.IsRmControlled) :
    (B.shrink q hq).IsRmControlled := by
  have hq0 : 0 ≤ q := hq.le
  have hqr0 : 0 ≤ q * B.radius := mul_nonneg hq0 B.radius_pos.le
  have hqr : q * B.radius ≤ B.radius := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 B.radius_pos.le
  have hsq : (q * B.radius) ^ 2 ≤ B.radius ^ 2 := by
    exact pow_le_pow_left₀ hqr0 hqr 2
  constructor
  · intro t ht
    apply hB.1
    constructor
    · exact le_trans (by nlinarith : (time : ℝ) - B.radius ^ 2 ≤
          (time : ℝ) - (q * B.radius) ^ 2) ht.1
    · exact ht.2
  · intro t ht x hx
    have ht' : t ∈ Set.Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) := by
      constructor
      · exact le_trans (by nlinarith : (time : ℝ) - B.radius ^ 2 ≤
            (time : ℝ) - (q * B.radius) ^ 2) ht.1
      · exact ht.2
    have hx' : x ∈ B.setAt t := shrink_setAt B hq hq1 t hx
    have hcurv := hB.2 t ht' x hx'
    have hrpow : (q * B.radius) ^ 4 ≤ B.radius ^ 4 := by
      exact pow_le_pow_left₀ hqr0 hqr 4
    have hRm0 : 0 ≤ rmNormSq S t x := by
      exact normSq0S_nonneg (I := I) (S.base.metric t) x 4 (S.base.rm04 t x)
    exact (mul_le_mul_of_nonneg_right hrpow hRm0).trans hcurv

theorem exists_coll_scale
    [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless]
    [T2Space (TangentBundle I M)] [T3Space M] [ConnectedSpace M]
    [CompactSpace M]
    (B : FlowMetricBall S time) (hB : B.IsRmControlled) :
    ∃ B' : FlowMetricBall S time,
      B'.Nested B ∧ B'.radius ≤ B.radius ∧ B'.IsRmControlled ∧
      B'.volume.toReal / B'.radius ^ Module.finrank ℝ E ≤
        B.volume.toReal / B.radius ^ Module.finrank ℝ E ∧
      B'.volume.toReal < (2 : ℝ) ^ (Module.finrank ℝ E + 1) *
        (volumeMeasureOn (I := I) (M := M) S.family time
          {x : M | DifferentialGeometry.riemannianEDistOf
            (I := I) (S.base.metric (time : ℝ)) B'.center x <
              ENNReal.ofReal (B'.radius / 2)}).toReal := by
  let n : ℕ := Module.finrank ℝ E
  let V : ℕ → ℝ := fun j => (B.dyadic j).volume.toReal
  let W : ℕ → ℝ := fun j => V j / (B.dyadic j).radius ^ n
  obtain ⟨ε, ρ, hε, hρ, hvol⟩ :=
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.exists_edist_vol
      (I := I) (g := S.base.metric (time : ℝ)) B.center
  have hr_tend : Filter.Tendsto (fun j : ℕ => (B.dyadic j).radius)
      Filter.atTop (nhds 0) := by
    simpa only [dyadic_radius, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const
          B.radius
  have hr_small : ∀ᶠ j : ℕ in Filter.atTop, (B.dyadic j).radius ≤ ρ := by
    filter_upwards [hr_tend.eventually_lt_const hρ] with j hj
    exact hj.le
  have hW : ∀ j : ℕ, 0 ≤ W j := by
    intro j
    exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg (B.dyadic j).radius_pos.le _)
  have hlow : ∀ᶠ j : ℕ in Filter.atTop, ε ≤ W j := by
    filter_upwards [hr_small] with j hj
    have hjvol := hvol (B.dyadic j).radius (B.dyadic j).radius_pos hj
    have hjvol' : ε * (B.dyadic j).radius ^ n ≤ V j := by
      simpa only [n, V, FlowMetricBall.volume, FlowMetricBall.set,
        FlowMetricBall.setAt, volumeMeasureOn_eq_metric, SolutionOn.family_metric,
        dyadic, shrink] using hjvol
    exact (le_div_iff₀ (pow_pos (B.dyadic j).radius_pos n)).2 hjvol'
  obtain ⟨j, hjdrop, hjbase⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_drop_lower W
      (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hW hε hlow
  refine ⟨B.dyadic j, ?_, ?_, ?_, ?_, ?_⟩
  · apply shrink_nested B (by positivity)
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · rw [dyadic_radius]
    exact mul_le_of_le_one_left B.radius_pos.le
      (pow_le_one₀ (by norm_num) (by norm_num))
  · exact shrink_rm B (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) hB
  · simpa only [W, V, n, dyadic, shrink, pow_zero, one_mul] using hjbase
  · have hrj : 0 < (B.dyadic j).radius := (B.dyadic j).radius_pos
    have hrn : 0 < (B.dyadic j).radius ^ n := pow_pos hrj n
    have hsuc : (B.dyadic (j + 1)).radius ^ n =
        (B.dyadic j).radius ^ n / (2 : ℝ) ^ n := by
      rw [dyadic_succ_radius, div_pow]
    have hdrop : (1 / 2 : ℝ) *
        (V j / (B.dyadic j).radius ^ n) <
          V (j + 1) / ((B.dyadic j).radius ^ n / (2 : ℝ) ^ n) := by
      simpa only [W, hsuc] using hjdrop
    have htwo : 0 < (2 : ℝ) ^ n := by positivity
    have hscaled := mul_lt_mul_of_pos_right hdrop hrn
    have hV : V j < (2 : ℝ) ^ (n + 1) * V (j + 1) := by
      field_simp at hscaled
      rw [pow_succ]
      nlinarith
    rw [← dyadic_succ_radius]
    change V j < (2 : ℝ) ^ (n + 1) * V (j + 1)
    exact hV

end FlowMetricBall

end

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/Scale/Collapse.lean ======
