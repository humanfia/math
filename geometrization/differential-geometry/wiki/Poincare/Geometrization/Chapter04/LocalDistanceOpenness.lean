module

public import Poincare.Geometrization.Chapter04.OpenImageRank
public import Poincare.Geometrization.Chapter04.ResidualCorrection

@[expose] public section

/-!
# GC blueprint, Chapter 4: local openness of paired distance coordinates

This file formalizes AC23.  The first lemma is the precise sublevel-set
variant of AC14 used in the printed proof: corrections are required only
while the residual is no larger than its initial value.  The remaining
results construct a common paired packet from the strict inequalities at the
basepoint and apply AC22 inside complete local buffers.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03 MeasureTheory

/-- The sublevel-set version of AC14 used by AC23.  The correction operation
is assumed only for points whose residual is at most the initial residual.
The simultaneous induction proves this hypothesis for every iterate before
it is used at the next step. -/
theorem exists_limit_of_buffered_sublevel_corrections
    {Y : Type*} [MetricSpace Y]
    {x₀ : Y} {r : ℝ} (hr : 0 < r)
    (hcomplete : IsComplete (Metric.closedBall x₀ r))
    {O : Set Y} (hCO : Metric.closedBall x₀ r ⊆ O)
    (e : O → ℝ) (he : Continuous e)
    (he_nonneg : ∀ x, 0 ≤ e x)
    {μ c : ℝ} (hμ : 0 < μ) (hc₀ : 0 ≤ c) (hc : c < 1)
    (herror : e ⟨x₀, hCO (Metric.mem_closedBall_self hr.le)⟩ < μ * r)
    (correction : ∀ (x : O), (x : Y) ∈ Metric.closedBall x₀ r →
      0 < e x →
      e x ≤ e ⟨x₀, hCO (Metric.mem_closedBall_self hr.le)⟩ →
      ∃ x' : O,
        e x' ≤ c * e x ∧
        μ * dist x x' ≤ e x - e x') :
    ∃ xlim : O,
      (xlim : Y) ∈ Metric.closedBall x₀ r ∧
      e xlim = 0 ∧
      dist x₀ (xlim : Y) ≤
        e ⟨x₀, hCO (Metric.mem_closedBall_self hr.le)⟩ / μ ∧
      dist x₀ (xlim : Y) < r := by
  classical
  let C : Set Y := Metric.closedBall x₀ r
  have hx₀C : x₀ ∈ C := Metric.mem_closedBall_self hr.le
  let x₀O : O := ⟨x₀, hCO hx₀C⟩
  have herror' : e x₀O / μ < r := by
    apply (div_lt_iff₀ hμ).2
    simpa [x₀O, mul_comm] using herror
  let step : O → O := fun x ↦
    if hx : (x : Y) ∈ C then
      if hpos : 0 < e x then
        if hsub : e x ≤ e x₀O then
          Classical.choose (correction x hx hpos hsub)
        else x
      else x
    else x
  have hstep (x : O) (hx : (x : Y) ∈ C) (hsub : e x ≤ e x₀O) :
      e (step x) ≤ c * e x ∧
      μ * dist x (step x) ≤ e x - e (step x) := by
    by_cases hpos : 0 < e x
    · have hs := Classical.choose_spec (correction x hx hpos hsub)
      simpa only [step, dif_pos hx, dif_pos hpos, dif_pos hsub] using hs
    · have hex : e x = 0 := le_antisymm (le_of_not_gt hpos) (he_nonneg x)
      simp [step, hx, hpos, hex, hc₀]
  let seq : ℕ → O := fun n ↦ Nat.rec x₀O (fun _ x ↦ step x) n
  let total : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.range n, dist (seq k) (seq (k + 1))
  have hseq_zero : seq 0 = x₀O := by rfl
  have hseq_succ (n : ℕ) : seq (n + 1) = step (seq n) := by rfl
  have htotal_zero : total 0 = 0 := by simp [total]
  have htotal_succ (n : ℕ) :
      total (n + 1) = total n + dist (seq n) (seq (n + 1)) := by
    simp [total, Finset.sum_range_succ]
  have hc_le : c ≤ 1 := hc.le
  have hinv : ∀ n : ℕ,
      (seq n).val ∈ C ∧
      0 ≤ total n ∧
      dist x₀O (seq n) ≤ total n ∧
      μ * total n ≤ e x₀O - e (seq n) ∧
      e (seq n) ≤ e x₀O ∧
      e (seq n) ≤ c ^ n * e x₀O := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hseq_zero, x₀O] using hx₀C
        · simp [htotal_zero]
        · simp [hseq_zero, htotal_zero]
        · simp [hseq_zero, htotal_zero]
        · simp [hseq_zero]
        · simp [hseq_zero]
    | succ n ih =>
        obtain ⟨hnC, htotalNonneg, hdistOld, hcumOld, hsubOld, hgeoOld⟩ := ih
        have hs := hstep (seq n) hnC hsubOld
        have htotal_nonneg : 0 ≤ total (n + 1) := by
          rw [htotal_succ]
          positivity
        have hdist : dist x₀O (seq (n + 1)) ≤ total (n + 1) := by
          rw [htotal_succ]
          linarith [dist_triangle x₀O (seq n) (seq (n + 1))]
        have hcum : μ * total (n + 1) ≤ e x₀O - e (seq (n + 1)) := by
          rw [htotal_succ]
          have hs' : μ * dist (seq n) (seq (n + 1)) ≤
              e (seq n) - e (seq (n + 1)) := by
            rw [hseq_succ]
            exact hs.2
          nlinarith
        have htotal_le : total (n + 1) ≤ e x₀O / μ := by
          apply (le_div_iff₀ hμ).2
          have henonneg : 0 ≤ e (seq (n + 1)) := he_nonneg _
          nlinarith
        have hmem : (seq (n + 1)).val ∈ C := by
          change dist (seq (n + 1)).val x₀ ≤ r
          have hdist' : dist (x₀O : O) (seq (n + 1)) < r :=
            hdist.trans_lt (htotal_le.trans_lt herror')
          change dist x₀ (seq (n + 1)).val < r at hdist'
          simpa [dist_comm] using hdist'.le
        have hsubNew : e (seq (n + 1)) ≤ e x₀O := by
          have hstepSub : e (seq (n + 1)) ≤ c * e (seq n) := by
            rw [hseq_succ]
            exact hs.1
          have hmul : c * e (seq n) ≤ e (seq n) := by
            nlinarith [he_nonneg (seq n)]
          exact hstepSub.trans (hmul.trans hsubOld)
        have hresidual : e (seq (n + 1)) ≤ c ^ (n + 1) * e x₀O := by
          calc
            e (seq (n + 1)) = e (step (seq n)) := by rw [hseq_succ]
            _ ≤ c * e (seq n) := hs.1
            _ ≤ c * (c ^ n * e x₀O) :=
              mul_le_mul_of_nonneg_left hgeoOld hc₀
            _ = c ^ (n + 1) * e x₀O := by ring
        exact ⟨hmem, htotal_nonneg, hdist, hcum, hsubNew, hresidual⟩
  have hpair : ∀ {j k : ℕ}, j ≤ k →
      μ * dist (seq j) (seq k) ≤ e (seq j) - e (seq k) := by
    intro j k hjk
    induction k with
    | zero =>
        have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
        subst j
        simp
    | succ k ih =>
        by_cases hj : j = k + 1
        · subst j
          simp
        · have hjk' : j ≤ k := Nat.le_of_lt_succ
            (lt_of_le_of_ne hjk hj)
          have hprev := ih hjk'
          have hs := (hstep (seq k) (hinv k).1 (hinv k).2.2.2.2.1).2
          have hs' : μ * dist (seq k) (seq (k + 1)) ≤
              e (seq k) - e (seq (k + 1)) := by
            rw [hseq_succ]
            exact hs
          have htri := dist_triangle (seq j) (seq k) (seq (k + 1))
          nlinarith [mul_le_mul_of_nonneg_left htri hμ.le]
  have hpow : Tendsto (fun n : ℕ ↦ c ^ n * e x₀O) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc).mul_const (e x₀O)
  have he_zero : Tendsto (fun n : ℕ ↦ e (seq n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ he_nonneg _) (fun n ↦ (hinv n).2.2.2.2.2) hpow
  have hseq_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have he_small : ∀ᶠ n : ℕ in atTop, e (seq n) < μ * ε :=
      (tendsto_order.mp he_zero).2 (μ * ε) (mul_pos hμ hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he_small
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    by_cases hmn : m ≤ n
    · have hp := hpair hmn
      have hem := hN m hm
      have hen : 0 ≤ e (seq n) := he_nonneg _
      nlinarith [show 0 ≤ dist (seq m) (seq n) from dist_nonneg]
    · have hnm : n ≤ m := le_of_not_ge hmn
      have hp := hpair hnm
      have hen := hN n hn
      have hem : 0 ≤ e (seq m) := he_nonneg _
      rw [dist_comm]
      nlinarith [show 0 ≤ dist (seq n) (seq m) from dist_nonneg]
  let cseq : ℕ → C := fun n ↦ ⟨(seq n).val, (hinv n).1⟩
  have hcseq_cauchy : CauchySeq cseq := by
    rw [Metric.cauchySeq_iff] at hseq_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hseq_cauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h := hN m hm n hn
    change dist (seq m).val (seq n).val < ε at h
    change dist (cseq m) (cseq n) < ε
    exact h
  letI : CompleteSpace C := hcomplete.completeSpace_coe
  obtain ⟨xlim, hxlim⟩ := cauchySeq_tendsto_of_complete hcseq_cauchy
  have hseqY : Tendsto (fun n ↦ (seq n).val) atTop (𝓝 (xlim : Y)) := by
    have h := (continuous_subtype_val.tendsto xlim).comp hxlim
    change Tendsto (fun n ↦ (seq n).val) atTop (𝓝 (xlim : Y)) at h
    exact h
  let xlimO : O := ⟨(xlim : Y), hCO xlim.2⟩
  have hseqO : Tendsto seq atTop (𝓝 xlimO) := by
    apply tendsto_subtype_rng.mpr
    exact hseqY
  have he_limit : Tendsto (fun n ↦ e (seq n)) atTop (𝓝 (e xlimO)) :=
    (he.tendsto xlimO).comp hseqO
  have heq_zero : e xlimO = 0 := tendsto_nhds_unique he_limit he_zero
  have hbound : ∀ n, (seq n).val ∈
      Metric.closedBall x₀ (e x₀O / μ) := by
    intro n
    rw [Metric.mem_closedBall]
    have hp := hpair (Nat.zero_le n)
    have hen : 0 ≤ e (seq n) := he_nonneg _
    have hp0 : μ * dist (seq 0) (seq n) ≤ e (seq 0) := by linarith
    have hd : dist (seq 0) (seq n) ≤ e (seq 0) / μ := by
      apply (le_div_iff₀ hμ).2
      simpa [mul_comm] using hp0
    rw [hseq_zero] at hd
    change dist x₀ (seq n).val ≤ e x₀O / μ at hd
    simpa [dist_comm] using hd
  have hxlimBound : (xlim : Y) ∈ Metric.closedBall x₀ (e x₀O / μ) := by
    apply Metric.isClosed_closedBall.mem_of_tendsto hseqY
    exact Eventually.of_forall hbound
  refine ⟨xlimO, xlim.2, heq_zero, ?_, ?_⟩
  · have hb := Metric.mem_closedBall.mp hxlimBound
    simpa [xlimO, x₀O, dist_comm] using hb
  · have hb := Metric.mem_closedBall.mp hxlimBound
    rw [dist_comm] at hb
    exact hb.trans_lt (by simpa [x₀O] using herror')

/-- The paired distance map, with the Euclidean norm on its finite target. -/
def pairedDistanceMapEuclidean
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (z : X) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ pairedDistanceMap P z i

@[simp] theorem pairedDistanceMapEuclidean_apply
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (z : X) (i : Fin m) :
    pairedDistanceMapEuclidean P z i = pairedDistanceMap P z i := rfl

/-- Each coordinate is one-Lipschitz, hence the paired map is
`sqrt m`-Lipschitz for the Euclidean norm. -/
theorem pairedDistanceMapEuclidean_dist_le
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (x y : X) :
    dist (pairedDistanceMapEuclidean P x) (pairedDistanceMapEuclidean P y) ≤
      Real.sqrt m * dist x y := by
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i : Fin m, ((pairedDistanceMapEuclidean P x -
        pairedDistanceMapEuclidean P y) i) ^ 2 ≤
        ∑ _i : Fin m, dist x y ^ 2 := by
      apply Finset.sum_le_sum
      intro i _hi
      have hcoord : |(pairedDistanceMapEuclidean P x -
          pairedDistanceMapEuclidean P y) i| ≤ dist x y := by
        simpa only [pairedDistanceMapEuclidean_apply, PiLp.sub_apply,
          pairedDistanceMap, Real.dist_eq] using
          (dist_dist_dist_le_left x y (P.anchor i false))
      have hsquare := (sq_le_sq₀ (abs_nonneg _)
        dist_nonneg).mpr hcoord
      simpa only [sq_abs] using hsquare
    _ = (m : ℝ) * dist x y ^ 2 := by simp
    _ = (Real.sqrt m * dist x y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m)]

theorem pairedDistanceMapEuclidean_lipschitz
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) :
    LipschitzWith ⟨Real.sqrt m, Real.sqrt_nonneg _⟩
      (pairedDistanceMapEuclidean P) := by
  apply LipschitzWith.of_dist_le_mul
  exact pairedDistanceMapEuclidean_dist_le P

/-- The elementary `ℓ¹` upper bound, stated without choosing a second normed
structure on the finite coordinate type. -/
theorem pairedDistanceMap_l1_dist_le
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (x y : X) :
    ∑ i : Fin m,
        |pairedDistanceMap P x i - pairedDistanceMap P y i| ≤
      m * dist x y := by
  calc
    ∑ i : Fin m,
        |pairedDistanceMap P x i - pairedDistanceMap P y i| ≤
        ∑ _i : Fin m, dist x y := by
      apply Finset.sum_le_sum
      intro i _hi
      simpa only [pairedDistanceMap, Real.dist_eq] using
        (dist_dist_dist_le_left x y (P.anchor i false))
    _ = m * dist x y := by simp

theorem pairedResidualError_nonneg
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
  (P : PairedPacket X m δ a A) (w : Fin m → ℝ) (z : X) :
    0 ≤ pairedResidualError P w z := by
  unfold pairedResidualError pairedResidual
  exact Finset.sum_nonneg fun _i _hi ↦ abs_nonneg _

theorem continuous_pairedResidualError
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (w : Fin m → ℝ) :
    Continuous (pairedResidualError P w) := by
  unfold pairedResidualError pairedResidual pairedDistanceMap
  fun_prop

theorem largestPairedResidual_le_error
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (hm : 1 ≤ m) (P : PairedPacket X m δ a A)
    (w : Fin m → ℝ) (z : X) :
    largestPairedResidual hm P w z ≤ pairedResidualError P w z := by
  obtain ⟨i, hi, _hmax⟩ := exists_eq_largestPairedResidual hm P w z
  rw [← hi]
  unfold pairedResidualError
  exact Finset.single_le_sum
    (fun j _hj ↦ abs_nonneg (pairedDistanceMap P z j - w j))
    (Finset.mem_univ i)

theorem pairedResidualError_eq_zero_iff
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (w : Fin m → ℝ) (z : X) :
    pairedResidualError P w z = 0 ↔
      ∀ i, pairedDistanceMap P z i = w i := by
  unfold pairedResidualError
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [pairedResidual, abs_eq_zero, sub_eq_zero,
      Finset.mem_univ, forall_const]
  · exact fun i _hi ↦ abs_nonneg _

theorem pairedCorrectionScale_pos
    {a A δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    0 < pairedCorrectionScale δ a A := by
  unfold pairedCorrectionScale
  have hK : 0 < hyperbolicFiniteDifferenceConstant a A :=
    hyperbolicFiniteDifferenceConstant_pos ha
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  positivity

/-- A smaller concentric closed ball is complete whenever the larger one is.
This is the closed-subset step used when local completeness supplies a radius
larger than the buffer selected for a particular open set. -/
theorem isComplete_closedBall_of_le
    {X : Type*} [MetricSpace X] {x : X} {r R : ℝ}
    (hcomplete : IsComplete (Metric.closedBall x R)) (hrR : r ≤ R) :
    IsComplete (Metric.closedBall x r) := by
  let C : Set X := Metric.closedBall x R
  let S : Set C := {y | (y : X) ∈ Metric.closedBall x r}
  letI : CompleteSpace C := hcomplete.completeSpace_coe
  have hSclosed : IsClosed S := by
    exact Metric.isClosed_closedBall.preimage continuous_subtype_val
  have hScomplete : IsComplete S := hSclosed.isComplete
  have himage : ((↑) : C → X) '' S = Metric.closedBall x r := by
    ext y
    constructor
    · rintro ⟨z, hzS, rfl⟩
      exact hzS
    · intro hy
      have hyR : y ∈ C := Metric.closedBall_subset_closedBall hrR hy
      exact ⟨⟨y, hyR⟩, hy, rfl⟩
  have hImageComplete : IsComplete (((↑) : C → X) '' S) :=
    Subtype.isComplete_iff.mp hScomplete
  simpa only [himage] using hImageComplete

/-- Comparison of the coordinate `ℓ¹` distance with Euclidean distance.
The deliberately elementary constant `m` is the one used to obtain an open
Euclidean target ball from AC23's `ℓ¹` correction radius. -/
theorem euclidean_l1_dist_le_card_mul
    {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin m, |u i - v i| ≤ m * dist u v := by
  calc
    ∑ i : Fin m, |u i - v i| ≤ ∑ _i : Fin m, dist u v := by
      apply Finset.sum_le_sum
      intro i _hi
      rw [dist_eq_norm]
      calc
        |u i - v i| = ‖(u - v) i‖ := by
          simp only [PiLp.sub_apply, Real.norm_eq_abs]
        _ ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) i
    _ = m * dist u v := by simp

set_option maxHeartbeats 1200000 in
/-- The quantitative local-surjectivity core of AC23 for an already supplied
quality-`δ` paired packet.  It is formulated for every open subset of the
packet domain, which is exactly the local criterion needed for an open map. -/
theorem exists_ball_subset_pairedDistanceMap_image
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X)
    (hcomplete : IsLocallyCompleteMetricSpace X)
    {m : ℕ} {a A δ : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * m))
    (ha : 0 < a) (haA : a ≤ A)
    (P : PairedPacket X m δ a A)
    (W : Set P.domain) (hW : IsOpen W)
    (z : P.domain) (hz : z ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧
      Metric.ball (pairedDistanceMapEuclidean P z) ε ⊆
        (fun x : P.domain ↦ pairedDistanceMapEuclidean P x) '' W := by
  classical
  let O : Set X := Subtype.val '' W
  have hzO : (z : X) ∈ O := ⟨z, hz, rfl⟩
  have hOopen : IsOpen O := by
    dsimp only [O]
    exact P.domain_open.isOpenMap_subtype_val W hW
  have hOdomain : O ⊆ P.domain := by
    rintro y ⟨yW, _hyW, rfl⟩
    exact yW.property
  obtain ⟨s, hs, hsO⟩ := Metric.isOpen_iff.mp hOopen (z : X) hzO
  obtain ⟨R, hR, hcompleteR⟩ := hcomplete (z : X)
  let r : ℝ := min (R / 2) (s / 4)
  have hr : 0 < r := by
    dsimp only [r]
    positivity
  have hrR : r ≤ R := by
    calc
      r ≤ R / 2 := min_le_left _ _
      _ ≤ R := by linarith
  have htwoR : 2 * r < s := by
    have hrs : r ≤ s / 4 := min_le_right _ _
    linarith
  have hballTwoO : Metric.ball (z : X) (2 * r) ⊆ O := by
    intro y hy
    apply hsO
    rw [Metric.mem_ball] at hy ⊢
    exact hy.trans htwoR
  have hCO : Metric.closedBall (z : X) r ⊆ O := by
    intro y hy
    apply hballTwoO
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  have hcompleteC : IsComplete (Metric.closedBall (z : X) r) :=
    isComplete_closedBall_of_le hcompleteR hrR
  let μ : ℝ := pairedCorrectionMu m δ
  let c : ℝ := pairedCorrectionLambda m δ
  obtain ⟨hμLower, hμUpper⟩ := pairedCorrectionMu_bounds hm hδ hδm
  obtain ⟨hcNonneg, hcUpper⟩ := pairedCorrectionLambda_bounds hm hδ hδm
  have hμPos : 0 < μ := by
    dsimp only [μ]
    linarith
  have hμOne : μ < 1 := by simpa only [μ] using hμUpper
  have hcLt : c < 1 := by simpa only [c] using hcUpper
  have hcZero : 0 ≤ c := by simpa only [c] using hcNonneg
  let t₀ : ℝ := pairedCorrectionScale δ a A
  have ht₀ : 0 < t₀ := by
    simpa only [t₀] using pairedCorrectionScale_pos ha hδ
  let ε₀ : ℝ := min t₀ (μ * r / 2)
  have hε₀ : 0 < ε₀ := by
    dsimp only [ε₀]
    positivity
  have hmReal : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  refine ⟨ε₀ / m, div_pos hε₀ hmReal, ?_⟩
  intro w hw
  rw [Metric.mem_ball] at hw
  have hw' : dist (pairedDistanceMapEuclidean P z) w < ε₀ / m := by
    simpa only [dist_comm] using hw
  let target : Fin m → ℝ := fun i ↦ w i
  let e₀ : ℝ := pairedResidualError P target z
  have he₀Upper : e₀ ≤
      m * dist (pairedDistanceMapEuclidean P z) w := by
    have h := euclidean_l1_dist_le_card_mul
      (pairedDistanceMapEuclidean P z) w
    simpa only [e₀, target, pairedResidualError, pairedResidual,
      pairedDistanceMapEuclidean_apply] using h
  have he₀ : e₀ < ε₀ := by
    calc
      e₀ ≤ m * dist (pairedDistanceMapEuclidean P z) w := he₀Upper
      _ < m * (ε₀ / m) := mul_lt_mul_of_pos_left hw' hmReal
      _ = ε₀ := by field_simp
  let e : O → ℝ := fun x ↦ pairedResidualError P target x
  have heContinuous : Continuous e := by
    exact (continuous_pairedResidualError P target).comp continuous_subtype_val
  have heNonneg : ∀ x, 0 ≤ e x := by
    intro x
    exact pairedResidualError_nonneg P target x
  have hbaseError : e ⟨(z : X), hCO (Metric.mem_closedBall_self hr.le)⟩ = e₀ := rfl
  have herror : e ⟨(z : X), hCO (Metric.mem_closedBall_self hr.le)⟩ < μ * r := by
    rw [hbaseError]
    calc
      e₀ < ε₀ := he₀
      _ ≤ μ * r / 2 := min_le_right _ _
      _ < μ * r := by nlinarith [mul_pos hμPos hr]
  have hcorrection : ∀ (x : O),
      (x : X) ∈ Metric.closedBall (z : X) r →
      0 < e x →
      e x ≤ e ⟨(z : X), hCO (Metric.mem_closedBall_self hr.le)⟩ →
      ∃ x' : O,
        e x' ≤ c * e x ∧
        μ * dist x x' ≤ e x - e x' := by
    intro x hxC hxPos hxSub
    let h : ℝ := largestPairedResidual hm P target x
    have hxErrorLe : pairedResidualError P target x ≤ e₀ := by
      simpa only [e, hbaseError] using hxSub
    have hhError : h ≤ pairedResidualError P target x := by
      simpa only [h] using largestPairedResidual_le_error hm P target (x : X)
    have hhE₀ : h ≤ e₀ := hhError.trans hxErrorLe
    have hhScale : h ≤ pairedCorrectionScale δ a A := by
      calc
        h ≤ e₀ := hhE₀
        _ ≤ ε₀ := he₀.le
        _ ≤ t₀ := min_le_left _ _
        _ = pairedCorrectionScale δ a A := rfl
    have hhR : h < r := by
      calc
        h ≤ e₀ := hhE₀
        _ < ε₀ := he₀
        _ ≤ μ * r / 2 := min_le_right _ _
        _ < r := by nlinarith [mul_pos hμPos hr]
    have hballO : Metric.closedBall (x : X) h ⊆ O := by
      intro y hy
      apply hballTwoO
      have hyx : dist y (x : X) ≤ h := Metric.mem_closedBall.mp hy
      have hxz : dist (x : X) (z : X) ≤ r := Metric.mem_closedBall.mp hxC
      rw [Metric.mem_ball]
      calc
        dist y (z : X) ≤ dist y (x : X) + dist (x : X) (z : X) :=
          dist_triangle _ _ _
        _ ≤ h + r := add_le_add hyx hxz
        _ < 2 * r := by linarith
    have hballDomain : Metric.closedBall (x : X) h ⊆ P.domain :=
      fun y hy ↦ hOdomain (hballO hy)
    obtain ⟨move⟩ := exists_largestResidualCorrection hX hm hδ hδm
      ha haA P target (hOdomain x.property)
      (by simpa only [e] using hxPos) hhScale hballDomain
    have hmoveBall : move.point ∈ Metric.closedBall (x : X) h := by
      rw [Metric.mem_closedBall]
      simpa only [dist_comm] using move.distance_eq.le
    let yO : O := ⟨move.point, hballO hmoveBall⟩
    refine ⟨yO, ?_, ?_⟩
    · simpa only [e, yO, c] using move.error_contracts
    · change pairedCorrectionMu m δ * dist (x : X) move.point ≤
          pairedResidualError P target (x : X) -
            pairedResidualError P target move.point
      exact move.displacement_budget
  obtain ⟨xlim, _hxlimC, hxlimZero, _hxlimBound, _hxlimInside⟩ :=
    exists_limit_of_buffered_sublevel_corrections hr hcompleteC hCO e
      heContinuous heNonneg hμPos hcZero hcLt herror hcorrection
  have hxlimCoordinates : ∀ i,
      pairedDistanceMap P (xlim : X) i = target i := by
    apply (pairedResidualError_eq_zero_iff P target (xlim : X)).mp
    simpa only [e] using hxlimZero
  have hxlimMap : pairedDistanceMapEuclidean P (xlim : X) = w := by
    ext i
    simpa only [pairedDistanceMapEuclidean_apply, target] using
      hxlimCoordinates i
  obtain ⟨xW, hxW, hxWval⟩ := xlim.property
  refine ⟨xW, hxW, ?_⟩
  change pairedDistanceMapEuclidean P (xW : X) = w
  rw [hxWval]
  exact hxlimMap

/-- A quality-`δ` paired packet in a locally complete length space has an
open distance-coordinate map. -/
theorem pairedDistanceMap_isOpenMap
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X)
    (hcomplete : IsLocallyCompleteMetricSpace X)
    {m : ℕ} {a A δ : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * m))
    (ha : 0 < a) (haA : a ≤ A)
    (P : PairedPacket X m δ a A) :
    IsOpenMap (fun x : P.domain ↦ pairedDistanceMapEuclidean P x) := by
  intro W hW
  rw [Metric.isOpen_iff]
  intro w hw
  obtain ⟨z, hz, rfl⟩ := hw
  exact exists_ball_subset_pairedDistanceMap_image hX hcomplete hm hδ hδm
    ha haA P W hW z hz

theorem pairedDistanceMapEuclidean_lipschitzOnDomain
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) :
    LipschitzWith ⟨Real.sqrt m, Real.sqrt_nonneg _⟩
      (fun x : P.domain ↦ pairedDistanceMapEuclidean P x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact pairedDistanceMapEuclidean_dist_le P x y

/-- AC15 applied to AC23's open paired distance map. -/
theorem pairedPacket_rank_le
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X)
    (hcomplete : IsLocallyCompleteMetricSpace X)
    {m n : ℕ} {a A δ : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * m))
    (ha : 0 < a) (haA : a ≤ A)
    (P : PairedPacket X m δ a A) (z : P.domain)
    (hdim : dimH P.domain ≤ (n : ℝ≥0∞)) :
    m ≤ n := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_subset_pairedDistanceMap_image
    hX hcomplete hm hδ hδm ha haA P Set.univ isOpen_univ z (Set.mem_univ z)
  have hballRange : Metric.ball (pairedDistanceMapEuclidean P z) ε ⊆
      Set.range (fun x : P.domain ↦ pairedDistanceMapEuclidean P x) := by
    intro w hw
    obtain ⟨x, _hx, hxw⟩ := hball hw
    exact ⟨x, hxw⟩
  exact coordinate_rank_le_of_lipschitz_open_image
    (fun x : P.domain ↦ pairedDistanceMapEuclidean P x)
    (pairedDistanceMapEuclidean_lipschitzOnDomain P)
    hdim hε hballRange

/-- The data at the center of AC23 before continuity is used to shrink the
common comparison neighborhood.  The angle margins are exactly those in the
source, with quality `δ / 2`. -/
structure InitialPairedConfiguration
    (X : Type*) [MetricSpace X] (q : X) (m : ℕ) (δ : ℝ) where
  region : Set X
  region_mem_nhds : region ∈ 𝓝 q
  anchor : Fin m → Bool → X
  anchor_injective :
    Function.Injective (fun p : Fin m × Bool ↦ anchor p.1 p.2)
  anchor_mem_region : ∀ i side, anchor i side ∈ region
  opposite_at_base : ∀ i,
    Real.pi - δ / 2 <
      hyperbolicComparisonAngle q (anchor i false) (anchor i true)
  cross_at_base : ∀ {i j}, i ≠ j → ∀ side₁ side₂,
    Real.pi / 2 - δ / 2 <
      hyperbolicComparisonAngle q (anchor i side₁) (anchor j side₂)
  four_point : HasFourPointLowerComparisonAtMinusOneOn region

@[simp] theorem hyperbolicComparisonAngle_self_left
    {X : Type*} [MetricSpace X] (q z : X) :
    hyperbolicComparisonAngle q q z = 0 := by
  simp [hyperbolicComparisonAngle, hyperbolicComparisonCosine]

@[simp] theorem hyperbolicComparisonAngle_self_right
    {X : Type*} [MetricSpace X] (q z : X) :
    hyperbolicComparisonAngle q z q = 0 := by
  simp [hyperbolicComparisonAngle, hyperbolicComparisonCosine]

/-- The strict opposite-angle hypothesis already excludes the center from
the finite anchor family; this is derived rather than added as an assumption. -/
theorem InitialPairedConfiguration.center_ne_anchor
    {X : Type*} [MetricSpace X] {q : X} {m : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hδm : δ ≤ 1 / (100 * m))
    (C : InitialPairedConfiguration X q m δ)
    (i : Fin m) (side : Bool) :
    q ≠ C.anchor i side := by
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hmReal
  have hden : (100 : ℝ) ≤ 100 * m := by nlinarith
  have hδsmall : δ ≤ 1 / 100 :=
    hδm.trans (one_div_le_one_div_of_le (by norm_num) hden)
  have hmargin : 0 < Real.pi - δ / 2 := by
    linarith [Real.two_le_pi]
  intro hq
  have hangle := C.opposite_at_base i
  cases side with
  | false =>
      rw [← hq, hyperbolicComparisonAngle_self_left] at hangle
      linarith
  | true =>
      rw [← hq, hyperbolicComparisonAngle_self_right] at hangle
      linarith

/-- The local quality-`δ` packet obtained after shrinking the center
neighborhood in AC23. -/
structure LocalPairedPacket
    {X : Type*} [MetricSpace X] {q : X} {m : ℕ} {δ : ℝ}
    (C : InitialPairedConfiguration X q m δ) where
  lowerBound : ℝ
  upperBound : ℝ
  lowerBound_pos : 0 < lowerBound
  lowerBound_le_upperBound : lowerBound ≤ upperBound
  packet : PairedPacket X m δ lowerBound upperBound
  center_mem_domain : q ∈ packet.domain
  region_eq : packet.region = C.region
  anchor_eq : packet.anchor = C.anchor

set_option maxHeartbeats 600000 in
/-- Continuity of the finite distance and comparison-angle family upgrades
the quality `δ/2` inequalities at the center to one common quality-`δ`
paired packet. -/
theorem exists_localPairedPacket
    {X : Type*} [MetricSpace X] {q : X} {m : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * m))
    (C : InitialPairedConfiguration X q m δ) :
    Nonempty (LocalPairedPacket C) := by
  classical
  let values : Finset ℝ := Finset.univ.image
    (fun p : Fin m × Bool ↦ dist q (C.anchor p.1 p.2))
  have hvalues : values.Nonempty := by
    let i : Fin m := ⟨0, by omega⟩
    exact ⟨dist q (C.anchor i false),
      Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, rfl⟩⟩
  let dmin : ℝ := values.min' hvalues
  let dmax : ℝ := values.max' hvalues
  have hdmin_mem : dmin ∈ values := by
    exact Finset.min'_mem values hvalues
  have hdmax_mem : dmax ∈ values := by
    exact Finset.max'_mem values hvalues
  have hdmin_pos : 0 < dmin := by
    obtain ⟨p, _hp, hpEq⟩ := Finset.mem_image.mp hdmin_mem
    rw [← hpEq]
    exact dist_pos.mpr (C.center_ne_anchor hm hδm p.1 p.2)
  have hdmin_le (i : Fin m) (side : Bool) :
      dmin ≤ dist q (C.anchor i side) := by
    exact Finset.min'_le values _
      (Finset.mem_image.mpr ⟨(i, side), Finset.mem_univ _, rfl⟩)
  have hle_dmax (i : Fin m) (side : Bool) :
      dist q (C.anchor i side) ≤ dmax := by
    exact Finset.le_max' values _
      (Finset.mem_image.mpr ⟨(i, side), Finset.mem_univ _, rfl⟩)
  have hdmin_dmax : dmin ≤ dmax := Finset.min'_le_max' values hvalues
  let a : ℝ := dmin / 2
  let A : ℝ := dmax + 1
  have ha : 0 < a := by dsimp only [a]; linarith
  have haA : a ≤ A := by
    dsimp only [a, A]
    linarith
  have hdistance : ∀ᶠ x in 𝓝 q, ∀ i side,
      a ≤ dist x (C.anchor i side) ∧
        dist x (C.anchor i side) ≤ A := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro side
    have hcont : ContinuousAt (fun x : X ↦ dist x (C.anchor i side)) q :=
      (continuous_id.dist continuous_const).continuousAt
    have hlo : a < dist q (C.anchor i side) := by
      have := hdmin_le i side
      dsimp only [a]
      linarith
    have hup : dist q (C.anchor i side) < A := by
      have := hle_dmax i side
      dsimp only [A]
      linarith
    filter_upwards [continuousAt_const.eventually_lt hcont hlo,
      hcont.eventually_lt continuousAt_const hup] with x hxlo hxup
    exact ⟨hxlo.le, hxup.le⟩
  have hopposite : ∀ᶠ x in 𝓝 q, ∀ i,
      Real.pi - δ <
        hyperbolicComparisonAngle x (C.anchor i false) (C.anchor i true) := by
    apply Filter.eventually_all.mpr
    intro i
    have hq : Real.pi - δ <
        hyperbolicComparisonAngle q (C.anchor i false) (C.anchor i true) := by
      linarith [C.opposite_at_base i]
    exact continuousAt_const.eventually_lt
      (continuousAt_hyperbolicComparisonAngle
        (C.center_ne_anchor hm hδm i false)
        (C.center_ne_anchor hm hδm i true)) hq
  have hcross : ∀ᶠ x in 𝓝 q, ∀ {i j}, i ≠ j → ∀ side₁ side₂,
      Real.pi / 2 - δ <
        hyperbolicComparisonAngle x (C.anchor i side₁) (C.anchor j side₂) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _x hne ↦ (hne hij).elim
    · have hside : ∀ᶠ x in 𝓝 q, ∀ side₁ side₂,
          Real.pi / 2 - δ <
            hyperbolicComparisonAngle x (C.anchor i side₁)
              (C.anchor j side₂) := by
        apply Filter.eventually_all.mpr
        intro side₁
        apply Filter.eventually_all.mpr
        intro side₂
        have hq : Real.pi / 2 - δ <
            hyperbolicComparisonAngle q (C.anchor i side₁)
              (C.anchor j side₂) := by
          linarith [C.cross_at_base hij side₁ side₂]
        exact continuousAt_const.eventually_lt
          (continuousAt_hyperbolicComparisonAngle
            (C.center_ne_anchor hm hδm i side₁)
            (C.center_ne_anchor hm hδm j side₂)) hq
      exact hside.mono fun _x hx _hne ↦ hx
  have hall : ∀ᶠ x in 𝓝 q,
      x ∈ C.region ∧
      (∀ i side, a ≤ dist x (C.anchor i side) ∧
        dist x (C.anchor i side) ≤ A) ∧
      (∀ i, Real.pi - δ <
        hyperbolicComparisonAngle x (C.anchor i false) (C.anchor i true)) ∧
      (∀ {i j}, i ≠ j → ∀ side₁ side₂,
        Real.pi / 2 - δ <
          hyperbolicComparisonAngle x (C.anchor i side₁)
            (C.anchor j side₂)) := by
    filter_upwards [C.region_mem_nhds, hdistance, hopposite, hcross] with
      x hxRegion hxDistance hxOpposite hxCross
    exact ⟨hxRegion, hxDistance, hxOpposite, hxCross⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hall
  let P : PairedPacket X m δ a A := {
    region := C.region
    domain := Metric.ball q ρ
    domain_open := Metric.isOpen_ball
    domain_subset_region := fun _x hx ↦ (hball (Metric.mem_ball.mp hx)).1
    anchor := C.anchor
    anchor_injective := C.anchor_injective
    anchor_mem_region := C.anchor_mem_region
    distance_bounds := fun x hx ↦ (hball (Metric.mem_ball.mp hx)).2.1
    opposite_angle := fun x hx ↦ (hball (Metric.mem_ball.mp hx)).2.2.1
    cross_angle := fun x hx ↦ (hball (Metric.mem_ball.mp hx)).2.2.2
    four_point := C.four_point }
  exact ⟨{
    lowerBound := a
    upperBound := A
    lowerBound_pos := ha
    lowerBound_le_upperBound := haA
    packet := P
    center_mem_domain := by
      exact Metric.mem_ball_self hρ
    region_eq := rfl
    anchor_eq := rfl }⟩

/-- The complete conclusion of AC23.  It contains an open neighborhood of
the center through `localPacket.packet.domain`, openness of the distance map,
both printed upper Lipschitz bounds, and the Hausdorff-dimension rank ceiling.
There is intentionally no injectivity or lower bilipschitz field. -/
structure LocalPairedDistanceChart
    {X : Type*} [MetricSpace X] {q : X} {m : ℕ} {δ : ℝ}
    (C : InitialPairedConfiguration X q m δ) where
  localPacket : LocalPairedPacket C
  distanceMap_open : IsOpenMap
    (fun x : localPacket.packet.domain ↦
      pairedDistanceMapEuclidean localPacket.packet x)
  l1_lipschitz : ∀ x y : localPacket.packet.domain,
    ∑ i : Fin m,
        |pairedDistanceMap localPacket.packet x i -
          pairedDistanceMap localPacket.packet y i| ≤
      m * dist x y
  euclidean_lipschitz :
    LipschitzWith ⟨Real.sqrt m, Real.sqrt_nonneg _⟩
      (fun x : localPacket.packet.domain ↦
        pairedDistanceMapEuclidean localPacket.packet x)
  rank_ceiling : ∀ n : ℕ,
    dimH localPacket.packet.domain ≤ (n : ℝ≥0∞) → m ≤ n

set_option maxHeartbeats 1400000 in
/-- **AC23, local openness from a common paired packet.**

Starting only from the common comparison neighborhood and the quality
`δ/2` inequalities at `q`, this theorem shrinks to a quality-`δ` packet,
uses AC22 plus the complete-buffer limit to prove openness, and invokes AC15
for the rank ceiling. -/
theorem local_openness_from_common_paired_packet
    {X : Type*} [MetricSpace X] {q : X} {m : ℕ} {δ : ℝ}
    (hX : IsMetricLengthSpace X)
    (hcomplete : IsLocallyCompleteMetricSpace X)
    (hm : 1 ≤ m) (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * m))
    (C : InitialPairedConfiguration X q m δ) :
    Nonempty (LocalPairedDistanceChart C) := by
  obtain ⟨L⟩ := exists_localPairedPacket hm hδ hδm C
  let P := L.packet
  have hOpen : IsOpenMap
      (fun x : P.domain ↦ pairedDistanceMapEuclidean P x) :=
    pairedDistanceMap_isOpenMap hX hcomplete hm hδ hδm
      L.lowerBound_pos L.lowerBound_le_upperBound P
  have hL1 : ∀ x y : P.domain,
      ∑ i : Fin m,
          |pairedDistanceMap P x i - pairedDistanceMap P y i| ≤
        m * dist x y := by
    intro x y
    exact pairedDistanceMap_l1_dist_le P x y
  have hEuclidean :
      LipschitzWith ⟨Real.sqrt m, Real.sqrt_nonneg _⟩
        (fun x : P.domain ↦ pairedDistanceMapEuclidean P x) :=
    pairedDistanceMapEuclidean_lipschitzOnDomain P
  have hRank : ∀ n : ℕ,
      dimH P.domain ≤ (n : ℝ≥0∞) → m ≤ n := by
    intro n hdim
    exact pairedPacket_rank_le hX hcomplete hm hδ hδm
      L.lowerBound_pos L.lowerBound_le_upperBound P
      ⟨q, L.center_mem_domain⟩ hdim
  exact ⟨{
    localPacket := L
    distanceMap_open := hOpen
    l1_lipschitz := hL1
    euclidean_lipschitz := hEuclidean
    rank_ceiling := hRank }⟩

end

end Poincare.Geometrization.Chapter04
