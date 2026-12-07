module

public import Poincare.Geometrization.Chapter04.IntrinsicLocalCompleteness

@[expose] public section

/-!
# GC blueprint, Chapter 4: buffered successive corrections

This file proves AC14.  The correction point is only assumed to lie in the
open domain.  A simultaneous induction on accumulated displacement and
residual decay proves that every iterate remains in the complete closed ball.
-/

open Filter Set
open scoped Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- **AC14, successive corrections stay in a complete buffer.** -/
theorem exists_limit_of_buffered_corrections
    {Y E : Type*} [MetricSpace Y] [NormedAddCommGroup E]
    {x₀ : Y} {r : ℝ} (hr : 0 < r)
    (hcomplete : IsComplete (Metric.closedBall x₀ r))
    {O : Set Y} (hCO : Metric.closedBall x₀ r ⊆ O)
    (F : O → E) (hF : Continuous F) (v : E)
    {μ c : ℝ} (hμ : 0 < μ) (hc₀ : 0 ≤ c) (hc : c < 1)
    (herror : ‖F ⟨x₀, hCO (Metric.mem_closedBall_self hr.le)⟩ - v‖ < μ * r)
    (correction : ∀ (x : O), (x : Y) ∈ Metric.closedBall x₀ r →
      0 < ‖F x - v‖ →
      ∃ x' : O,
        ‖F x' - v‖ ≤ c * ‖F x - v‖ ∧
        μ * dist x x' ≤ ‖F x - v‖ - ‖F x' - v‖) :
    ∃ xlim : O,
      (xlim : Y) ∈ Metric.closedBall x₀ r ∧
      F xlim = v ∧
      dist x₀ (xlim : Y) ≤
        ‖F ⟨x₀, hCO (Metric.mem_closedBall_self hr.le)⟩ - v‖ / μ ∧
      dist x₀ (xlim : Y) < r := by
  classical
  let C : Set Y := Metric.closedBall x₀ r
  have hx₀C : x₀ ∈ C := Metric.mem_closedBall_self hr.le
  let x₀O : O := ⟨x₀, hCO hx₀C⟩
  let e : O → ℝ := fun x ↦ ‖F x - v‖
  have herror' : e x₀O / μ < r := by
    apply (div_lt_iff₀ hμ).2
    simpa [e, x₀O, mul_comm] using herror
  let step : O → O := fun x ↦
    if hx : (x : Y) ∈ C then
      if he : 0 < e x then Classical.choose (correction x hx he)
      else x
    else x
  have hstep (x : O) (hx : (x : Y) ∈ C) :
      e (step x) ≤ c * e x ∧
      μ * dist x (step x) ≤ e x - e (step x) := by
    by_cases he : 0 < e x
    · have hs := Classical.choose_spec (correction x hx he)
      simpa only [step, dif_pos hx, dif_pos he, e] using hs
    · have hex : e x = 0 := le_antisymm (le_of_not_gt he) (norm_nonneg _)
      simp [step, hx, he, hex, hc₀]
  let seq : ℕ → O := fun n ↦ Nat.rec x₀O (fun _ x ↦ step x) n
  let total : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.range n, dist (seq k) (seq (k + 1))
  have hseq_zero : seq 0 = x₀O := by rfl
  have hseq_succ (n : ℕ) : seq (n + 1) = step (seq n) := by rfl
  have htotal_zero : total 0 = 0 := by simp [total]
  have htotal_succ (n : ℕ) :
      total (n + 1) = total n + dist (seq n) (seq (n + 1)) := by
    simp [total, Finset.sum_range_succ]
  have hinv : ∀ n : ℕ,
      (seq n).val ∈ C ∧
      0 ≤ total n ∧
      dist x₀O (seq n) ≤ total n ∧
      μ * total n ≤ e x₀O - e (seq n) ∧
      e (seq n) ≤ c ^ n * e x₀O := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa [hseq_zero, x₀O] using hx₀C
        · simp [htotal_zero]
        · simp [hseq_zero, htotal_zero]
        · simp [hseq_zero, htotal_zero]
        · simp [hseq_zero]
    | succ n ih =>
        have hs := hstep (seq n) ih.1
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
          nlinarith [ih.2.2.2.1]
        have htotal_le : total (n + 1) ≤ e x₀O / μ := by
          apply (le_div_iff₀ hμ).2
          have henonneg : 0 ≤ e (seq (n + 1)) := norm_nonneg _
          nlinarith
        have hmem : (seq (n + 1)).val ∈ C := by
          change dist (seq (n + 1)).val x₀ ≤ r
          have hdist' : dist (x₀O : O) (seq (n + 1)) < r :=
            hdist.trans_lt (htotal_le.trans_lt herror')
          change dist x₀ (seq (n + 1)).val < r at hdist'
          simpa [dist_comm] using hdist'.le
        have hresidual : e (seq (n + 1)) ≤ c ^ (n + 1) * e x₀O := by
          calc
            e (seq (n + 1)) = e (step (seq n)) := by rw [hseq_succ]
            _ ≤ c * e (seq n) := hs.1
            _ ≤ c * (c ^ n * e x₀O) :=
              mul_le_mul_of_nonneg_left ih.2.2.2.2 hc₀
            _ = c ^ (n + 1) * e x₀O := by ring
        exact ⟨hmem, htotal_nonneg, hdist, hcum, hresidual⟩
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
          have hs := (hstep (seq k) (hinv k).1).2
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
    squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hinv n).2.2.2.2) hpow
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
      have hen : 0 ≤ e (seq n) := norm_nonneg _
      nlinarith [show 0 ≤ dist (seq m) (seq n) from dist_nonneg]
    · have hnm : n ≤ m := le_of_not_ge hmn
      have hp := hpair hnm
      have hen := hN n hn
      have hem : 0 ≤ e (seq m) := norm_nonneg _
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
  have he_limit : Tendsto (fun n ↦ e (seq n)) atTop (𝓝 (e xlimO)) := by
    simpa [e] using
      ((((hF.tendsto xlimO).comp hseqO).sub tendsto_const_nhds).norm)
  have heq_zero : e xlimO = 0 := tendsto_nhds_unique he_limit he_zero
  have hFxlim : F xlimO = v := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact heq_zero
  have hbound : ∀ n, (seq n).val ∈
      Metric.closedBall x₀ (e x₀O / μ) := by
    intro n
    rw [Metric.mem_closedBall]
    have hp := hpair (Nat.zero_le n)
    have hen : 0 ≤ e (seq n) := norm_nonneg _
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
  refine ⟨xlimO, xlim.2, hFxlim, ?_, ?_⟩
  · have hb := Metric.mem_closedBall.mp hxlimBound
    simpa [xlimO, x₀O, e, dist_comm] using hb
  · have hb := Metric.mem_closedBall.mp hxlimBound
    rw [dist_comm] at hb
    exact hb.trans_lt (by simpa [x₀O, e] using herror')

end

end Poincare.Geometrization.Chapter04
