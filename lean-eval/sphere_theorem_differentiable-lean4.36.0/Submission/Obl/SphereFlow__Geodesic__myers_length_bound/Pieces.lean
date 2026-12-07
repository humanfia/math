import Submission.Obl.SphereFlow__Geodesic__myers_length_bound.Junction
import Submission.Obl.SphereFlow__Geodesic__myers_length_bound.Concat

open Bundle Set Filter CovariantDerivative LeanEval.Geometry.SphereTheorem
open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound

section Elementary

/-- If `0 ≤ s a + s² (b + ε)` for all small `s` and every `ε > 0`, then `a = 0` and `b ≥ 0`. -/
theorem quad_nonneg {a b : ℝ}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ → 0 ≤ s * a + s ^ 2 * (b + ε)) :
    a = 0 ∧ 0 ≤ b := by
  have ha : a = 0 := by
    by_contra ha
    have habs : 0 < |a| := abs_pos.mpr ha
    obtain ⟨δ, hδ, hs⟩ := h 1 one_pos
    set τ := min δ (|a| / (2 * (|b| + 1))) with hτ
    have hτ0 : 0 < τ := lt_min hδ (by positivity)
    have hτδ : τ ≤ δ := min_le_left _ _
    have hτs : τ * (|b| + 1) ≤ |a| / 2 := by
      have := min_le_right δ (|a| / (2 * (|b| + 1)))
      rw [← hτ, le_div_iff₀ (by positivity)] at this
      linarith
    have key := hs (-τ * SignType.sign a) (by
      rw [abs_mul, abs_neg, abs_of_pos hτ0]
      rcases lt_trichotomy a 0 with h' | h' | h'
      · simp [h', hτδ]
      · exact absurd h' ha
      · simp [h', hτδ])
    have hsa : SignType.sign a * a = |a| := by
      rcases lt_trichotomy a 0 with h' | h' | h'
      · simp [h', abs_of_neg h']
      · exact absurd h' ha
      · simp [h', abs_of_pos h']
    have hsq : (SignType.sign a : ℝ) ^ 2 = 1 := by
      rcases lt_trichotomy a 0 with h' | h' | h'
      · simp [h']
      · exact absurd h' ha
      · simp [h']
    have e : -τ * SignType.sign a * a + (-τ * SignType.sign a) ^ 2 * (b + 1) =
        -τ * |a| + τ ^ 2 * (b + 1) := by
      rw [mul_assoc, hsa, mul_pow, neg_sq, hsq, mul_one]
    rw [e] at key
    have hb : b + 1 ≤ |b| + 1 := by linarith [le_abs_self b]
    have h1 : τ ^ 2 * (b + 1) ≤ τ * (τ * (|b| + 1)) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hτ0.le) hτ0.le
    have h2 : τ * (τ * (|b| + 1)) ≤ τ * (|a| / 2) := mul_le_mul_of_nonneg_left hτs hτ0.le
    nlinarith
  refine ⟨ha, ?_⟩
  by_contra hb
  push Not at hb
  obtain ⟨δ, hδ, hs⟩ := h (-b / 2) (by linarith)
  have key := hs δ (by rw [abs_of_pos hδ])
  rw [ha, mul_zero, zero_add] at key
  have : δ ^ 2 * (b + -b / 2) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- Finitely many positive thresholds have a common positive threshold. -/
theorem exists_common_delta {N : ℕ} {Q : ℕ → ℝ → Prop}
    (h : ∀ i < N, ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ → Q i s) :
    ∃ δ > 0, ∀ i < N, ∀ s : ℝ, |s| ≤ δ → Q i s := by
  induction N with
  | zero => exact ⟨1, one_pos, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    obtain ⟨δ₂, hδ₂, h₂⟩ := h n (Nat.lt_succ_self n)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun i hi s hs ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact h₁ i hi s (hs.trans (min_le_left _ _))
    · subst hi; exact h₂ s (hs.trans (min_le_right _ _))

/-- Splitting a sum over `2N - 1` interleaved indices. -/
theorem sum_range_interleave {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * N - 1), f k =
      ∑ i ∈ Finset.range N, f (2 * i) + ∑ i ∈ Finset.range (N - 1), f (2 * i + 1) := by
  induction N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have h1 : 2 * (n + 1) - 1 = (2 * n - 1) + 1 + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih hn, Finset.sum_range_succ,
        show n + 1 - 1 = (n - 1) + 1 by omega, Finset.sum_range_succ,
        show 2 * n - 1 = 2 * (n - 1) + 1 by omega, show 2 * (n - 1) + 1 + 1 = 2 * n by omega]
      ring

theorem sqrt_le_half_one_add {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ (1 + x) / 2 := by
  have h := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sqrt_nonneg x]

end Elementary

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

theorem speed_chart {p : M} {y : ℝ → E} {v : E} {τ : ℝ} (hz : y τ ∈ (extChartAt I p).target)
    (hy : HasDerivAt y v τ) :
    speed (RiemannianBundle.g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
      ((extChartAt I p).symm ∘ y) τ = Real.sqrt (metricInChart (I := I) p (y τ) v v) := by
  unfold speed
  rw [mfderiv_chart_symm_comp p hz hy]
  have hx : (extChartAt I p).symm (y τ) ∈ domain (I := I) p := by
    simpa only [domain_eq, extChartAt_source] using (extChartAt I p).map_target hz
  have := inner_lift_eq p hx v v
  rw [(extChartAt I p).right_inv hz] at this
  rw [← this]
  rfl

theorem chart_piece {p : M} {y T : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hyJ : ∀ τ ∈ J, y τ ∈ (extChartAt I p).target)
    (hy : ∀ τ ∈ J, HasDerivAt y (T τ) τ) (hT : ContinuousOn T J) :
    (∀ τ ∈ J, ContMDiffAt 𝓘(ℝ) I 1 ((extChartAt I p).symm ∘ y) τ) ∧
    (∀ τ ∈ J, speed (RiemannianBundle.g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
      ((extChartAt I p).symm ∘ y) τ = Real.sqrt (metricInChart (I := I) p (y τ) (T τ) (T τ))) ∧
    ContinuousOn (speed (RiemannianBundle.g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
      ((extChartAt I p).symm ∘ y)) J := by
  have hderiv : EqOn (deriv y) T J := fun τ hτ ↦ (hy τ hτ).deriv
  have hC : ContDiffOn ℝ 1 y J := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨fun τ hτ ↦ (hy τ hτ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_zero.mpr hT).congr hderiv
  have hspeed : ∀ τ ∈ J, speed (RiemannianBundle.g : Bundle.RiemannianMetric
      (TangentSpace I : M → Type _)) ((extChartAt I p).symm ∘ y) τ =
        Real.sqrt (metricInChart (I := I) p (y τ) (T τ) (T τ)) :=
    fun τ hτ ↦ speed_chart (hyJ τ hτ) (hy τ hτ)
  refine ⟨fun τ hτ ↦ ?_, hspeed, ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I p).symm (y τ) :=
      (contMDiffOn_extChartAt_symm (I := I) (n := 1) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (hyJ τ hτ))
    exact h1.comp τ (contMDiffAt_iff_contDiffAt.mpr (hC.contDiffAt (hJ.mem_nhds hτ)))
  · refine ContinuousOn.congr ?_ hspeed
    have hyc : ContinuousOn y J := hC.continuousOn
    have hG : ContinuousOn (fun τ ↦ metricInChart (I := I) p (y τ)) J :=
      (contDiffOn_metricInChart (I := I) p).continuousOn.comp hyc (fun τ hτ ↦ hyJ τ hτ)
    exact ((hG.clm_apply hT).clm_apply hT).sqrt

end Pieces

end Submission.Obl.SphereFlow__Geodesic__myers_length_bound
