import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.TraceTransfer

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter Set MeasureTheory
open scoped Topology ENNReal

theorem integrableOn_rate_component_error
    {a : (ℝ × ℝ) → ℝ} (ha : Measurable a) (hb : ∀ q, |a q| ≤ 1)
    (A : ℝ) {E : Set (ℝ × ℝ)} (hE : volume E < ∞) :
    IntegrableOn (fun q => |a q - A|) E := by
  simpa only [one_smul, zero_add] using
    TraceTransfer.integrableOn_error ha hb (0 : ℝ × ℝ) 1 A hE

theorem integrableOn_time_error
    {S : ℝ → ℝ} {K : NNReal} (hS : LipschitzWith K S) (u : ℝ)
    {E : Set (ℝ × ℝ)} (hE : volume E < ∞) :
    IntegrableOn (fun q => |deriv S q.2 - deriv S u|) E := by
  have hb (q : ℝ × ℝ) : |deriv S q.2| ≤ K := by
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := q.2) hS
  simpa only [one_smul, zero_add, Function.comp_def] using
    TraceTransfer.integrableOn_error ((measurable_deriv S).comp measurable_snd) hb
      (0 : ℝ × ℝ) 1 (deriv S u) hE

theorem integrableOn_traceError
    (c : Fin 4 → ℝ) (p : ℝ) {a : Fin 4 → (ℝ × ℝ) → ℝ}
    (ha : ∀ j, Measurable (a j)) (hb : ∀ j q, |a j q| ≤ 1)
    (A : Fin 4 → ℝ) {S : ℝ → ℝ} {K : NNReal} (hS : LipschitzWith K S) (u : ℝ)
    {E : Set (ℝ × ℝ)} (hE : volume E < ∞) :
    IntegrableOn (traceError c p a A S u) E := by
  have hai (j : Fin 4) :
      IntegrableOn (fun q => if c j ≠ p then |a j q - A j| else 0) E := by
    by_cases hj : c j ≠ p
    · simpa only [ite_eq_left hj] using integrableOn_rate_component_error (ha j) (hb j) (A j) hE
    · simpa only [ite_eq_right hj] using (integrableOn_zero : IntegrableOn (fun _ : ℝ × ℝ => (0 : ℝ)) E)
  exact (integrable_finsetSum _ (fun j _ => hai j)).add (integrableOn_time_error hS u hE)

/-- All four transverse trace errors and the time-rate error can be combined
on the same shrinking tangent-side regions. -/
theorem traceError_normalized_tendsto
    (c : Fin 4 → ℝ) (p : ℝ) {a : Fin 4 → (ℝ × ℝ) → ℝ}
    (ha : ∀ j, Measurable (a j)) (hb : ∀ j q, |a j q| ≤ 1)
    (A : Fin 4 → ℝ) {S : ℝ → ℝ} {K : NNReal} (hS : LipschitzWith K S)
    {i u : ℝ} {k : Fin 2}
    (ht : ∀ j, c j ≠ p → HalfTrace (a j) i u p (A j) k)
    (htime : HasTimeMeanTrace (deriv S) u)
    {E : ℝ → Set (ℝ × ℝ)} {R : ℝ} (hR : 0 < R)
    (hfinite : ∀ᶠ h in 𝓝[>] (0 : ℝ), volume (E h) < ∞)
    (hE : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ q ∈ E h,
      ‖q - (i, u)‖ < R * h ∧
        (if k = 0 then (q - (i, u)).1 + p * (q - (i, u)).2 < 0
         else 0 < (q - (i, u)).1 + p * (q - (i, u)).2)) :
    Tendsto (fun h : ℝ => (∫ q in E h, traceError c p a A S u q) / h ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let ea (j : Fin 4) (h : ℝ) :=
    if c j ≠ p then (∫ q in E h, |a j q - A j|) / h ^ 2 else 0
  have hlimj (j : Fin 4) : Tendsto (ea j) (𝓝[>] 0) (𝓝 0) := by
    by_cases hj : c j ≠ p
    · simpa only [ea, ite_eq_left hj] using
        TraceTransfer.halfTrace_on_shrinking_sets (ht j hj) (ha j) (hb j) hR hE
    · simp only [ea, ite_eq_right hj]
      exact tendsto_const_nhds
  have hlimtime := TraceTransfer.timeMeanTrace_on_shrinking_sets htime (measurable_deriv S)
    (fun v => by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := v) hS)
    hR (hE.mono fun h hh q hq => (hh q hq).1)
  have hlim : Tendsto
      (fun h : ℝ => (∑ j, ea j h) + (∫ q in E h, |deriv S q.2 - deriv S u|) / h ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero, zero_add] using
      (tendsto_finsetSum Finset.univ (fun j _ => hlimj j)).add hlimtime
  apply hlim.congr'
  filter_upwards [hfinite] with h hh
  have hai (j : Fin 4) :
      IntegrableOn (fun q => if c j ≠ p then |a j q - A j| else 0) (E h) := by
    by_cases hj : c j ≠ p
    · simpa only [ite_eq_left hj] using integrableOn_rate_component_error (ha j) (hb j) (A j) hh
    · simpa only [ite_eq_right hj] using (integrableOn_zero : IntegrableOn (fun _ : ℝ × ℝ => (0 : ℝ)) (E h))
  unfold traceError
  rw [integral_add (integrable_finsetSum _ (fun j _ => hai j)) (integrableOn_time_error hS u hh),
    integral_finsetSum _ (fun j _ => hai j), add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : c j ≠ p <;> simp [ea, hj]

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
