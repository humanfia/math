import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Slice
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Calculus
set_option linter.unusedVariables false

/-!
# Nonnegativity of the covariant Hessian at a spatial minimum

The accepted chart formula from `unique_on_overlap` expresses each corrected
second derivative as a second derivative along a chart line plus a first
order term. At a minimum, these are nonnegative and zero, respectively.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

namespace Submission.Obl.SphereFlow__ScalarEvolution__hessian_trace_minimum

/-- The second derivative is nonnegative at a local minimum. -/
lemma second_deriv_nonneg {F : ℝ → ℝ} {a : ℝ}
    (hmin : IsLocalMin F a) (hc : ContinuousAt F a) :
    0 ≤ deriv (deriv F) a := by
  have h := deriv_deriv_nonpos_of_isLocalMax hmin.neg hc.neg
  simpa only [deriv.fun_neg', deriv.fun_neg, neg_nonpos] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

/-- Every corrected second directional derivative is nonnegative at a minimum;
the correction vector can be arbitrary because first derivatives vanish. -/
lemma corrected_second_nonneg {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (hmin : ∀ y : M, f x ≤ f y)
    {X : (y : M) → TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y => Bundle.TotalSpace.mk' E y (X y)))
    (u : TangentSpace I x) :
    0 ≤ mvfderiv I (fun y => mvfderiv I f y (X y)) x (X x) - mvfderiv I f x u := by
  have hline_min (v : E) : IsLocalMin (fun r : ℝ => f (chartLine I x v r)) 0 := by
    apply Filter.Eventually.of_forall
    intro r
    simpa only [chartLine_zero] using hmin (chartLine I x v r)
  have hline_cont (v : E) : ContinuousAt (fun r : ℝ => f (chartLine I x v r)) 0 := by
    have hchart := (contDiffOn_comp_extChartAt_symm x hf).contDiffAt
      (extChartAt_target_mem_nhds x)
    exact (hasDerivAt_comp_line (v := v) (r := 0)
      (g := f ∘ (extChartAt I x).symm)
      (by simpa using hchart.differentiableAt (by simp))).continuousAt
  obtain ⟨w, hw⟩ := hessian_chart x hX u
  rw [hw f hf, (hline_min w).deriv_eq_zero, add_zero]
  exact second_deriv_nonneg (hline_min (X x)) (hline_cont (X x))

end Submission.Obl.SphereFlow__ScalarEvolution__hessian_trace_minimum

theorem Submission.SphereFlow.ScalarEvolution.hessian_trace_minimum : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] (T : ℝ) (R : ℝ → M → ℝ), ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => R p.1 p.2) (Set.Ico (0 : ℝ) T ×ˢ Set.univ) → ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, (∀ y : M, R t x ≤ R t y) → ∀ (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (m : ℕ) (e : Fin m → (x : M) → TangentSpace I x), (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → 0 ≤ ∑ i, (mvfderiv I (fun y : M => mvfderiv I (R t) y (e i y)) x (e i x) - mvfderiv I (R t) x (D (e i) x (e i x))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ T R hR t ht x hmin D m e he
  have hRopen : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞)
      (fun p : ℝ × M => R p.1 p.2) {p | p.1 ∈ Set.Ioo (0 : ℝ) T} := by
    apply hR.mono
    intro p hp
    exact ⟨⟨hp.1.le, hp.2⟩, Set.mem_univ _⟩
  have hslice := contMDiff_slice isOpen_Ioo hRopen ht
  apply Finset.sum_nonneg
  intro i _
  exact Submission.Obl.SphereFlow__ScalarEvolution__hessian_trace_minimum.corrected_second_nonneg
    hslice x hmin (he i) (D (e i) x (e i x))
