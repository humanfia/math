import Submission.Obl.Root.WeakL2Derivative

/-! Weak convergence of finite differences against arbitrary L2 tests. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakL2Derivative

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

lemma inner_Lp_toLp {μ : Measure E} (f : Lp ℝ 2 μ) {z : E → ℝ}
    (hz : MemLp z 2 μ) :
    inner ℝ f (hz.toLp z) = ∫ x, f x*z x ∂μ := by
  simpa only [Lp.toLp_coeFn] using inner_toLp (Lp.memLp f) hz

/-- Compact smooth tests separate scalar L2 equivalence classes. -/
theorem eq_of_compact_test_pairings {μ : Measure E} [IsLocallyFiniteMeasure μ]
    (f g : Lp ℝ 2 μ)
    (h : ∀ z : E → ℝ, ContDiff ℝ 1 z → HasCompactSupport z →
      (∫ x, f x*z x ∂μ) = ∫ x, g x*z x ∂μ) : f = g := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp f).locallyIntegrable (by norm_num))
    ((Lp.memLp g).locallyIntegrable (by norm_num))
  intro z hz hzK
  simpa only [smul_eq_mul,mul_comm] using h z (hz.of_le (by norm_num)) hzK

/-- Uniform L2 bounds upgrade convergence on compact C1 tests to convergence
against every L2 test. No pointwise convergence is required. -/
theorem pairing_tendsto_of_compact_tests {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {κ : Type*} {l : Filter κ} {u : κ → E → ℝ} {g : E → ℝ}
    (hu : ∀ n, MemLp (u n) 2 μ) (hg : MemLp g 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, (∫ x, (u n x)^2 ∂μ) ≤ C)
    (hlim : ∀ z : E → ℝ, ContDiff ℝ 1 z → HasCompactSupport z →
      Tendsto (fun n => ∫ x, u n x*z x ∂μ) l (𝓝 (∫ x, g x*z x ∂μ)))
    {y : E → ℝ} (hy : MemLp y 2 μ) :
    Tendsto (fun n => ∫ x, u n x*y x ∂μ) l (𝓝 (∫ x, g x*y x ∂μ)) := by
  let U (n : κ) : Lp ℝ 2 μ := (hu n).toLp (u n)
  let G : Lp ℝ 2 μ := hg.toLp g
  let T := {z : E → ℝ // ContDiff ℝ 1 z ∧ HasCompactSupport z}
  have hz (z : T) : MemLp z.1 2 μ := z.2.1.continuous.memLp_of_hasCompactSupport z.2.2
  let Z (z : T) : Lp ℝ 2 μ := (hz z).toLp z.1
  have hU : ∀ᶠ n in l, ‖U n‖ ≤ Real.sqrt C := Eventually.of_forall fun n => by
    apply (Real.le_sqrt (norm_nonneg _) hC).mpr
    rw [norm_toLp_sq (hu n)]
    exact hbound n
  have hsep : ∀ a b : Lp ℝ 2 μ,
      (∀ z : T, inner ℝ a (Z z) = inner ℝ b (Z z)) → a = b := by
    intro a b hab
    apply eq_of_compact_test_pairings
    intro z hzs hzK
    simpa only [Z,inner_Lp_toLp] using hab (⟨z,hzs,hzK⟩ : T)
  have ht (z : T) : Tendsto (fun n => inner ℝ (U n) (Z z)) l
      (𝓝 (inner ℝ G (Z z))) := by
    simpa only [U,G,Z,inner_toLp] using hlim z.1 z.2.1 z.2.2
  have hh := WeakHilbertLimit.tendsto_inner_of_separating_tests hU hsep ht (hy.toLp y)
  simpa only [U,G,inner_toLp] using hh

/-- Difference quotients converge weakly in Gaussian L2 to any weak derivative,
provided their L2 norms are uniformly bounded. -/
theorem difference_pairing_tendsto {f g : E → ℝ}
    (hf : LocallyIntegrable f volume) (hg : MemLp g 2 γ) (v : E)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ t : ℝ, t ≠ 0 → MemLp (fun x => (f (x+t • v)-f x)/t) 2 γ)
    (hbound : ∀ t : ℝ, t ≠ 0 → (∫ x, ((f (x+t • v)-f x)/t)^2 ∂γ) ≤ C)
    (hweak : ∀ z : E → ℝ, ContDiff ℝ 1 z → HasCompactSupport z →
      (∫ x, g x*z x ∂γ) = ∫ x, f x*(inner ℝ x v*z x-fderiv ℝ z x v) ∂γ)
    {y : E → ℝ} (hy : MemLp y 2 γ) :
    Tendsto (fun t : ℝ => ∫ x, ((f (x+t • v)-f x)/t)*y x ∂γ)
      (𝓝[≠] 0) (𝓝 (∫ x, g x*y x ∂γ)) := by
  apply pairing_tendsto_of_compact_tests (g := g) (C := C) _ hg hC _ _ hy
  · intro t
    by_cases ht : t = 0
    · simpa [ht] using (memLp_zero : MemLp (0 : E → ℝ) 2 γ)
    · exact hL t ht
  · intro t
    by_cases ht : t = 0
    · simpa [ht] using hC
    · exact hbound t ht
  · intro z hz hzK
    rw [hweak z hz hzK]
    exact DifferenceTest.gaussian_pairing_tendsto hf hz hzK v

end Submission.Obl.Root.WeakL2Derivative
