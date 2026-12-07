import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.CompactSmooth
import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.Extension

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-- Smooth scalar cutoffs compactly supported in U. -/
structure TestOn (U : Set R2) (χ : R2 → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  compact : HasCompactSupport χ
  subset : tsupport χ ⊆ U

theorem TestOn.partial {U : Set R2} {χ : R2 → ℝ} (hχ : TestOn U χ) (i : Fin 2) :
    TestOn U (pderiv i χ) :=
  ⟨pderiv_smooth hχ.smooth i, pderiv_support hχ.compact i,
    (tsupport_fderiv_apply_subset ℝ (eb i)).trans hχ.subset⟩

theorem TestOn.mul_left {U : Set R2} {χ a : R2 → ℝ} (hχ : TestOn U χ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) : TestOn U (fun x => a x * χ x) :=
  ⟨ha.mul hχ.smooth, hχ.compact.mul_left, tsupport_mul_subset_right.trans hχ.subset⟩

theorem TestOn.mul_right {U : Set R2} {χ a : R2 → ℝ} (hχ : TestOn U χ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) : TestOn U (fun x => χ x * a x) :=
  ⟨hχ.smooth.mul ha, hχ.compact.mul_right, tsupport_mul_subset_left.trans hχ.subset⟩

theorem TestOn.integrable_mul {U : Set R2} {χ f : R2 → ℝ} (hχ : TestOn U χ)
    (hf : LocallyIntegrableOn f U volume) : Integrable (fun x => f x * χ x) :=
  integrable_mul_test hf hχ.smooth.continuous hχ.compact hχ.subset

/-- Sobolev regularity tested with every compact cutoff in an open domain. -/
def LocalSobolev (n : ℕ) (U : Set R2) (f : R2 → ℝ) : Prop :=
  ∀ χ : R2 → ℝ, TestOn U χ → CompactSobolev n (fun x => χ x * f x)

theorem LocalSobolev.mono {n m : ℕ} {U : Set R2} {f : R2 → ℝ}
    (h : LocalSobolev n U f) (hmn : m ≤ n) : LocalSobolev m U f :=
  fun χ hχ => (h χ hχ).mono hmn

theorem localSobolev_zero {U : Set R2} {f : R2 → ℝ}
    (hf : ∀ K : Set R2, IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K)) :
    LocalSobolev 0 U f := by
  intro χ hχ
  refine ⟨?_, hχ.compact.mul_right⟩
  apply memLp_of_restrict_of_support_subset (isClosed_tsupport χ).measurableSet
    ((hχ.smooth.continuous.memLp_top_of_hasCompactSupport hχ.compact
      (volume.restrict (tsupport χ))).mul (hf _ hχ.compact hχ.subset))
  exact (Function.support_mul_subset_left χ f).trans (subset_tsupport χ)

def HasWeakPartialOn (U : Set R2) (f g : R2 → ℝ) (i : Fin 2) : Prop :=
  ∀ ψ : R2 → ℝ, TestOn U ψ → ∫ x, f x * pderiv i ψ x = -∫ x, g x * ψ x

/-- The local weak derivative has the usual cutoff product rule. -/
theorem HasWeakPartialOn.cutoff {U : Set R2} {f g χ : R2 → ℝ} {i : Fin 2}
    (h : HasWeakPartialOn U f g i)
    (hf : LocallyIntegrableOn f U volume) (hg : LocallyIntegrableOn g U volume)
    (hχ : TestOn U χ) :
    HasWeakPartial (fun x => χ x * f x)
      (fun x => pderiv i χ x * f x + χ x * g x) i := by
  intro ψ hψ hψc
  have h₁ := (hχ.mul_right (pderiv_smooth hψ i)).integrable_mul hf
  have h₂ := ((hχ.partial i).mul_right hψ).integrable_mul hf
  have h₃ := (hχ.mul_right hψ).integrable_mul hg
  have hh := h _ (hχ.mul_right hψ)
  simp_rw [pderiv_mul hχ.smooth hψ i, mul_add] at hh
  rw [integral_add h₂ h₁] at hh
  have hleft : (fun x => χ x * f x * pderiv i ψ x) =
      (fun x => f x * (χ x * pderiv i ψ x)) := by funext x; ring
  have hright : (fun x => (pderiv i χ x * f x + χ x * g x) * ψ x) =
      (fun x => f x * (pderiv i χ x * ψ x) + g x * (χ x * ψ x)) := by funext x; ring
  rw [hleft, hright, integral_add h₂ h₃]
  linarith only [hh]

noncomputable def cutoffGradient (χ : R2 → ℝ) (u : R2 → ℝ) (G : Fin 2 → R2 → ℝ)
    (j : Fin 2) : R2 → ℝ := fun x => pderiv j χ x * u x + χ x * G j x

theorem cutoffGradient_sobolev {n : ℕ} {U : Set R2} {u χ : R2 → ℝ} {G : Fin 2 → R2 → ℝ}
    (hu : LocalSobolev n U u) (hG : ∀ j, LocalSobolev n U (G j)) (hχ : TestOn U χ) (j : Fin 2) :
    CompactSobolev n (cutoffGradient χ u G j) :=
  (hu _ (hχ.partial j)).add (hG j χ hχ)

theorem localSobolev_smooth {U : Set R2} (hU : IsOpen U) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (n : ℕ) : LocalSobolev n U f := by
  intro χ hχ
  exact CompactSobolev.smooth (contDiff_cutoff_smul hU hf hχ.smooth hχ.subset)
    hχ.compact.mul_right n

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
