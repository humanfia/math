import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.LocalSobolev

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

def WeakEllipticOn (U : Set R2) (a : Fin 2 → Fin 2 → R2 → ℝ)
    (G : Fin 2 → R2 → ℝ) (F : R2 → ℝ) : Prop :=
  ∀ ψ : R2 → ℝ, TestOn U ψ →
    (∑ i, ∑ j, ∫ x, a i j x * G j x * pderiv i ψ x) = -∫ x, F x * ψ x

noncomputable def cutoffSource (a : Fin 2 → Fin 2 → R2 → ℝ) (χ u : R2 → ℝ)
    (G : Fin 2 → R2 → ℝ) (F : R2 → ℝ) : R2 → ℝ := fun x =>
  χ x * F x + ∑ i, ∑ j,
    ((a i j x * pderiv i χ x) * G j x + (a i j x * pderiv j χ x) * G i x +
      pderiv i (fun y => a i j y * pderiv j χ y) x * u x)

theorem cutoffSource_sobolev {n : ℕ} {U : Set R2} {a : Fin 2 → Fin 2 → R2 → ℝ}
    {χ u F : R2 → ℝ} {G : Fin 2 → R2 → ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j)) (hχ : TestOn U χ)
    (hu : LocalSobolev n U u) (hG : ∀ j, LocalSobolev n U (G j))
    (hF : LocalSobolev n U F) : CompactSobolev n (cutoffSource a χ u G F) :=
  (hF χ hχ).add (CompactSobolev.sum Finset.univ fun i _ => CompactSobolev.sum Finset.univ fun j _ =>
    ((hG j _ ((hχ.partial i).mul_left (ha i j))).add
      (hG i _ ((hχ.partial j).mul_left (ha i j)))).add
      (hu _ (((hχ.partial j).mul_left (ha i j)).partial i)))

theorem TestOn.integrable_mul_test {U : Set R2} {χ f ψ : R2 → ℝ}
    (hχ : TestOn U χ) (hf : LocallyIntegrableOn f U volume)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : Integrable (fun x => χ x * f x * ψ x) := by
  convert (hχ.mul_right hψ).integrable_mul hf using 1
  funext x
  ring

/-- The compact cutoff equation has an L2 source built only from u and its
first derivatives. This identity applies at every Sobolev order. -/
theorem WeakEllipticOn.cutoff {U : Set R2} {a : Fin 2 → Fin 2 → R2 → ℝ}
    {χ u F : R2 → ℝ} {G : Fin 2 → R2 → ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (h : WeakEllipticOn U a G F) (hgrad : ∀ j, HasWeakPartialOn U u (G j) j)
    (hu : LocallyIntegrableOn u U volume) (hG : ∀ j, LocallyIntegrableOn (G j) U volume)
    (hF : LocallyIntegrableOn F U volume) (hχ : TestOn U χ) :
    WeakElliptic a (cutoffGradient χ u G) (cutoffSource a χ u G F) := by
  intro ψ hψ hψc
  let Q : Fin 2 → Fin 2 → R2 → ℝ := fun i j x =>
    ((a i j x * pderiv i χ x) * G j x + (a i j x * pderiv j χ x) * G i x +
      pderiv i (fun y => a i j y * pderiv j χ y) x * u x)
  have hQI (i j : Fin 2) : Integrable (fun x => Q i j x * ψ x) := by
    have h₁ := ((hχ.partial i).mul_left (ha i j)).integrable_mul_test (hG j) hψ
    have h₂ := ((hχ.partial j).mul_left (ha i j)).integrable_mul_test (hG i) hψ
    have h₃ := (((hχ.partial j).mul_left (ha i j)).partial i).integrable_mul_test hu hψ
    convert (h₁.add h₂).add h₃ using 1
    funext x
    dsimp [Q]
    ring
  have hterm (i j : Fin 2) :
      (∫ x, a i j x * cutoffGradient χ u G j x * pderiv i ψ x) =
        (∫ x, a i j x * G j x * pderiv i (fun y => χ y * ψ y) x) -
          ∫ x, Q i j x * ψ x := by
    let α : R2 → ℝ := fun x => a i j x * pderiv i χ x
    let β : R2 → ℝ := fun x => a i j x * pderiv j χ x
    let γ := pderiv i β
    let b : R2 → ℝ := fun x => a i j x * χ x
    have hα : TestOn U α := (hχ.partial i).mul_left (ha i j)
    have hβ : TestOn U β := (hχ.partial j).mul_left (ha i j)
    have hγ : TestOn U γ := hβ.partial i
    have hb : TestOn U b := hχ.mul_left (ha i j)
    have hI₁ := hα.integrable_mul_test (hG j) hψ
    have hI₂ := hβ.integrable_mul_test (hG i) hψ
    have hI₃ := hγ.integrable_mul_test hu hψ
    have hI₄ := hβ.integrable_mul_test hu (pderiv_smooth hψ i)
    have hI₅ := hb.integrable_mul_test (hG j) (pderiv_smooth hψ i)
    have hI₁₂ : Integrable (fun x => α x * G j x * ψ x + β x * G i x * ψ x) := hI₁.add hI₂
    have hweak := hgrad i _ (hβ.mul_right hψ)
    have heqw : (fun x => u x * pderiv i (fun y => β y * ψ y) x) =
        fun x => γ x * u x * ψ x + β x * u x * pderiv i ψ x := by
      funext x
      rw [pderiv_mul hβ.smooth hψ i]
      dsimp [γ]
      ring
    have heqr : (fun x => G i x * (β x * ψ x)) = fun x => β x * G i x * ψ x := by
      funext x; ring
    rw [heqw, heqr, integral_add hI₃ hI₄] at hweak
    have heq₁ : (fun x => a i j x * cutoffGradient χ u G j x * pderiv i ψ x) =
        fun x => β x * u x * pderiv i ψ x + b x * G j x * pderiv i ψ x := by
      funext x; dsimp [cutoffGradient, β, b]; ring
    have heq₂ : (fun x => a i j x * G j x * pderiv i (fun y => χ y * ψ y) x) =
        fun x => α x * G j x * ψ x + b x * G j x * pderiv i ψ x := by
      funext x
      rw [pderiv_mul hχ.smooth hψ i]
      dsimp [α, b]
      ring
    have heq₃ : (fun x => Q i j x * ψ x) =
        fun x => (α x * G j x * ψ x + β x * G i x * ψ x) + γ x * u x * ψ x := by
      funext x; dsimp [Q, α, β, γ]; ring
    rw [heq₁, heq₂, heq₃, integral_add hI₄ hI₅, integral_add hI₁ hI₅,
      integral_add hI₁₂ hI₃, integral_add hI₁ hI₂]
    linarith only [hweak]
  have hbase := h _ (hχ.mul_right hψ)
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [hbase]
  have hFI := hχ.integrable_mul_test hF hψ
  have hsumI : Integrable (fun x => (∑ i, ∑ j, Q i j x) * ψ x) := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hQI i j))
  change -(∫ x, F x * (χ x * ψ x)) - (∑ i, ∑ j, ∫ x, Q i j x * ψ x) =
    -(∫ x, (χ x * F x + ∑ i, ∑ j, Q i j x) * ψ x)
  simp only [add_mul]
  rw [integral_add hFI hsumI]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hQI i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hQI _ j)]
  have heq : (fun x => F x * (χ x * ψ x)) = fun x => χ x * F x * ψ x := by funext x; ring
  rw [heq]
  ring

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
