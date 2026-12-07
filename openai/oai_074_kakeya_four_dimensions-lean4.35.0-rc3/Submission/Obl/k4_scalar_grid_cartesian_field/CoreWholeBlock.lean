import Submission.Obl.k4_scalar_grid_cartesian_field.CorePrior
import Submission.Obl.k4_scalar_grid_cartesian_field.OriginalRows
import Submission.Obl.k4_scalar_grid_cartesian_field.LongRowField

namespace Submission.Obl.k4_scalar_grid_cartesian_field

open Set MeasureTheory MvPolynomial

/-- Pointwise source fits extend to the entire original time block, with an explicit relative mass floor. -/
theorem CorePacket.whole_block_of_source {M : ℕ} (p : CorePacket M)
    (𝒯 : Fin 2 → MvPolynomial (Fin 2) ℝ) (D : ℕ) (hdegree : ∀ e, (𝒯 e).totalDegree ≤ D)
    (S : Set Incidence) (hS : MeasurableSet S) (hSS₀ : S ⊆ p.S₀)
    {α E : ℝ} (hα : 0 < α) (hαone : α ≤ 1) (hE : 0 ≤ E)
    (hmass : ENNReal.ofReal α * p.ρ p.S₀ ≤ p.ρ S)
    (hfit : ∀ x ∈ S, |coreResidual 𝒯 p.h ![p.a, p.y₀] x.1 x.2| ≤ E) :
    ∃ U : Set Incidence, MeasurableSet U ∧ U ⊆ S ∧
      ENNReal.ofReal (α / (2 * p.Λ ^ 2)) * p.ρ p.S₀ ≤ p.ρ U ∧
      ∀ x ∈ U, ∀ t ∈ Icc p.a (p.a + p.h),
        |coreResidual 𝒯 p.h ![p.a, p.y₀] x.1 t| ≤
          (8 * ((D : ℝ) + 2) / (α / (2 * p.Λ ^ 2))) ^ (D + 1) * E := by
  letI := p.finite_ρ
  letI := p.sigma_ν
  letI := p.assigned_prior_finite
  let ν := p.ν.restrict p.A
  let μ := p.ρ.restrict p.S₀
  let m := α * p.h / p.Λ
  let η := α / (2 * p.Λ ^ 2)
  have hΛ : 0 < p.Λ := by linarith [p.hΛ]
  have hh := p.hh
  have hm : 0 < m := by dsimp [m]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hηone : η ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * p.Λ ^ 2)).mpr
    have hpow : 1 ≤ p.Λ ^ 2 := one_le_pow₀ p.hΛ
    nlinarith
  have hν : ν univ = p.ν p.A := Measure.restrict_apply_univ p.A
  have hμS : μ S = p.ρ S := Measure.restrict_eq_self p.ρ hSS₀
  have hcoef₁ : ENNReal.ofReal m = ENNReal.ofReal (α / p.Λ) * ENNReal.ofReal p.h := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ α / p.Λ)]
    congr 1
    dsimp [m]
    ring
  have hcoef₂ : ENNReal.ofReal α = ENNReal.ofReal (α / p.Λ) * ENNReal.ofReal p.Λ := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ α / p.Λ)]
    congr 1
    field_simp
  have hrowmass : ENNReal.ofReal m * ν univ ≤ μ S := by
    rw [hν, hμS, hcoef₁, mul_assoc]
    calc
      _ ≤ ENNReal.ofReal (α / p.Λ) * (ENNReal.ofReal p.Λ * p.ρ p.S₀) :=
        mul_le_mul' le_rfl p.original_mass
      _ = ENNReal.ofReal α * p.ρ p.S₀ := by rw [← mul_assoc, ← hcoef₂]
      _ ≤ _ := hmass
  obtain ⟨U, hU, hUS, hUmass, hrows⟩ := exists_original_long_rows ν μ p.Λ m hΛ hm
    p.assigned_density S hS hrowmass
  have hμU : μ U = p.ρ U := Measure.restrict_eq_self p.ρ (hUS.trans hSS₀)
  have hcoef₃ : ENNReal.ofReal (m / 2) = ENNReal.ofReal η * ENNReal.ofReal (p.Λ * p.h) := by
    rw [← ENNReal.ofReal_mul hη.le]
    congr 1
    dsimp [m, η]
    field_simp <;> ring
  refine ⟨U, hU, hUS, ?_, ?_⟩
  · calc
      _ ≤ ENNReal.ofReal η * (ENNReal.ofReal (p.Λ * p.h) * p.ν p.A) :=
        mul_le_mul' le_rfl p.incidence_capacity
      _ = ENNReal.ofReal (m / 2) * ν univ := by rw [hν, hcoef₃, mul_assoc]
      _ ≤ _ := by simpa only [hμU] using hUmass
  · intro x hx
    have hvolume : ENNReal.ofReal (p.h * η) ≤ volume (Prod.mk x.1 ⁻¹' S) := by
      have heq : m / (2 * p.Λ) = p.h * η := by
        dsimp [m, η]
        field_simp <;> ring
      simpa only [heq] using hrows x hx
    have hrowtime : Prod.mk x.1 ⁻¹' S ⊆ Icc p.a (p.a + p.h) :=
      fun t ht => (p.subset_packet (hSS₀ ht)).2
    exact field_comparison_of_long_row 𝒯 D hdegree x.1.2 p.a p.h p.y₀
      (Prod.mk x.1 ⁻¹' S) p.hh hη hηone hE hrowtime hvolume (fun t ht => hfit (x.1,t) ht)

end Submission.Obl.k4_scalar_grid_cartesian_field
