import Mathlib

namespace Submission.Obl.k4_scalar_guarded_tangent_preparation

open MeasureTheory Set
open scoped ENNReal

/-- A retained density ceiling controls total retained mass on the part
where the ORIGINAL density is bounded below. The complement is charged
to the original-law lower-tail mass. -/
theorem current_mass_le_original_lower_tail
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ ρ : Measure Ω) (hρ : ρ ≤ μ) (reference : Measure Y)
    (obs : Ω → Y) (hobs : Measurable obs) (g : Y → ℝ≥0∞) (hg : Measurable g)
    (hlaw : μ.map obs = reference.withDensity g) (C L q : ℝ≥0∞)
    (hcap : ρ.map obs ≤ C • reference) (hC : C ≤ q * L) :
    ρ univ ≤ μ {x | g (obs x) < L} + q * μ univ := by
  let high := {y | L ≤ g y}
  have hhigh : MeasurableSet high := measurableSet_le measurable_const hg
  have hmass : (∫⁻ y, g y ∂reference) = μ univ := by
    calc
      _ = (reference.withDensity g) univ := by rw [withDensity_apply _ MeasurableSet.univ]; simp
      _ = (μ.map obs) univ := congrArg (fun ν : Measure Y => ν univ) hlaw.symm
      _ = _ := by rw [Measure.map_apply hobs MeasurableSet.univ, preimage_univ]
  have hmarkov : L * reference high ≤ μ univ := by
    simpa only [hmass] using mul_meas_ge_le_lintegral (μ := reference) hg L
  have hρhigh : ρ (obs ⁻¹' high) ≤ q * μ univ := by
    calc
      _ = (ρ.map obs) high := (Measure.map_apply hobs hhigh).symm
      _ ≤ (C • reference) high := hcap high
      _ = C * reference high := rfl
      _ ≤ (q * L) * reference high := mul_le_mul hC le_rfl bot_le bot_le
      _ = q * (L * reference high) := by ring
      _ ≤ q * μ univ := mul_le_mul le_rfl hmarkov bot_le bot_le
  have hcover : (univ : Set Ω) ⊆ {x | g (obs x) < L} ∪ obs ⁻¹' high := by
    intro x _
    rcases lt_or_ge (g (obs x)) L with hx | hx
    · exact Or.inl hx
    · exact Or.inr hx
  exact ((measure_mono hcover).trans (measure_union_le _ _)).trans
    (add_le_add (hρ _) hρhigh)

/-- The same estimate sums with the original world weights. -/
theorem weighted_current_mass_le_original_lower_tail
    {ι Ω Y : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ ρ : ι → Measure Ω) (hρ : ∀ i, ρ i ≤ μ i) (reference : Measure Y)
    (obs : Ω → Y) (hobs : Measurable obs) (g : ι → Y → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (hlaw : ∀ i, (μ i).map obs = reference.withDensity (g i)) (ω : ι → ℝ≥0∞)
    (C L q : ℝ≥0∞) (hcap : ∀ i, (ρ i).map obs ≤ C • reference) (hC : C ≤ q * L) :
    (∑ i, ω i * ρ i univ) ≤
      (∑ i, ω i * μ i {x | g i (obs x) < L}) + q * ∑ i, ω i * μ i univ := by
  classical
  calc
    _ ≤ ∑ i, ω i * (μ i {x | g i (obs x) < L} + q * μ i univ) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul le_rfl
        (current_mass_le_original_lower_tail (μ i) (ρ i) (hρ i) reference obs hobs (g i) (hg i)
          (hlaw i) C L q (hcap i) hC) bot_le bot_le
    _ = _ := by simp_rw [mul_add]; rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _; ring

end Submission.Obl.k4_scalar_guarded_tangent_preparation
