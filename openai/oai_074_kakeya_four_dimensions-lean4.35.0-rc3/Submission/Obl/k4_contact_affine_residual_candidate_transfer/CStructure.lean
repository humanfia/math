import Submission.Obl.k4_contact_time_rate_rigidity.Geometry
import Submission.Obl.k4_contact_time_rate_rigidity.Palette

/-!
# Horizontal row structure of an original true label

Under the approximate contact equation, two actual witnesses of one original
true label with separated major velocities locate the pivot `c 4` of its
velocity row at the midpoint of the label's block, and then the constant
`c 3` at `-(c 0 + mid * c 1)`. These are the two quantities that the horizontal
model requires to be at most a subpower times the block length.

The witnesses come from the label's original mass floor and its original
palette numerator (`label_witnesses` of the accepted o240).
-/

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open MeasureTheory Set
open scoped ENNReal

/-- The pivot and constant of the velocity row of one original label. -/
theorem label_row_pivot {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (μ : Measure (α × ℝ)) (b : α → Fin 6 → ℝ)
    (A B : Set α) (I : Set ℝ) (c : Fin 5 → ℝ) (mid : ℝ)
    {K q g e δ η : ℝ} (hK : 1 ≤ K) (hq : 0 < q) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hmid : mid ∈ I) (hsub : B ⊆ A)
    (hrow₁ : ∀ l ∈ A, ∀ t ∈ I, |b l 0 + t * b l 3 - c 0 - t * c 1| ≤ K * q)
    (hrow₃ : ∀ l ∈ A, |b l 4 - c 3 - c 4 * b l 3| ≤ K * g)
    (hcontact : ∀ᵐ p ∂μ, |b p.1 4 + b p.1 0| ≤ e)
    (hbound : ∀ᵐ p ∂μ, |b p.1 3| ≤ K)
    (hpos : ν A ≠ 0) (hfin : ν A ≠ ⊤)
    (hmass : ENNReal.ofReal (q / K) * ν A ≤ μ (B ×ˢ I))
    (hcap : ∀ a : ℤ, μ {p | p.1 ∈ B ∧ p.2 ∈ I ∧ ⌊b p.1 3 / δ⌋ = a} ≤
      ENNReal.ofReal (K * q) * ν A * ENNReal.ofReal (K * η))
    (hsmall : 6 * K ^ 3 * η < 1) :
    |c 4 - mid| ≤ (2 * K * q + 2 * K * g + 2 * e) / δ ∧
      |c 3 + c 0 + mid * c 1| ≤
        e + K * g + K * q + K * ((2 * K * q + 2 * K * g + 2 * e) / δ) := by
  have hG : ∀ᵐ p ∂μ, p ∈ {p : α × ℝ | |b p.1 4 + b p.1 0| ≤ e ∧ |b p.1 3| ≤ K} := by
    filter_upwards [hcontact, hbound] with p h₁ h₂ using ⟨h₁, h₂⟩
  obtain ⟨p₀, p₁, hp₀, hp₁, hsep⟩ :=
    Submission.Obl.k4_contact_time_rate_rigidity.label_witnesses μ (B ×ˢ I)
      {p : α × ℝ | |b p.1 4 + b p.1 0| ≤ e ∧ |b p.1 3| ≤ K}
      (fun p => b p.1 3) hK hq hδ hη (ν A) hpos hfin hmass
      (by simpa only [mem_prod, and_assoc] using hcap) hsmall hG
  have ha₀ : p₀.1 ∈ A := hsub hp₀.1.1
  have ha₁ : p₁.1 ∈ A := hsub hp₁.1.1
  have hz (l : α) (hl : l ∈ A) :
      |b l 0 + mid * b l 3 - (c 0 + mid * c 1)| ≤ K * q := by
    have h := hrow₁ l hl mid hmid
    rwa [show b l 0 + mid * b l 3 - c 0 - mid * c 1 =
      b l 0 + mid * b l 3 - (c 0 + mid * c 1) by ring] at h
  have hpivot : |mid - c 4| ≤ (2 * K * q + 2 * K * g + 2 * e) / δ :=
    Submission.Obl.k4_contact_time_rate_rigidity.pivot_bound hδ hsep.le
      hp₀.2.1 hp₁.2.1 (hrow₃ _ ha₀) (hrow₃ _ ha₁) (hz _ ha₀) (hz _ ha₁)
  refine ⟨by rwa [abs_sub_comm] at hpivot, ?_⟩
  -- The constant of the row, from the witness `p₀`.
  set l := p₀.1
  have hc₀ : |b l 0 + c 3 + c 4 * b l 3| ≤ e + K * g := by
    calc
      _ = |(b l 4 + b l 0) - (b l 4 - c 3 - c 4 * b l 3)| := by congr 1; ring
      _ ≤ |b l 4 + b l 0| + |b l 4 - c 3 - c 4 * b l 3| := abs_sub _ _
      _ ≤ _ := add_le_add hp₀.2.1 (hrow₃ _ ha₀)
  have hv : |b l 3| ≤ K := hp₀.2.2
  calc
    |c 3 + c 0 + mid * c 1| =
        |(b l 0 + c 3 + c 4 * b l 3) - (b l 0 + mid * b l 3 - (c 0 + mid * c 1)) +
          (mid - c 4) * b l 3| := by congr 1; ring
    _ ≤ |b l 0 + c 3 + c 4 * b l 3| + |b l 0 + mid * b l 3 - (c 0 + mid * c 1)| +
          |mid - c 4| * |b l 3| := by
      rw [← abs_mul]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (e + K * g) + K * q + ((2 * K * q + 2 * K * g + 2 * e) / δ) * K :=
      add_le_add (add_le_add hc₀ (hz _ ha₀))
        (mul_le_mul hpivot hv (abs_nonneg _) ((abs_nonneg _).trans hpivot))
    _ = _ := by ring

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
