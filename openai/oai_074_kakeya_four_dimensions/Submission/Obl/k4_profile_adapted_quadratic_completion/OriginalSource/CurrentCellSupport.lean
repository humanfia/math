import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CoarseCellLocalization

/-! Actual current-cell witnesses and finite positive-packet reduction. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

noncomputable section

def originalCoarseCellEvent {W : ℕ} (p : OriginalPath W) (parent : Fin p.C)
    (D : ℕ) (code : Fin 3 → ℤ) (K : ℝ) : Set Incidence :=
  {z | z.1 ∈ p.assigned parent ∧ ‖planarVelocity z.1‖ ≤ K ∧
    ∀ i : Fin 3, ⌊(D : ℝ) * (originalPlankFrame p parent).obsBase (basePoint z) i⌋ = code i}

theorem actual_cell_packet_anchor {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    (parent b : Fin p.C) (D : ℕ) (code : Fin 3 → ℤ) (K : ℝ)
    (μ : Measure Incidence) (hcell : ∀ᵐ z ∂μ, z ∈ originalCoarseCellEvent p parent D code K)
    (hpos : μ (p.counted b) ≠ 0) :
    ∃ z ∈ p.packet b, z.1 ∈ p.assigned parent ∧ ‖planarVelocity z.1‖ ≤ K ∧
      ∀ i : Fin 3, ⌊(D : ℝ) * (originalPlankFrame p parent).obsBase (basePoint z) i⌋ = code i := by
  have hm : μ (p.counted b ∩ originalCoarseCellEvent p parent D code K) = μ (p.counted b) := by
    apply measure_congr
    filter_upwards [hcell] with z hz
    exact propext ⟨And.left, fun hb => ⟨hb, hz⟩⟩
  obtain ⟨z, hzb, hzc⟩ := nonempty_of_measure_ne_zero (hm.trans_ne hpos)
  have hs := hp.counted_support b z hzb
  exact ⟨z, ⟨hs.2.1, hs.2.2.1⟩, hzc⟩

/-- No current-positive packet is assumed. Zero packets are removed from
the literal finite menu without altering its mass-cover inequality. -/
theorem mass_le_sum_positive_packets {W : ℕ} (p : OriginalPath W)
    (μ : Measure Incidence) (Q : Finset (Fin p.C))
    (hcover : ∀ᵐ z ∂μ, ∃ b ∈ Q, z ∈ p.counted b) :
    μ univ ≤ ∑ b ∈ Q.filter (fun b => μ (p.counted b) ≠ 0), μ (p.counted b) := by
  classical
  have hm : μ univ = μ (⋃ b ∈ Q, p.counted b) := by
    apply measure_congr
    filter_upwards [hcover] with z hz
    obtain ⟨b, hb, hzb⟩ := hz
    exact propext (iff_true_intro (mem_iUnion₂.mpr ⟨b, hb, hzb⟩)).symm
  rw [hm]
  apply (measure_biUnion_finset_le Q _).trans_eq
  symm
  exact Finset.sum_filter_ne_zero Q

/-- The same reduction for actual marked packet portions. Overlapping
original packets do not force their core marks to agree. -/
theorem mass_le_sum_positive_parts {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    (μ : Measure X) (parts : ι → Set X) (Q : Finset ι)
    (hcover : ∀ᵐ z ∂μ, ∃ b ∈ Q, z ∈ parts b) :
    μ univ ≤ ∑ b ∈ Q.filter (fun b => μ (parts b) ≠ 0), μ (parts b) := by
  classical
  have hm : μ univ = μ (⋃ b ∈ Q, parts b) := by
    apply measure_congr
    filter_upwards [hcover] with z hz
    obtain ⟨b, hb, hzb⟩ := hz
    exact propext (iff_true_intro (mem_iUnion₂.mpr ⟨b, hb, hzb⟩)).symm
  rw [hm]
  apply (measure_biUnion_finset_le Q _).trans_eq
  symm
  exact Finset.sum_filter_ne_zero Q

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
