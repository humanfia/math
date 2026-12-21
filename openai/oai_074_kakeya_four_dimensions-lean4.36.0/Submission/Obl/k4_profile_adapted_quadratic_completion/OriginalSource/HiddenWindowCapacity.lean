import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.HiddenWindowCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ReferenceGeometry
import Submission.Lib.K4OriginalReferenceCapacity.SoundBounds

/-!
Count touching original packet references by their integrated saturation floors.
The essential common-window geometry remains an explicit premise on the SAME
retained source. No simultaneous occupancy of different bins at a base point is
inferred from average saturation.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- Original packet reference floors, disjointness and a genuine common
coarse hidden window bound their TOTAL reference mass. Branch and other source
cuts must already satisfy these floors; their preservation is not assumed. -/
theorem actual_reference_hidden_window_capacity {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k)) (p : OriginalPath (d.W k))
    {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ d.L) (τ : ℝ)
    (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (Q : Finset (Fin p.C)) (events : Fin p.C → Set Incidence)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hdisj : (↑Q : Set (Fin p.C)).PairwiseDisjoint events)
    (θ : ENNReal)
    (hfloor : ∀ b ∈ Q, θ * originalReference p (d.ω k) (d.ν k) b ≤ ρ (events b))
    (center : Base → ℝ) (hcenter : Measurable center)
    (region : Set Base) (hregion : MeasurableSet region)
    (hgood : ∀ᵐ z ∂ρ.restrict (⋃ b ∈ Q, events b),
      (observation (d.B k w) (delta (d.N k) r) z).1 ∈ region ∧
      |d.B k w * point z.1 z.2 3 -
        center (observation (d.B k w) (delta (d.N k) r) z).1| ≤ delta (d.N k) r ∧
      d.g k w r (observation (d.B k w) (delta (d.N k) r) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f r + τ))) :
    θ * (∑ b ∈ Q, originalReference p (d.ω k) (d.ν k) b) ≤
      (ENNReal.ofReal (d.ω k w) * ENNReal.ofReal (d.N k ^ (-d.f r + τ))) *
        3 * volume region := by
  have hcapacity := Submission.Lib.K4OriginalReferenceCapacity.sound_finite_reference_capacity
    ρ events Q (originalReference p (d.ω k) (d.ν k)) θ hevents hdisj hfloor
    (⋃ b ∈ Q, events b) (fun b hb z hz => mem_iUnion₂.mpr ⟨b, hb, hz⟩)
  have hmass := actual_original_hidden_window_mass_cap hd k w hr hrL τ
    (ρ.restrict (⋃ b ∈ Q, events b)) (Measure.restrict_le_self.trans hρ)
    center hcenter region hregion hgood
  rw [Measure.restrict_apply_univ] at hmass
  exact hcapacity.trans hmass

/-- The frozen original chart floors convert the preceding capacity into
a geometric volume count. The absolute profile offset and the complete old
line priors are kept, so no selected-class denominator is introduced. -/
theorem actual_geometric_hidden_window_capacity {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k))
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σ)
    {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ d.L) (τ : ℝ)
    (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (Q : Finset (Fin p.C)) (events : Fin p.C → Set Incidence)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hdisj : (↑Q : Set (Fin p.C)).PairwiseDisjoint events)
    (θ : ENNReal)
    (hfloor : ∀ b ∈ Q, θ * originalReference p (d.ω k) (d.ν k) b ≤ ρ (events b))
    (center : Base → ℝ) (hcenter : Measurable center)
    (region : Set Base) (hregion : MeasurableSet region)
    (hgood : ∀ᵐ z ∂ρ.restrict (⋃ b ∈ Q, events b),
      (observation (d.B k w) (delta (d.N k) r) z).1 ∈ region ∧
      |d.B k w * point z.1 z.2 3 -
        center (observation (d.B k w) (delta (d.N k) r) z).1| ≤ delta (d.N k) r ∧
      d.g k w r (observation (d.B k w) (delta (d.N k) r) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f r + τ))) :
    θ * (∑ b ∈ Q,
      ENNReal.ofReal (d.ω k (p.world b)) *
      ENNReal.ofReal (d.N k ^ (-d.f (p.r (p.lev b)))) *
      ENNReal.ofReal (((2 : ℝ) ^ p.T (p.lev b))⁻¹ * |(p.frame b).det|)) ≤
      ENNReal.ofReal p.κ * ((ENNReal.ofReal (d.ω k w) *
        ENNReal.ofReal (d.N k ^ (-d.f r + τ))) * 3 * volume region) := by
  have hN : 0 < d.N k := lt_of_lt_of_le (by norm_num) (hd.1 k)
  have hsum := Finset.sum_le_sum (s := Q)
    (fun b _ => original_reference_geometric_budget hp hN b)
  rw [← Finset.mul_sum] at hsum
  calc
    _ ≤ θ * (ENNReal.ofReal p.κ *
        ∑ b ∈ Q, originalReference p (d.ω k) (d.ν k) b) := mul_le_mul' le_rfl hsum
    _ = ENNReal.ofReal p.κ *
        (θ * ∑ b ∈ Q, originalReference p (d.ω k) (d.ν k) b) := by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (actual_reference_hidden_window_capacity hd k w p hr hrL τ
      ρ hρ Q events hevents hdisj θ hfloor center hcenter region hregion hgood)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
