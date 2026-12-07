import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.HiddenWindowCapacity
import Submission.Lib.K4ScalarCoreTools.Finalization.ListMultiplicity

/-!
The original path's OWN observation lists pay for overlap between whole marked
references. Thus a window capacity need not assume disjoint packet events or
exclude dyadic clock endpoints. The full original reference remains unchanged.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

section Original

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
/-- The actual original lists bound the sum of all same-level/world marked
events by kappa times their union, for any later incidence measure. -/
theorem sum_marked_original_events_le (j : ℕ) (w : Fin W) (ρ : Measure Incidence)
    (Q : Finset (Fin p.C)) (events : Fin p.C → Set Incidence)
    (hlevel : ∀ b ∈ Q, p.lev b = j) (hworld : ∀ b ∈ Q, p.world b = w)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hsub : ∀ b ∈ Q, events b ⊆ p.counted b) :
    (∑ b ∈ Q, ρ (events b)) ≤ ENNReal.ofReal p.κ * ρ (⋃ b ∈ Q, events b) := by
  classical
  let U := ⋃ b ∈ Q, events b
  let C : Fin p.C → Set Incidence := fun b => if b ∈ Q then events b else ∅
  have hC (b : Fin p.C) : MeasurableSet (C b) := by
    dsimp [C]
    split_ifs with hb
    · exact hevents b hb
    · exact MeasurableSet.empty
  have hCU (b : Fin p.C) : C b ⊆ U := by
    intro z hz
    dsimp [C] at hz
    split_ifs at hz with hb
    · exact mem_iUnion₂.mpr ⟨b, hb, hz⟩
    · exact False.elim hz
  let lists := fun z : Incidence => p.lists j w (observation (B w) (delta N (p.r j)) z)
  have hknown (b : Fin p.C) : ∀ᵐ z ∂(ρ.restrict U).restrict (C b), b ∈ lists z := by
    filter_upwards [ae_restrict_mem (hC b)] with z hz
    dsimp [C] at hz
    split_ifs at hz with hb
    · have h := hp.known b z (hsub b hb hz)
      change b ∈ p.lists j w (Submission.Lib.K4XInterface.gobs (B w)
        (Submission.Lib.K4XInterface.gδ N (p.r j)) z)
      simpa only [hlevel b hb, hworld b hb] using h
    · exact False.elim hz
  have hcard (z : Incidence) : ((lists z).card : ENNReal) ≤ ENNReal.ofReal p.κ := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hp.list_bound j w _)
  have hsum := Submission.Lib.K4ScalarCoreTools.Finalization.sum_restrict_le_smul_of_list
    (ρ.restrict U) C hC lists hknown (ENNReal.ofReal p.κ) hcard
  have hterm (b : Fin p.C) : (ρ.restrict U).restrict (C b) univ =
      if b ∈ Q then ρ (events b) else 0 := by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply (hC b),
      inter_eq_left.mpr (hCU b)]
    dsimp only [C]
    split_ifs <;> simp
  have hmass := hsum univ
  simp only [Measure.coe_finsetSum, Finset.sum_apply, hterm, Measure.smul_apply,
    smul_eq_mul, Measure.restrict_apply_univ] at hmass
  simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using hmass

end Original

/-- Whole original references on a shared real hidden window have a capacity
bound with overlap paid by their ACTUAL original path list. -/
theorem actual_overlapping_reference_window_capacity {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k))
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σ)
    (j : ℕ) {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ d.L) (τ : ℝ)
    (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (Q : Finset (Fin p.C)) (events : Fin p.C → Set Incidence)
    (hlevel : ∀ b ∈ Q, p.lev b = j) (hworld : ∀ b ∈ Q, p.world b = w)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hsub : ∀ b ∈ Q, events b ⊆ p.counted b)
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
      ENNReal.ofReal p.κ * ((ENNReal.ofReal (d.ω k w) *
        ENNReal.ofReal (d.N k ^ (-d.f r + τ))) * 3 * volume region) := by
  have hcap := actual_original_hidden_window_mass_cap hd k w hr hrL τ
    (ρ.restrict (⋃ b ∈ Q, events b)) (Measure.restrict_le_self.trans hρ)
    center hcenter region hregion hgood
  rw [Measure.restrict_apply_univ] at hcap
  calc
    _ = ∑ b ∈ Q, θ * originalReference p (d.ω k) (d.ν k) b := Finset.mul_sum ..
    _ ≤ ∑ b ∈ Q, ρ (events b) := Finset.sum_le_sum (fun b hb => hfloor b hb)
    _ ≤ ENNReal.ofReal p.κ * ρ (⋃ b ∈ Q, events b) :=
      sum_marked_original_events_le hp j w ρ Q events hlevel hworld hevents hsub
    _ ≤ _ := mul_le_mul' le_rfl hcap

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
