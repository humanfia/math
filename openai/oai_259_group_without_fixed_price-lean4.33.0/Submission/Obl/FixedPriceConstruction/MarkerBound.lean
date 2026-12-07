import Submission.Obl.FixedPriceConstruction.SmallMarker
import Submission.Obl.FixedPriceConstruction.MarkerGraphing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Submission.Obl.FixedPriceConstruction

open MeasureTheory Set

variable {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X]
  {μ : Measure X} [IsProbabilityMeasure μ]

theorem exists_factor_marker (t : Γ)
    (ht : Function.Injective (fun n : ℤ => t ^ n))
    (π : X → (Γ → unitInterval)) (hπ : Measurable π)
    (hmap : μ.map π = bernoulliMeasure Γ)
    (hshift : ∀ (g : Γ) (x : X) (h : Γ), π (g • x) h = π x (g⁻¹ * h))
    (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∃ C : Set X, MeasurableSet C ∧ μ C = ENNReal.ofReal (p : ℝ) ∧
      ∀ x : X, ∃ n : ℤ, t ^ n • x ∈ C := by
  let C : Set X := π ⁻¹' bernoulliMarker Γ t p
  have hC : MeasurableSet C := (bernoulliMarker_measurable Γ t p).preimage hπ
  have hμC : μ C = ENNReal.ofReal (p : ℝ) := by
    calc
      μ C = (μ.map π) (bernoulliMarker Γ t p) := (Measure.map_apply hπ
        (bernoulliMarker_measurable Γ t p)).symm
      _ = ENNReal.ofReal (p : ℝ) := by
        rw [hmap]
        exact bernoulliMarker_measure Γ t ht p hp
  have hcover (x : X) : ∃ n : ℤ, t ^ n • x ∈ C := by
    obtain ⟨n, hn⟩ := bernoulliMarker_meets_orbit Γ t p (π x)
    refine ⟨n, ?_⟩
    change π (t ^ n • x) ∈ bernoulliMarker Γ t p
    have heq : π (t ^ n • x) = (fun h => π x ((t ^ n)⁻¹ * h)) := by
      funext h
      exact hshift _ _ _
    rw [heq]
    exact hn
  exact ⟨C, hC, hμC, hcover⟩

/-- A Bernoulli factor supplies markers of arbitrarily small measure, so the centralizing
factor has action cost at most one. -/
theorem centralizer_action_cost_le_one
    (hμ : FixedPrice.IsPMPAction Γ μ) (t : Γ) (b : Fin 100 → Γ)
    (B : Subgroup Γ) (hB : B = Subgroup.closure (Set.insert t (Set.range b)))
    (ht : Function.Injective (fun n : ℤ => t ^ n)) (hcomm : ∀ i, Commute t (b i))
    (π : X → (Γ → unitInterval)) (hπ : Measurable π)
    (hmap : μ.map π = bernoulliMeasure Γ)
    (hshift : ∀ (g : Γ) (x : X) (h : Γ), π (g • x) h = π x (g⁻¹ * h)) :
    FixedPrice.actionCost B μ ≤ 1 := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεreal : 0 < (ε : ℝ) := hε
  let r : ℝ := min (1 / 2) ((ε : ℝ) / 100)
  have hr : 0 < r := lt_min (by norm_num) (div_pos hεreal (by norm_num))
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let p : unitInterval := ⟨r, hr.le, hr1⟩
  obtain ⟨C, hC, hμC, hcover⟩ := exists_factor_marker t ht π hπ hmap hshift p hr
  have hreal : 100 * r ≤ (ε : ℝ) := by
    have hh : r ≤ (ε : ℝ) / 100 := min_le_right _ _
    have hh' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mp hh
    linarith
  have hscale : (100 : ENNReal) * ENNReal.ofReal r ≤ ε := by
    have hh := ENNReal.ofReal_le_ofReal hreal
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 100),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal] using hh
  have hcost := marker_graphing_cost_bound hμ t b B hB hcomm C hC hcover
  rw [hμC] at hcost
  exact hcost.trans (add_le_add le_rfl hscale)

end Submission.Obl.FixedPriceConstruction
