import Submission.Obl.k4_scalar_guarded_tangent_preparation.PaletteChange
import Submission.Obl.k4_scalar_guarded_tangent_preparation.RelativeMeasured

namespace Submission.Obl.k4_scalar_guarded_tangent_preparation

open MeasureTheory Set
open Submission.Obl.k4_matching_palette_likelihood
open Submission.Obl.k4_matching_cofinal_palette_selection
open PaletteTruncation

/-- The common original velocity palette chooses the window, while the
likelihood mask uses that window's actual normalized velocity palette.
All normalized parent palettes on the right precede the mask. -/
theorem exists_changed_measured_low_loss_window
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Fin n) (hX : Measurable X)
    (L C M K : ℕ) (F : ℕ → Fin n → ℕ)
    (Z : Fin n → ℕ) (Y : ℕ → Fin n → ℕ)
    (hL : 0 < L) (hC : 1 ≤ C) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hnest : ∀ k x y, F (k + 1) x = F (k + 1) y → F k x = F k y)
    (hsupp : ∀ x, ((Finset.univ.filter
      (fun y => 0 < atomMass μ X y ∧ F 0 y = F 0 x)).image Z).card ≤ M)
    (hamb : ∀ a < L, ∀ x, ((Finset.univ.filter (fun y =>
      0 < atomMass μ X y ∧ pairedRecord (F a) Z y = pairedRecord (F a) Z x)).image
        (Y a)).card ≤ K)
    {R : ℝ} (hR : 1 < R) :
    ∃ a : ℕ, a < L ∧ ∃ G : Set Ω, MeasurableSet G ∧
      μ.real Gᶜ ≤ ((C : ℝ) * Real.log (M : ℝ) / (L : ℝ) +
        Real.log (K : ℝ) + 2) / Real.log R ∧
      ∀ (ρ : Measure Ω), ρ ≤ μ.restrict G → ∀ (x₀ : Fin n) (z : ℕ),
        ρ.real {ω | F (a + C) (X ω) = F (a + C) x₀ ∧ Y a (X ω) = z} ≤
          R * μ.real {ω | F (a + C) (X ω) = F (a + C) x₀} *
            (μ.real {ω | F a (X ω) = F a x₀ ∧ Y a (X ω) = z} /
              μ.real {ω | F a (X ω) = F a x₀}) := by
  obtain ⟨a, ha, hscore⟩ := exists_low_information_changed_palette_window n L C M K
    (atomMass μ X) F Z Y hL hC hM hK (atomMass_nonneg μ X)
      (sum_atomMass_eq_one μ X hX) hnest hsupp hamb
  have hnest' : ∀ x y, F (a + C) x = F (a + C) y → F a x = F a y :=
    fun x y hxy => nested_record F hnest a (a + C) (Nat.le_add_right a C) x y hxy
  obtain ⟨G, hG, hloss, hjoint⟩ :=
    exists_relative_measurable_truncation_score μ X hX (F a) (F (a + C)) (Y a) hnest' hR
  exact ⟨a, ha, G, hG, hloss.trans
    (div_le_div_of_nonneg_right hscore (Real.log_pos hR).le), hjoint⟩

end Submission.Obl.k4_scalar_guarded_tangent_preparation
