import Submission.Obl.k4_scalar_guarded_tangent_preparation.RelativeTruncation
import Submission.Obl.k4_scalar_guarded_tangent_preparation.MeasuredPalette

namespace Submission.Obl.k4_scalar_guarded_tangent_preparation.PaletteTruncation

open MeasureTheory Set
open Submission.Obl.k4_matching_palette_likelihood
open Submission.Obl.k4_matching_cofinal_palette_selection

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- The event-space form of a parent-relative likelihood truncation.
All parent probabilities, fine-state masses and palette denominators on
the right are measured before selecting the retained set. -/
theorem exists_relative_measurable_truncation_score (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin n) (hX : Measurable X) (parent fine Z : Fin n → ℕ)
    (hnest : ∀ x y, fine x = fine y → parent x = parent y)
    {R : ℝ} (hR : 1 < R) :
    ∃ G : Set Ω, MeasurableSet G ∧
      μ.real Gᶜ ≤ (∑ i, atomMass μ X i * max 0 (Real.log
        (posterior (atomMass μ X) fine Z i / posterior (atomMass μ X) parent Z i))) /
          Real.log R ∧
      ∀ (ρ : Measure Ω), ρ ≤ μ.restrict G → ∀ (x₀ : Fin n) (z : ℕ),
        ρ.real {ω | fine (X ω) = fine x₀ ∧ Z (X ω) = z} ≤
          R * μ.real {ω | fine (X ω) = fine x₀} *
            (μ.real {ω | parent (X ω) = parent x₀ ∧ Z (X ω) = z} /
              μ.real {ω | parent (X ω) = parent x₀}) := by
  classical
  let p := atomMass μ X
  let s : Finset (Fin n) := Finset.univ.filter (fun i =>
    colorMass p fine Z (fine i) (Z i) ≤
      R * fiberMass p fine (fine i) * posterior p parent Z i)
  let G : Set Ω := X ⁻¹' (s : Set (Fin n))
  have hp : ∀ i, 0 ≤ p i := atomMass_nonneg μ X
  have hG : MeasurableSet G := hX s.finite_toSet.measurableSet
  have hatom : atomMass (μ.restrict G) X = relativeRetained p parent fine Z R := by
    funext i
    rw [atomMass_restrict_codes μ X hX s i]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, relativeRetained]
    rfl
  refine ⟨G, hG, ?_, ?_⟩
  · let bad := Finset.univ.filter (fun i => i ∉ s)
    have hbad : X ⁻¹' (bad : Set (Fin n)) = Gᶜ := by
      ext ω
      simp only [bad, G, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_compl_iff]
    have hmass : μ.real Gᶜ = ∑ i, (p i - relativeRetained p parent fine Z R i) := by
      calc
        μ.real Gᶜ = ∑ i ∈ bad, p i := by
          simpa only [hbad] using (sum_atomMass μ X hX bad).symm
        _ = _ := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ s
          · have hgood : colorMass p fine Z (fine i) (Z i) ≤
                R * fiberMass p fine (fine i) * posterior p parent Z i := by
              simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hi
            simp only [hi, not_true_eq_false, ite_false, relativeRetained, ite_eq_left hgood, sub_self]
          · have hbad : ¬colorMass p fine Z (fine i) (Z i) ≤
                R * fiberMass p fine (fine i) * posterior p parent Z i := by
              simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hi
            simp only [hi, not_false_eq_true, ite_true, relativeRetained, ite_eq_right hbad, sub_zero]
    rw [hmass]
    exact relative_removed_mass_le_score p parent fine Z hp hR
  · intro ρ hρ x₀ z
    have hmono : ρ.real {ω | fine (X ω) = fine x₀ ∧ Z (X ω) = z} ≤
        (μ.restrict G).real {ω | fine (X ω) = fine x₀ ∧ Z (X ω) = z} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hρ _)
    apply hmono.trans
    rw [← code_joint_mass (μ.restrict G) X hX fine Z (fine x₀) z, hatom,
      ← code_fiber_mass μ X hX fine (fine x₀),
      ← code_joint_mass μ X hX parent Z (parent x₀) z,
      ← code_fiber_mass μ X hX parent (parent x₀)]
    exact relativeRetained_joint_le p parent fine Z hp (by linarith) hnest x₀ z

/-- The entropy-increment form of the same measured truncation. -/
theorem exists_relative_measurable_truncation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin n) (hX : Measurable X) (parent fine Z : Fin n → ℕ)
    (hnest : ∀ x y, fine x = fine y → parent x = parent y)
    {R : ℝ} (hR : 1 < R) :
    ∃ G : Set Ω, MeasurableSet G ∧
      μ.real Gᶜ ≤ (entropy (atomMass μ X) parent Z -
        entropy (atomMass μ X) fine Z + 1) / Real.log R ∧
      ∀ (ρ : Measure Ω), ρ ≤ μ.restrict G → ∀ (x₀ : Fin n) (z : ℕ),
        ρ.real {ω | fine (X ω) = fine x₀ ∧ Z (X ω) = z} ≤
          R * μ.real {ω | fine (X ω) = fine x₀} *
            (μ.real {ω | parent (X ω) = parent x₀ ∧ Z (X ω) = z} /
              μ.real {ω | parent (X ω) = parent x₀}) := by
  obtain ⟨G, hG, hloss, hjoint⟩ :=
    exists_relative_measurable_truncation_score μ X hX parent fine Z hnest hR
  refine ⟨G, hG, hloss.trans ?_, hjoint⟩
  exact div_le_div_of_nonneg_right
    (positive_log_window_le (atomMass μ X) parent fine Z
      (atomMass_nonneg μ X) (sum_atomMass_eq_one μ X hX) hnest) (Real.log_pos hR).le

/-- One measured low-information window and its likelihood mask, chosen
under the original path probability. The parent palette is kept fixed
for all later submeasures of the retained law. -/
theorem exists_measured_low_loss_window (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin n) (hX : Measurable X)
    (L C M : ℕ) (F : ℕ → Fin n → ℕ) (Z : Fin n → ℕ)
    (hL : 0 < L) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hnest : ∀ k x y, F (k + 1) x = F (k + 1) y → F k x = F k y)
    (hsupp : ∀ x, ((Finset.univ.filter
      (fun y => 0 < atomMass μ X y ∧ F 0 y = F 0 x)).image Z).card ≤ M)
    {R : ℝ} (hR : 1 < R) :
    ∃ a : ℕ, a < L ∧ ∃ G : Set Ω, MeasurableSet G ∧
      μ.real Gᶜ ≤ ((C : ℝ) * Real.log (M : ℝ) / (L : ℝ) + 1) / Real.log R ∧
      ∀ (ρ : Measure Ω), ρ ≤ μ.restrict G → ∀ (x₀ : Fin n) (z : ℕ),
        ρ.real {ω | F (a + C) (X ω) = F (a + C) x₀ ∧ Z (X ω) = z} ≤
          R * μ.real {ω | F (a + C) (X ω) = F (a + C) x₀} *
            (μ.real {ω | F a (X ω) = F a x₀ ∧ Z (X ω) = z} /
              μ.real {ω | F a (X ω) = F a x₀}) := by
  obtain ⟨a, ha, hscore⟩ := exists_low_information_window n L C M
    (atomMass μ X) F Z hL hC hM (atomMass_nonneg μ X)
      (sum_atomMass_eq_one μ X hX) hnest hsupp
  have hnest' : ∀ x y, F (a + C) x = F (a + C) y → F a x = F a y :=
    fun x y hxy => nested_record F hnest a (a + C) (Nat.le_add_right a C) x y hxy
  obtain ⟨G, hG, hloss, hjoint⟩ :=
    exists_relative_measurable_truncation_score μ X hX (F a) (F (a + C)) Z hnest' hR
  exact ⟨a, ha, G, hG, hloss.trans
    (div_le_div_of_nonneg_right hscore (Real.log_pos hR).le), hjoint⟩

end

end Submission.Obl.k4_scalar_guarded_tangent_preparation.PaletteTruncation
