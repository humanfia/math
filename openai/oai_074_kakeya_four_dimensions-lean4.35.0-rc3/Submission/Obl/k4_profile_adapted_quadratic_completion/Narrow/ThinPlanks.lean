import Submission.Obl.k4_plank_estimate
import Submission.Lib.K4FinitePlankAtlases.ContinuousCover

/-!
# Thin plank covers from sparse thick planks

The accepted weighted plank estimate T1 (`Submission.k4_plank_estimate`, o002) is the plank
input of the lib's continuous plank cover. That cover retains half of a finite continuous line
law in priority planks whose assigned mass is at least `ρ / (C D^ε)` times their area, as soon as
the visited (time, cell) pairs are few compared with `mass D³ / ρ`.

If, in addition, every *thick* plank (narrow side at least `s₀`) carries at most `φ` times its
area with `φ < ρ / (C D^ε)`, then no plank of the cover can be thick: its assigned mass is at
most the mass of all lines that stay in it. So the whole retained half lies in thin planks.

For the narrow side of o290 this is the mechanism that turns lightness of intercept groups in
every deep packet (which caps thick planks) and the pinned observation density (which bounds the
visited cells) into whole-block planks whose narrow side is below the deep scale.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases

noncomputable section

/-- T1 is exactly the lib's plank estimate. -/
theorem plankEstimate : PlankEstimate := Submission.k4_plank_estimate

/-- **Thin plank cover.** The planks of the continuous plank cover are thin as soon as thick
planks are uniformly sparser than the cover's density threshold. -/
theorem thin_plank_cover (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ), 1 ≤ D →
    ∀ (α : Type*) [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (b u : α → Plane), Measurable b → Measurable u →
      (∀ x, ‖b x‖ ≤ 1 ∧ ‖u x‖ ≤ 1) →
    ∀ J : α → Finset (Fin D), (∀ S, MeasurableSet (J ⁻¹' {S})) →
      (∀ x, (D : ℝ) ^ (1 - η) ≤ ((J x).card : ℝ)) →
    ∀ (F : Finset (ℕ × (Fin 2 → ℤ))),
      (∀ x, ∀ j ∈ J x, ((j : ℕ), fun k : Fin 2 =>
        ⌊(D : ℝ) * (b x + (((((j : ℕ) : ℝ) + 1 / 2) / D) • u x)) k⌋) ∈ F) →
    ∀ mass ρ : ℝ, 0 < mass → 0 < ρ → mass ≤ μ.real univ →
      (F.card : ℝ) ≤ mass * (D : ℝ) ^ 3 / ρ →
    ∀ s₀ φ : ℝ, φ < ρ / (C * (D : ℝ) ^ ε) →
      (∀ p : PhysicalPlank D, s₀ ≤ p.narrow →
        μ.real (p.fitSet b u) ≤ φ * p.narrow * p.wide) →
    ∃ m : ℕ, ∃ p : Fin m → PhysicalPlank D,
      (m : ℝ) ≤ (C * (D : ℝ) ^ (2 + ε) / ρ) * μ.real univ ∧
      (∀ j, (p j).narrow < s₀) ∧
      (∀ j, (ρ / (C * (D : ℝ) ^ ε)) * (p j).narrow * (p j).wide ≤
        μ.real (firstAssignment (fun j => (p j).fitSet b u) j)) ∧
      mass / 2 ≤ ∑ j, μ.real (firstAssignment (fun j => (p j).fitSet b u) j) := by
  obtain ⟨η, hη, C, hC, hcover⟩ := continuous_plank_cover plankEstimate ε hε
  refine ⟨η, hη, C, hC, ?_⟩
  intro D hD α _ μ _ b u hb hu hbu J hJ hlong F hF mass ρ hmass hρ hm hcells s₀ φ hφ hthick
  obtain ⟨m, p, hcount, hpacket, htotal⟩ :=
    hcover D hD α μ b u hb hu hbu J hJ hlong F hF mass ρ hmass hρ hm hcells
  refine ⟨m, p, hcount, ?_, hpacket, htotal⟩
  intro j
  by_contra hthin'
  have hthin : s₀ ≤ (p j).narrow := not_lt.mp hthin'
  have hd : 0 < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD)
  have hn : 0 < (p j).narrow := (div_pos zero_lt_one hd).trans_le (p j).narrow_ge_mesh
  have hw : 0 < (p j).wide := hn.trans_le (p j).narrow_le_wide
  have harea : 0 < (p j).narrow * (p j).wide := mul_pos hn hw
  have hsub : firstAssignment (fun j => (p j).fitSet b u) j ⊆ (p j).fitSet b u :=
    fun x hx => hx.1
  have hle : μ.real (firstAssignment (fun j => (p j).fitSet b u) j) ≤
      μ.real ((p j).fitSet b u) := measureReal_mono hsub
  have hcap := hthick (p j) hthin
  have hlt : φ * (p j).narrow * (p j).wide <
      (ρ / (C * (D : ℝ) ^ ε)) * (p j).narrow * (p j).wide := by
    rw [mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_right hφ harea
  linarith [hpacket j]

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
