import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ThinPlanks
import Submission.Lib.K4FinitePlankAtlases.Recenter
import Submission.Obl.k4_plank_tube_realization.CapPartition

/-!
Keep the actual thin side when turning the greedy geometric planks into true
matrix charts. The public continuous atlas theorem does not expose its frame's
determinant as the product of the returned plank's sides. The construction here
uses its orthogonal axes explicitly, with bounded centers from actual lines.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open scoped BigOperators
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_plank_tube_realization.ConvexGeometry (trace_bound_of_rectangle)

noncomputable section

/-- A nonempty set of actual bounded lines in a physical plank has a bounded
true chart whose Jacobian still records that very plank's thin side. -/
theorem bounded_frame_of_plank {α : Type*} {D : ℕ} (hD : 1 ≤ D)
    (b u : α → Plane) (p : PhysicalPlank D) (S : Set α) (hS : S.Nonempty)
    (hbu : ∀ x ∈ S, ‖b x‖ ≤ 1 ∧ ‖u x‖ ≤ 1)
    (hfit : S ⊆ p.fitSet b u) :
    ∃ c w : Plane, ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.det Q ≠ 0 ∧ ‖c‖ + ‖w‖ ≤ 2 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, (|Q i j| + |Q⁻¹ i j|)) ≤ 32 * (D : ℝ) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, |Q i j|) ≤ 16 ∧
      |Matrix.det Q| = 4 * p.narrow * p.wide ∧
      (∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖Matrix.toEuclideanLin Q⁻¹ (b x + t • u x - c - t • w)‖ ≤ 2) := by
  have hDp : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hn : 0 < p.narrow := (one_div_pos.mpr hDp).trans_le p.narrow_ge_mesh
  have hw : 0 < p.wide := hn.trans_le p.narrow_le_wide
  have hn₂ : p.narrow ≤ 2 := p.narrow_le_wide.trans p.wide_le_two
  let Q := plankFrame (2 * p.narrow) (2 * p.wide) p.axis₁ p.axis₂
  have hdet : |Matrix.det Q| = 4 * p.narrow * p.wide :=
    recentered_plank_jacobian hn hw p.unit₁ p.unit₂ p.orthogonal
  have hinvn : (2 * p.narrow)⁻¹ ≤ (D : ℝ) / 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * p.narrow)).mpr
    have h := (div_le_iff₀ hDp).mp p.narrow_ge_mesh
    nlinarith
  have hinvw : (2 * p.wide)⁻¹ ≤ (D : ℝ) / 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * p.wide)).mpr
    have h := (div_le_iff₀ hDp).mp (p.narrow_ge_mesh.trans p.narrow_le_wide)
    nlinarith
  obtain ⟨x₀, hx₀⟩ := hS
  refine ⟨b x₀, u x₀, Q, ?_, ?_, ?_, ?_, hdet, ?_⟩
  · apply abs_pos.mp
    rw [hdet]
    positivity
  · linarith [(hbu x₀ hx₀).1, (hbu x₀ hx₀).2]
  · apply (plankFrame_entry_budget (by positivity : 0 < 2 * p.narrow)
      (by positivity : 0 < 2 * p.wide) p.unit₁ p.unit₂ p.orthogonal).trans
    nlinarith [p.wide_le_two]
  · apply (plankFrame_entries (by positivity : 0 < 2 * p.narrow)
      (by positivity : 0 < 2 * p.wide) p.unit₁ p.unit₂).trans
    linarith [p.wide_le_two]
  · intro x hx t ht
    apply plankFrame_fit (by positivity : 0 < 2 * p.narrow)
      (by positivity : 0 < 2 * p.wide) p.unit₁ p.unit₂ p.orthogonal
    · exact trace_bound_of_rectangle _ _ _ _ _ _ _
        ((hfit hx) t ht).1 ((hfit hx₀) t ht).1
    · exact trace_bound_of_rectangle _ _ _ _ _ _ _
        ((hfit hx) t ht).2 ((hfit hx₀) t ht).2

/-- A thin side gives an actual determinant gain; no unspecified chart or
independent thin-frame existence result is substituted for the returned plank. -/
theorem bounded_frame_of_thin_plank {α : Type*} {D : ℕ} (hD : 1 ≤ D)
    (b u : α → Plane) (p : PhysicalPlank D) (S : Set α) (hS : S.Nonempty)
    (hbu : ∀ x ∈ S, ‖b x‖ ≤ 1 ∧ ‖u x‖ ≤ 1)
    (hfit : S ⊆ p.fitSet b u) {s₀ : ℝ} (hthin : p.narrow < s₀) :
    ∃ c w : Plane, ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.det Q ≠ 0 ∧ ‖c‖ + ‖w‖ ≤ 2 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, (|Q i j| + |Q⁻¹ i j|)) ≤ 32 * (D : ℝ) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, |Q i j|) ≤ 16 ∧
      |Matrix.det Q| = 4 * p.narrow * p.wide ∧ |Matrix.det Q| < 8 * s₀ ∧
      (∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖Matrix.toEuclideanLin Q⁻¹ (b x + t • u x - c - t • w)‖ ≤ 2) := by
  obtain ⟨c, w, Q, hQ, hcw, hbudget, hentries, hdet, htrace⟩ :=
    bounded_frame_of_plank hD b u p S hS hbu hfit
  refine ⟨c, w, Q, hQ, hcw, hbudget, hentries, hdet, ?_, htrace⟩
  have hn : 0 ≤ p.narrow :=
    (by positivity : (0 : ℝ) ≤ 1 / D).trans p.narrow_ge_mesh
  rw [hdet]
  nlinarith [p.wide_le_two]

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
