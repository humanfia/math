import Submission.Obl.br3_heavy_bits_actual_slope_cover.Assembly
import Submission.Obl.br3_heavy_bits_actual_slope_cover.MannBridge
import Submission.Obl.br3_heavy_bits_actual_slope_cover.PhysicalDirection

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

/-- The actual direction preparation supplies the entire C-side interface. -/
theorem directionPrefixes : DirectionPrefixes := by
  intro g e hg hg1 he
  obtain ⟨h, η, hh, hη, hη1, hrest⟩ := physical_direction_preparation g e hg hg1 he
  exact ⟨η, h, hη, hη1, hh, hrest⟩

/-- Only the physical B heavy-prefix preparation remains for the full theorem. -/
theorem assemble_of_heavy (heavy : HeavyPrefixes) : ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a-b < g → g ≤ 1 → ∃ β ε η h : ℝ, 0 < β ∧ 0 < ε ∧ 0 < η ∧ η ≤ 1 ∧ 0 < h ∧ ∃ K R : ℕ, 0 < K ∧ 0 < R ∧ ∀ r : ℕ, R ≤ r → ∀ m : ℕ, 0 < m → ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ B C : Finset ℝ, B.Nonempty → C.Nonempty → (∀ U ∈ ({B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((B.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^b*B.card) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((C.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^g*C.card) → ∃ c₀ ∈ C, ∃ c : Fin K → ℝ, (∀ i, c i ∈ C) ∧ ∀ l : ℕ, 10*((K : ℝ)+1) ≤ δ*(2 : ℝ)^(m*l) → δ*(2 : ℝ)^(m*(l-1)) < 10*((K : ℝ)+1) → ∃ (W : Finset ℕ) (p : Fin K → ℕ), W ⊆ Finset.range (m*l) ∧ (∀ k ∈ W, (2 : ℝ)^(β*(r : ℝ)) * ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r))*y⌋)).card : ℝ) ≤ ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r+1))*y⌋)).card : ℝ)) ∧ (∀ i, η*(δ*(2 : ℝ)^(m*l))/(2 : ℝ)^(p i+1) ≤ |c i-c₀| ∧ |c i-c₀| ≤ (δ*(2 : ℝ)^(m*l))/(2 : ℝ)^(p i)) ∧ (a+ε)*(m*l) < ((Finset.univ.biUnion (fun i : Fin K => (W.image (fun k => k+p i)) ∩ Finset.range (m*l))).card : ℝ) := by
  exact assemble sharpMann heavy directionPrefixes

end Submission.Obl.br3_heavy_bits_actual_slope_cover
