import Submission.Obl.br3_heavy_bits_actual_slope_cover
import Submission.Obl.br3_regular_rounded_affine_bit_capture
import Submission.Obl.br3_regular_dilate_tree_spread.Assembly

namespace Submission

/-- The frozen spread theorem follows from independent scale covering and capture. -/
theorem br3_regular_dilate_tree_spread : ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a-b < g → g ≤ 1 → ∃ σ h : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < h ∧ ∃ K R : ℕ, 0 < K ∧ 0 < R ∧ ∀ r : ℕ, R ≤ r → ∃ m₀ : ℕ, ∀ m : ℕ, 0 < m → m₀ ≤ m → ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ B C : Finset ℝ, B.Nonempty → C.Nonempty → (∀ U ∈ ({B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (∀ k : ℕ, ∀ x ∈ B, ∀ y ∈ B, (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*x⌋)).card = (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*y⌋)).card) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((B.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^b*B.card) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((C.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^g*C.card) → ∃ c₀ ∈ C, ∃ c : Fin K → ℝ, (∀ i, c i ∈ C) ∧ ∀ ν : ℤ → ℝ, (∀ z : ℤ, ν z = ((Finset.univ.filter (fun y : Fin K → ↥B => (∑ i : Fin K, ⌊(c i-c₀)*(y i : ℝ)/δ⌋) = z)).card : ℝ) / (B.card : ℝ)^K) → ∀ l : ℕ, 10*((K : ℝ)+1) ≤ δ*(2 : ℝ)^(m*l) → δ*(2 : ℝ)^(m*(l-1)) < 10*((K : ℝ)+1) → ∀ T : Finset ℤ, ∀ s : ℤ, ∀ J : Finset ℕ, J ⊆ Finset.range l → (2 : ℝ)^((1-σ)*m*J.card) ≤ δ^(-a) → (∀ j ∈ Finset.range l, j ∉ J → ∀ z : ℤ, (((T.filter (fun y => (y+s) / (2 : ℤ) ^ (m*(l-j)) = z)).image (fun y => (y+s) / (2 : ℤ) ^ (m*(l-(j+1))))).card : ℝ) ≤ (2 : ℝ) ^ (σ*m)) → (∑ z ∈ T, ν z) < (2 : ℝ)^(-σ*(m*l)) :=
  Obl.br3_regular_dilate_tree_spread.assemble
    br3_heavy_bits_actual_slope_cover br3_regular_rounded_affine_bit_capture

end Submission
