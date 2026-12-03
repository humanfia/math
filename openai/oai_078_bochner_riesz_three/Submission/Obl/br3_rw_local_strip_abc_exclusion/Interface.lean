import Mathlib

set_option autoImplicit false

namespace Submission.Obl.br3_rw_local_strip_abc_exclusion

/-- A finite ABC instance with the uniform constants produced by the local geometry. -/
def LocalABCInstance (a b g h r c : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∃ (A : Finset ℝ) (B C : Finset ℕ)
    (v w ν ω : ℕ → ℝ),
    A.Nonempty ∧
    (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) ∧
    (A.card : ℝ) ≤ c * r ^ (-a-2*h) ∧
    (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) ∧
    (∑ j ∈ B, ν j) = 1 ∧ (∑ k ∈ C, ω k) = 1 ∧
    (∀ z ρ : ℝ, δ ≤ ρ → ρ ≤ 1 →
      ∑ j ∈ B.filter (fun j => |v j-z| ≤ ρ), ν j ≤ c * r ^ (-5*h) * ρ ^ b) ∧
    (∀ z ρ : ℝ, δ ≤ ρ → ρ ≤ 1 →
      ∑ k ∈ C.filter (fun k => |w k-z| ≤ ρ), ω k ≤ c * r ^ (-5*h) * ρ ^ g) ∧
    (∀ k ∈ C, 0 < ω k → ∃ H : Finset (ℝ × ℕ), H ⊆ A.product B ∧
      r ^ (-a+h) * r ^ h ≤ c * ∑ p ∈ H, ν p.2 ∧
      ((H.image (fun p => ⌊(p.1 + w k*v p.2)/δ⌋)).card : ℝ) ≤ c * r ^ (-a-2*h))

end Submission.Obl.br3_rw_local_strip_abc_exclusion
