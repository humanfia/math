import Submission.Obl.br3_affine_block_law_closure_rules.StripBase

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

theorem finiteTest_of_graph {Ω V : Type} [Fintype Ω] [Fintype V] {ρ ξ d s z K : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K) (hKle : K ≤ ρ ^ (-ξ))
    (p : Ω → V → ℝ) (hp : ∀ a l, 0 ≤ p a l) (hp1 : ∑ a, ∑ l, p a l = 1)
    (μ : Ω → ℝ) (ν : V → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ l, 0 ≤ ν l)
    (hμ1 : ∑ a, μ a = 1) (hν1 : ∑ l, ν l = 1)
    (hpair : ∀ a l, p a l ≤ K * μ a * ν l)
    (X Y : Ω → ℝ) (A : V → ℝ) (hXY : ∀ a, |X a| ≤ 1 ∧ |Y a| ≤ 1)
    (hA : ∀ l, |A l| ≤ 1)
    (hpoint : ∀ t₁ t₂ R, ρ ≤ R → R ≤ 1 →
      ∑ a ∈ univ.filter (fun a => |X a - t₁| ≤ R ∧ |Y a - t₂| ≤ R), μ a ≤ ρ ^ (-ξ) * R ^ d)
    (hlabel : ∀ t R, ρ ≤ R → R ≤ 1 →
      ∑ l ∈ univ.filter (fun l => |A l - t| ≤ R), ν l ≤ ρ ^ (-ξ) * R ^ s)
    (M : ℕ) (hM : (M : ℝ) ≤ ρ ^ (-(z + ξ)))
    (hcover : ∀ l, ∃ S : Finset ℝ, S.card ≤ M ∧
      ∀ a, 0 < p a l → ∃ c ∈ S, |Y a - A l * X a - c| ≤ ρ) :
    FiniteTest ρ ξ d s z := by
  classical
  refine ⟨Ω, V, inferInstance, inferInstance, μ, X, Y, ν, A, (fun a l => 0 < p a l),
    inferInstance, M, hμ, hμ1, hXY, hν, hν1, hA, hpoint, hlabel, ?_, hcover, hM⟩
  have hpoint (a : Ω) (l : V) : p a l ≤ K * (if 0 < p a l then μ a * ν l else 0) := by
    by_cases h : 0 < p a l
    · simpa only [if_pos h, mul_assoc] using hpair a l
    · have hz := le_antisymm (not_lt.mp h) (hp a l)
      simp [hz]
  have hh := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ) (fun l _ => hpoint a l))
  rw [hp1] at hh
  simp only [← mul_sum] at hh
  have hinc : K⁻¹ ≤ ∑ a, ∑ l, if 0 < p a l then μ a * ν l else 0 := by
    rw [← one_div]
    apply (div_le_iff₀ hK).mpr
    simpa only [mul_comm K] using hh
  apply le_trans ?_ hinc
  rw [Real.rpow_neg hρ.le] at hKle
  exact (le_inv_comm₀ (Real.rpow_pos_of_pos hρ _) hK).mpr hKle

end Submission.Obl.br3_affine_block_law_closure_rules
