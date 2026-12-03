import Submission.Obl.br3_regular_rounded_affine_bit_capture.Assembly

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

open scoped BigOperators

/-- The spatial estimate consumed by the capture assembly. -/
def WindowEntropyBudget (η : ℝ) (u : ℕ) : Prop :=
  ∀ {σ δ μ : ℝ} {r m l p : ℕ}, 0 < r → 0 < m → 0 < σ → 0 < δ →
  ∀ (B : Finset ℝ), B.Nonempty → (∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) 1) →
  (∀ k : ℕ, ∀ x ∈ B, ∀ y ∈ B,
    (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*x⌋)).card =
    (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*y⌋)).card) →
  η*(δ*(2 : ℝ)^(m*l))/(2 : ℝ)^(p+1) ≤ |μ| →
  |μ| ≤ (δ*(2 : ℝ)^(m*l))/(2 : ℝ)^p →
  ∀ (T : Finset ℤ) (s : ℤ) (J : Finset ℕ), J ⊆ Finset.range l →
  (∀ j ∈ Finset.range l, j ∉ J → ∀ z : ℤ,
    (((T.filter (fun y => (y+s) / (2 : ℤ) ^ (m*(l-j)) = z)).image
      (fun y => (y+s) / (2 : ℤ) ^ (m*(l-(j+1))))).card : ℝ) ≤ (2 : ℝ) ^ (σ*m)) →
  ∀ t : ℤ, (2 : ℝ)^(-σ*(m*l))*B.card ≤
    ((B.filter (fun y => ⌊μ*y/δ⌋+t ∈ T)).card : ℝ) →
  (∑ j ∈ Finset.range l \ J,
    (sourceProfile r B ((m*(j+1)-p)/r) - sourceProfile r B ((m*j-p)/r))) ≤
      2*σ*(m*l) + (3*(r : ℝ) + u + 3)*l

/-- Assembly of capture from the spatial entropy estimate. -/
theorem assemble_capture {η : ℝ} {u : ℕ} (estimate : WindowEntropyBudget η u)
    (β e : ℝ) (hβ : 0 < β) (he : 0 < e) : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ r : ℕ, 0 < r → ∃ m₀ : ℕ, ∀ m : ℕ, 0 < m → m₀ ≤ m → ∃ l₀ : ℕ, 0 < l₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ τ → ∀ l : ℕ, l₀ ≤ l → ∀ δ : ℝ, 0 < δ → ∀ B : Finset ℝ, B.Nonempty → (∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) 1) → (∀ k : ℕ, ∀ x ∈ B, ∀ y ∈ B, (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*x⌋)).card = (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*y⌋)).card) → ∀ W : Finset ℕ, W ⊆ Finset.range (m*l) → (∀ k ∈ W, (2 : ℝ)^(β*(r : ℝ)) * ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r))*y⌋)).card : ℝ) ≤ ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r+1))*y⌋)).card : ℝ)) → ∀ (p : ℕ) (μ : ℝ), η*(δ*(2 : ℝ)^(m*l))/(2 : ℝ)^(p+1) ≤ |μ| → |μ| ≤ (δ*(2 : ℝ)^(m*l))/(2 : ℝ)^p → ∀ (T : Finset ℤ) (s : ℤ) (J : Finset ℕ), J ⊆ Finset.range l → (∀ j ∈ Finset.range l, j ∉ J → ∀ z : ℤ, (((T.filter (fun y => (y+s) / (2 : ℤ) ^ (m*(l-j)) = z)).image (fun y => (y+s) / (2 : ℤ) ^ (m*(l-(j+1))))).card : ℝ) ≤ (2 : ℝ) ^ (σ*m)) → ∀ t : ℤ, (2 : ℝ)^(-σ*(m*l))*B.card ≤ ((B.filter (fun y => ⌊μ*y/δ⌋+t ∈ T)).card : ℝ) → ((((W.image (fun k => k+p)) ∩ Finset.range (m*l)) \ (J.biUnion (fun j => Finset.Ico (m*j) (m*(j+1))))).card : ℝ) ≤ e*(m*l) := by
  classical
  obtain ⟨τ, hτ, hτ1, hparameters⟩ := exists_uniform_budget hβ he
    (C := 2) (by norm_num) (fun r => 3*(r : ℝ) + u + 3) (fun _ _ => 0)
  refine ⟨τ, hτ, hτ1, ?_⟩
  intro r hr
  obtain ⟨m₀, hm₀⟩ := hparameters r hr
  refine ⟨m₀, ?_⟩
  intro m hm hm₀m
  obtain ⟨l₀, hl₀pos, hl₀⟩ := hm₀ m hm hm₀m
  refine ⟨l₀, hl₀pos, ?_⟩
  intro σ hσ hστ l hl δ hδ B hB hB01 hreg W hW hheavy p μ hμlo hμhi T s J hJ htree t hmass
  apply capture_of_profile_budget hβ hr hm hB W J
  · intro k hk
    exact hheavy k hk
  · exact estimate hr hm hσ hδ B hB hB01 hreg hμlo hμhi T s J hJ htree t hmass
  · simpa only [add_zero] using hl₀ σ hσ hστ l hl

end Submission.Obl.br3_regular_rounded_affine_bit_capture
