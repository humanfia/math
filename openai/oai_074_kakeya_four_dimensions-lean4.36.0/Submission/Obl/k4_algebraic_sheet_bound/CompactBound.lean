import Mathlib

namespace Submission.Obl.k4_algebraic_sheet_bound

open Set Filter
open scoped Topology

/-- Sequential bounds for an admissible family over compact parameters give one uniform bound. -/
theorem exists_uniform_bound_of_eventually_bounded
    {A X : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    {K : Set A} (hK : IsCompact K) (admissible : A → X → Prop) (value : X → ℝ)
    (hbound : ∀ p ∈ K, ∀ (u : ℕ → A) (x : ℕ → X),
      (∀ j, u j ∈ K) → (∀ j, admissible (u j) (x j)) →
      Tendsto u atTop (𝓝 p) → ∃ C : ℝ, ∀ᶠ j in atTop, value (x j) ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ x : X, admissible p x → value x ≤ C := by
  by_contra h
  push Not at h
  have hex (j : ℕ) : ∃ p ∈ K, ∃ x : X, admissible p x ∧ (j : ℝ) + 1 < value x :=
    h ((j : ℝ) + 1) (by positivity)
  choose p hp x hx hlarge using hex
  obtain ⟨a, ha, φ, hφ, hu⟩ := hK.tendsto_subseq hp
  obtain ⟨C, hC⟩ := hbound a ha (p ∘ φ) (x ∘ φ)
    (fun j => hp (φ j)) (fun j => hx (φ j)) hu
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨j, hjC, hjN⟩ := (hC.and (eventually_ge_atTop N)).exists
  have hjlarge : (N : ℝ) ≤ φ j := by exact_mod_cast hjN.trans (hφ.id_le j)
  have := hlarge (φ j)
  change value (x (φ j)) ≤ C at hjC
  linarith

end Submission.Obl.k4_algebraic_sheet_bound
