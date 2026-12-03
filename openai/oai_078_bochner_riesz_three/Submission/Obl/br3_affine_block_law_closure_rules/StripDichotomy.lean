import Submission.Obl.br3_affine_block_law_closure_rules.BlockSequences
import Submission.Obl.br3_affine_block_law_closure_rules.TiedInterface

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Filter
open scoped Topology

/-- A line strip in determinant coordinates, with its direction normalized
in the maximum norm. -/
structure UnitParameterStrip where
  u : ℝ
  v : ℝ
  c : ℝ
  normalized : max |u| |v| = 1

theorem UnitParameterStrip.u_bound (L : UnitParameterStrip) : |L.u| ≤ 1 := by
  rw [← L.normalized]
  exact le_max_left _ _

theorem UnitParameterStrip.v_bound (L : UnitParameterStrip) : |L.v| ≤ 1 := by
  rw [← L.normalized]
  exact le_max_right _ _

namespace GroupedBlockLaw

noncomputable def stripMass {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ) (w : ℝ) (L : UnitParameterStrip) : ℝ :=
  ∑ k ∈ univ.filter (fun k => |L.v * D.g k - L.u * D.e k - L.c| ≤ w), D.ν k

end GroupedBlockLaw

/-- At one fixed positive depth, a strip has subpower mass in block laws
with arbitrarily small loss and precision. -/
def StripFamily {n : ℕ} (r : Fin 4 → Fin n) (A : Fin n → ℝ) (s σ t : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ ρ₁ : ℝ, 0 < ρ₁ → ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧
    ∃ D : GroupedBlockLaw r A s σ ρ κ, ∃ L : UnitParameterStrip, ρ ^ κ ≤ D.stripMass (ρ ^ t) L

abbrev TiedStripFamily (x q z s σ t : ℝ) := StripFamily tiedGroups ![x, q, z] s σ t

/-- Uniform power decay for every fixed strip width on the original
parameter population of a fixed block sequence. -/
def NoStripSequence {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (S : BlockLawSequence r A s σ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ L : UnitParameterStrip,
    (S.law j).stripMass (S.ρ j ^ t) L < S.ρ j ^ c

/-- Failure of every concentrating strip family supplies the no-strip
alternative on ANY fixed vanishing-loss block sequence. No maximal-strip
choice or extra precision subsequence is needed. -/
theorem noStripSequence_of_no_family {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (S : BlockLawSequence r A s σ) (H : ∀ t : ℝ, 0 < t → ¬ StripFamily r A s σ t) :
    NoStripSequence S := by
  intro t ht
  have hf := H t ht
  unfold StripFamily at hf
  push_neg at hf
  obtain ⟨κ, hκ, ρ₀, hρ₀, hbad⟩ := hf
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [S.loss_limit.eventually (gt_mem_nhds hκ),
    S.precision_limit.eventually (gt_mem_nhds hρ₀)] with j hκj hρj
  intro L
  have hρ1 : S.ρ j ≤ 1 := (S.precision_half j).trans (by norm_num)
  exact hbad (S.ρ j) (S.precision_pos j) hρj
    ((S.law j).weakenLoss (S.precision_pos j) hρ1 hκj.le) L

theorem strip_dichotomy {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (S : BlockLawSequence r A s σ) :
    (∃ t : ℝ, 0 < t ∧ StripFamily r A s σ t) ∨ NoStripSequence S := by
  classical
  by_cases H : ∃ t : ℝ, 0 < t ∧ StripFamily r A s σ t
  · exact Or.inl H
  · apply Or.inr (noStripSequence_of_no_family S ?_)
    intro t ht hfamily
    exact H ⟨t, ht, hfamily⟩

end Submission.Obl.br3_affine_block_law_closure_rules
