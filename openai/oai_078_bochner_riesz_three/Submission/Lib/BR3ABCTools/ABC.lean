/- Adapted from: here:o088
 Independent weighted ABC and probability helpers. -/

import Mathlib
import ChallengeDeps

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- The weighted, tagged ABC input, with precisely the quantifiers of o088. -/
def WeightedABC : Prop :=
  ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 →
  ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧
  ∀ δ : ℝ, 0 < δ → δ < D →
  ∀ (A : Finset ℝ) (B C : Finset ℕ) (v w ν ω : ℕ → ℝ),
  A.Nonempty →
  (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) →
  (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) →
  (A.card : ℝ) ≤ δ ^ (-a) →
  (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) →
  (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) →
  (∑ j ∈ B, ν j) = 1 → (∑ k ∈ C, ω k) = 1 →
  (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
    ∑ j ∈ B.filter (fun j => |v j-z| ≤ r), ν j ≤ δ ^ (-h) * r ^ b) →
  (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
    ∑ k ∈ C.filter (fun k => |w k-z| ≤ r), ω k ≤ δ ^ (-h) * r ^ g) →
  ∃ k ∈ C, 0 < ω k ∧ ∀ H : Finset (ℝ × ℕ), H ⊆ A.product B →
    δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 →
    δ ^ (-e) * A.card ≤
      ((H.image (fun p => ⌊(p.1 + w k*v p.2)/δ⌋)).card : ℝ)

/-- A candidate model retains the original probability tags and their masses.
No separation of their coordinates is assumed. -/
structure ABCModel (δ a b g h : ℝ) where
  A : Finset ℝ
  B : Finset ℕ
  C : Finset ℕ
  v : ℕ → ℝ
  w : ℕ → ℝ
  ν : ℕ → ℝ
  ω : ℕ → ℝ
  nonempty : A.Nonempty
  unit : ∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1
  sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|
  size : (A.card : ℝ) ≤ δ ^ (-a)
  column_unit : ∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1
  slope_unit : ∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1
  column_prob : (∑ j ∈ B, ν j) = 1
  slope_prob : (∑ k ∈ C, ω k) = 1
  column_nc : ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
    ∑ j ∈ B.filter (fun j => |v j-z| ≤ r), ν j ≤ δ ^ (-h) * r ^ b
  slope_nc : ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
    ∑ k ∈ C.filter (fun k => |w k-z| ≤ r), ω k ≤ δ ^ (-h) * r ^ g

/-- One small projection relation for every positive-mass slope. -/
def ABCModel.Bad {δ a b g h : ℝ} (M : ABCModel δ a b g h) (e : ℝ) : Prop :=
  ∀ k ∈ M.C, 0 < M.ω k → ∃ H : Finset (ℝ × ℕ),
    H ⊆ M.A.product M.B ∧ δ ^ e * M.A.card ≤ ∑ p ∈ H, M.ν p.2 ∧
    ((H.image (fun p => ⌊(p.1 + M.w k*M.v p.2)/δ⌋)).card : ℝ) ≤
      δ ^ (-e) * M.A.card

/-- The algebraic input rules out a model with small projections. Halving its
gain leaves room for fixed factors in geometric extraction. -/
theorem WeightedABC.no_bad_models (hABC : WeightedABC)
    {a b g : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha : a < 1)
    (hbg : a - b < g) (hg : g ≤ 1) :
    ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ D ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < D → ∀ M : ABCModel δ a b g h, ¬ M.Bad e := by
  obtain ⟨e, h, D, he, hh, hD, hexp⟩ := hABC a b g hb hba ha hbg hg
  refine ⟨e / 2, h, min D 1, by positivity, hh, lt_min hD one_pos,
    min_le_right _ _, ?_⟩
  intro δ hδ hδD M hbad
  have hδ1 : δ < 1 := hδD.trans_le (min_le_right _ _)
  obtain ⟨k, hk, hkpos, hkexp⟩ := hexp δ hδ (hδD.trans_le (min_le_left _ _))
    M.A M.B M.C M.v M.w M.ν M.ω M.nonempty M.unit M.sep M.size
    M.column_unit M.slope_unit M.column_prob M.slope_prob M.column_nc M.slope_nc
  obtain ⟨H, hH, hmass, hsmall⟩ := hbad k hk hkpos
  have hmass' : δ ^ e * M.A.card ≤ ∑ p ∈ H, M.ν p.2 :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith))
      (Nat.cast_nonneg _)).trans hmass
  have hlarge := hkexp H hH hmass'
  have hA : (0 : ℝ) < M.A.card := Nat.cast_pos.mpr M.nonempty.card_pos
  have hstrict : δ ^ (-(e / 2)) * M.A.card < δ ^ (-e) * M.A.card :=
    mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow_of_exponent_gt hδ hδ1 (by linarith)) hA
  exact (not_lt_of_ge (hlarge.trans hsmall)) hstrict

/-- The deficiency range is exactly the admissible ABC range. -/
theorem core_abc_parameters {s d γ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hsd : s < d) (hd : d < 2 - s)
    (hγ : 0 < γ) (hγd : γ ≤ (d - s) / 2) (hγs : γ ≤ s / 2) :
    let t := (d + s) / 2 - γ
    let b := d - t
    0 < b ∧ b ≤ t ∧ t < 1 ∧ t - b < s ∧ s ≤ 1 := by
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Strictly slackened exponents absorb small population and input losses,
including at either equality boundary of the small-deficiency tests. -/
theorem core_abc_parameters_with_slack {s d γ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hsd : s < d) (hd : d < 2 - s)
    (hγ : 0 < γ) (hγd : γ ≤ (d - s) / 2) (hγs : γ ≤ s / 2) :
    let t := (d + s) / 2 - γ
    let b := d - t
    ∃ τ : ℝ, 0 < τ ∧ 0 < b - τ ∧ b - τ < t + τ ∧ t + τ < 1 ∧
      t + τ - (b - τ) < s - τ ∧ 0 < s - τ ∧ s - τ < 1 := by
  dsimp
  obtain ⟨hb, hbt, ht1, hmargin, hsle⟩ :=
    core_abc_parameters hs hs1 hsd hd hγ hγd hγs
  have hp : 0 < min (min ((1 - ((d + s) / 2 - γ)) / 4)
      ((d - ((d + s) / 2 - γ)) / 4)) (min (s / 4) (γ / 4)) :=
    lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))
  obtain ⟨τ, hτ, hτlt⟩ := exists_between hp
  have hτ1 := ((lt_min_iff.mp hτlt).1 |> lt_min_iff.mp).1
  have hτb := ((lt_min_iff.mp hτlt).1 |> lt_min_iff.mp).2
  have hτs := ((lt_min_iff.mp hτlt).2 |> lt_min_iff.mp).1
  have hτγ := ((lt_min_iff.mp hτlt).2 |> lt_min_iff.mp).2
  exact ⟨τ, hτ, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

/-- The precise five inequalities required by the weighted ABC input. -/
def ABCAdmissible (a b g : ℝ) : Prop :=
  0 < b ∧ b ≤ a ∧ a < 1 ∧ a - b < g ∧ g ≤ 1

/-- The two coupled recurrences use both orders of the longitudinal and direction
exponents. The two small-deficiency tests give their respective admissibility. -/
theorem both_core_abc_parameters_with_slack {s d γ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hsd : s < d) (hd : d < 2 - s)
    (hγ : 0 < γ) (hγd : γ ≤ (d - s) / 2) (hγs : γ ≤ s / 2) :
    let t := (d + s) / 2 - γ
    let b := d - t
    ∃ τ : ℝ, 0 < τ ∧ ABCAdmissible (t + τ) (b - τ) (s - τ) ∧
      ABCAdmissible (t + τ) (s - τ) (b - τ) := by
  obtain ⟨τ, hτ, hb, hba, ha, hbg, hg0, hg1⟩ :=
    core_abc_parameters_with_slack hs hs1 hsd hd hγ hγd hγs
  refine ⟨τ, hτ, ⟨hb, hba.le, ha, hbg, hg1.le⟩, ?_⟩
  dsimp [ABCAdmissible]
  exact ⟨hg0, by linarith, ha, by linarith, by linarith⟩

end Submission.Lib.BR3ABCTools
