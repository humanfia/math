/-
Adapted from: here:o063
Finite aperture observations and exact scores on the original sample law.
Written in this workspace by x0237; accepted entropy/transport APIs are imported.
-/

import Submission.Lib.BR3RootSupremum
import Submission.Lib.BR3PacketScore.Pushforward

namespace Submission.Lib.BR3ApertureCoherence

set_option maxHeartbeats 400000
open scoped Classical

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3PacketScore (pushTable pushTable_nonneg pushTable_sum)

/-- Pushing an observation onto (particle,label) preserves the exact
particle marginal, for arbitrary finite particle alphabets. -/
theorem pushTable_particle_marginal {Ω I D : Type*}
    [Fintype Ω] [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]
    (p : Ω → ℝ) (T : Ω → I) (obs : Ω → D) (i : I) :
    (∑ j, pushTable p (fun ω => (T ω, obs ω)) (i, j)) =
      Submission.Lib.BR3PacketFinite.Information.fiberMass p T i := by
  classical
  unfold pushTable Submission.Lib.BR3PacketFinite.Information.fiberMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases hi : T ω = i <;> simp [Prod.mk.injEq, hi]

/-- Convert an arbitrary finite column alphabet to the exact frozen finite
aperture type, preserving the original particle indices and coordinates. -/
noncomputable def apertureOfFiniteTable {n : ℕ} {D : Type*} [Fintype D]
    {ρ t L : ℝ} (p : Fin n → D → ℝ) (V A₀ : Fin n → ℂ)
    (b a c : D → ℝ) (r z w : D → ℂ)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
      c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ t ≤ |c j - c k|)
    (hcompat : ∀ i j, 0 < p i j →
      InRectangle (V i) (z j) (r j) (ρ ^ b j) (ρ ^ a j) ∧
      InRectangle (A₀ i + c j • V i) (w j) (r j) (ρ ^ (b j + t)) (ρ ^ (a j + t))) :
    ApertureData ρ t L := by
  let E := (Fintype.equivFin D).symm
  exact
    { n := n
      m := Fintype.card D
      p := fun i j => p i (E j)
      μ := fun i => ∑ j, p i j
      ν := fun j => ∑ i, p i (E j)
      V := V
      A₀ := A₀
      b := b ∘ E
      a := a ∘ E
      c := c ∘ E
      r := r ∘ E
      z := z ∘ E
      w := w ∘ E
      nonneg := fun i j => hp i (E j)
      prob := by simp_rw [E.sum_comp]; exact hprob
      row := fun i => (E.sum_comp (p i)).symm
      col := fun _ => rfl
      norm := hnorm
      shape := fun j => hshape (E j)
      sep := fun j k => hsep (E j) (E k)
      compat := fun i j => hcompat i (E j) }

/-- The finite-alphabet conversion has no score error, including its
conditional entropy of repeated actual times. -/
theorem apertureOfFiniteTable_score {n : ℕ} {D : Type*} [Fintype D]
    {ρ t L γ : ℝ} (p : Fin n → D → ℝ) (V A₀ : Fin n → ℂ)
    (b a c : D → ℝ) (r z w : D → ℂ)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
      c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ t ≤ |c j - c k|)
    (hcompat : ∀ i j, 0 < p i j →
      InRectangle (V i) (z j) (r j) (ρ ^ b j) (ρ ^ a j) ∧
      InRectangle (A₀ i + c j • V i) (w j) (r j) (ρ ^ (b j + t)) (ρ ^ (a j + t))) :
    (apertureOfFiniteTable p V A₀ b a c r z w hp hprob hnorm hshape hsep hcompat).score γ =
      transportScore ρ (fun j => apertureWeight γ (b j) (a j)) p (fun i => ∑ j, p i j) c := by
  rw [ApertureData.score_eq_transportScore]
  let E := (Fintype.equivFin D).symm
  change transportScore ρ (fun j => apertureWeight γ (b (E j)) (a (E j)))
    (fun i j => p i (E j)) (fun i => ∑ j, p i j) (fun j => c (E j)) = _
  exact transportScore_comp_equiv E ρ (fun j => apertureWeight γ (b j) (a j))
    p (fun i => ∑ j, p i j) c

/-- Assemble a genuine aperture from observations on ANY common finite
probability space. Stochastic labels are pushed to (original particle,label),
so they do not become artificial new particles. -/
noncomputable def apertureOfFiniteLaw {Ω D : Type*} [Fintype Ω] [Fintype D]
    {n : ℕ} {ρ t L : ℝ} (p : Ω → ℝ) (T : Ω → Fin n) (obs : Ω → D)
    (V A₀ : Fin n → ℂ) (b a c : D → ℝ) (r z w : D → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
      c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ t ≤ |c j - c k|)
    (hcompat : ∀ ω, 0 < p ω →
      InRectangle (V (T ω)) (z (obs ω)) (r (obs ω)) (ρ ^ b (obs ω)) (ρ ^ a (obs ω)) ∧
      InRectangle (A₀ (T ω) + c (obs ω) • V (T ω)) (w (obs ω)) (r (obs ω))
        (ρ ^ (b (obs ω) + t)) (ρ ^ (a (obs ω) + t))) : ApertureData ρ t L := by
  classical
  let q (i : Fin n) (j : D) : ℝ := pushTable p (fun ω => (T ω, obs ω)) (i, j)
  have hq (i : Fin n) (j : D) : 0 ≤ q i j := pushTable_nonneg hp _ _
  have hqprob : (∑ i, ∑ j, q i j) = 1 := by
    rw [← Fintype.sum_prod_type]
    exact (pushTable_sum p (fun ω => (T ω, obs ω))).trans hprob
  apply apertureOfFiniteTable q V A₀ b a c r z w hq hqprob hnorm hshape hsep
  intro i j hij
  obtain ⟨ω, _, hω⟩ := (sum_pos_iff_of_nonneg
    (fun ω _ => ite_nonneg (hp ω) le_rfl)).mp hij
  by_cases heq : (T ω, obs ω) = (i, j)
  · have hpω : 0 < p ω := by simpa only [ite_eq_left heq] using hω
    have hh := hcompat ω hpω
    simpa only [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2] using hh
  · simp only [ite_eq_right heq] at hω
    exact (lt_irrefl _ hω).elim

/-- The constructed observation keeps exactly the actual original particle
marginal of the common probability space. -/
theorem apertureOfFiniteLaw_particle_marginal {Ω D : Type*} [Fintype Ω] [Fintype D]
    {n : ℕ} {ρ t L : ℝ} (p : Ω → ℝ) (T : Ω → Fin n) (obs : Ω → D)
    (V A₀ : Fin n → ℂ) (b a c : D → ℝ) (r z w : D → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
      c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ t ≤ |c j - c k|)
    (hcompat : ∀ ω, 0 < p ω →
      InRectangle (V (T ω)) (z (obs ω)) (r (obs ω)) (ρ ^ b (obs ω)) (ρ ^ a (obs ω)) ∧
      InRectangle (A₀ (T ω) + c (obs ω) • V (T ω)) (w (obs ω)) (r (obs ω))
        (ρ ^ (b (obs ω) + t)) (ρ ^ (a (obs ω) + t))) (i : Fin n) :
    (apertureOfFiniteLaw p T obs V A₀ b a c r z w hp hprob hnorm hshape hsep hcompat).μ i =
      Submission.Lib.BR3PacketFinite.Information.fiberMass p T i := by
  classical
  change (∑ j, pushTable p (fun ω => (T ω, obs ω)) (i, j)) = _
  unfold pushTable Submission.Lib.BR3PacketFinite.Information.fiberMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases hi : T ω = i <;> simp [Prod.mk.injEq, hi]

/-- The constructed aperture has the exact transport score of the original
finite observation table. -/
theorem apertureOfFiniteLaw_score {Ω D : Type*} [Fintype Ω] [Fintype D]
    {n : ℕ} {ρ t L γ : ℝ} (p : Ω → ℝ) (T : Ω → Fin n) (obs : Ω → D)
    (V A₀ : Fin n → ℂ) (b a c : D → ℝ) (r z w : D → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
      c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ t ≤ |c j - c k|)
    (hcompat : ∀ ω, 0 < p ω →
      InRectangle (V (T ω)) (z (obs ω)) (r (obs ω)) (ρ ^ b (obs ω)) (ρ ^ a (obs ω)) ∧
      InRectangle (A₀ (T ω) + c (obs ω) • V (T ω)) (w (obs ω)) (r (obs ω))
        (ρ ^ (b (obs ω) + t)) (ρ ^ (a (obs ω) + t))) :
    (apertureOfFiniteLaw p T obs V A₀ b a c r z w hp hprob hnorm hshape hsep hcompat).score γ =
      transportScore ρ (fun j => apertureWeight γ (b j) (a j))
        (fun i j => pushTable p (fun ω => (T ω, obs ω)) (i, j))
        (fun i => ∑ j, pushTable p (fun ω => (T ω, obs ω)) (i, j)) c := by
  unfold apertureOfFiniteLaw
  apply apertureOfFiniteTable_score

end Submission.Lib.BR3ApertureCoherence
