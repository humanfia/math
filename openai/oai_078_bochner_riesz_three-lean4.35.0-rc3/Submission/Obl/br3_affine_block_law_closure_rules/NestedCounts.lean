import Submission.Obl.br3_affine_block_law_closure_rules.DirectionBinBounds
import Submission.Lib.BR3CellCollision.LabelCover

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset
open Submission.Lib.BR3Homogenization
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- The sampled conditional surprise has an exact chain rule for nested
observations, at every positive sample of the original law. -/
theorem nested_surprise_chain {Ω P C E : Type*}
    [Fintype Ω] [Fintype P] [Fintype C] [Fintype E]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → P) (Y : Ω → C) (Z : Ω → E)
    (hnest : ∀ a b, Z a = Z b → Y a = Y b) (ρ : ℝ) (ω : Ω) (hω : 0 < p ω) :
    FiniteObservations.surprise ρ p (fun a => (X a, Y a)) Z ω =
      FiniteObservations.surprise ρ p X Z ω - FiniteObservations.surprise ρ p X Y ω := by
  classical
  have heq := Obs.fiberMass_congr p (fun a => ((X a, Y a), Z a)) (fun a => (X a, Z a))
    (by
      intro a b
      simp only [Prod.mk.injEq]
      constructor
      · intro h; exact ⟨h.1.1, h.2⟩
      · intro h; exact ⟨⟨h.1, hnest b a h.2⟩, h.2⟩) ω
  have hX := Obs.fiberMass_pos hp X hω
  have hXY := Obs.fiberMass_pos hp (fun a => (X a, Y a)) hω
  have hXZ := Obs.fiberMass_pos hp (fun a => (X a, Z a)) hω
  unfold FiniteObservations.surprise Homogenization.conditionalSurprise
  rw [FiniteObservations.table_row, FiniteObservations.table_row, FiniteObservations.table_row]
  simp only [FiniteObservations.table, informationFiberMass_eq_transport]
  rw [heq, Real.log_div hXZ.ne' hXY.ne', Real.log_div hXZ.ne' hX.ne',
    Real.log_div hXY.ne' hX.ne']
  ring

/-- Uniform ORIGINAL bins at a parent and a child control the number of
retained children within each full-pin and coarse-bin fiber. -/
theorem nested_support_count {Ω P C E : Type*}
    [Fintype Ω] [Fintype P] [Fintype C] [Fintype E]
    [DecidableEq P] [DecidableEq C] [DecidableEq E]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → P) (Y : Ω → C) (Z : Ω → E)
    (hnest : ∀ a b, Z a = Z b → Y a = Y b)
    {ρ f₀ f₁ η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (S : Finset Ω)
    (hbin : ∀ ω ∈ S, 0 < p ω →
      |FiniteObservations.surprise ρ p X Y ω - f₀| ≤ η ∧
      |FiniteObservations.surprise ρ p X Z ω - f₁| ≤ η)
    (x : P) (c : C) :
    (((S.filter (fun ω => 0 < p ω ∧ X ω = x ∧ Y ω = c)).image Z).card : ℝ) ≤
      ρ ^ (-(f₁ - f₀ + 2 * η)) := by
  classical
  let T := S.filter (fun ω => 0 < p ω ∧ X ω = x ∧ Y ω = c)
  by_cases hT : T.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hT
    have h₀ := (mem_filter.mp hω₀).2
    have hparent : (X ω₀, Y ω₀) = (x, c) := Prod.ext h₀.2.1 h₀.2.2
    have hpos := (FiniteObservations.table_pos_iff hp (fun a => (X a, Y a)) Z
      (x, c) (Z ω₀)).mpr ⟨ω₀, hparent, rfl, h₀.1⟩
    have hrow := FiniteConditioning.row_pos
      (FiniteObservations.table_nonneg hp (fun a => (X a, Y a)) Z) hpos
    have hcount := FiniteConditioning.support_count
      (FiniteObservations.table_nonneg hp (fun a => (X a, Y a)) Z) hrow (T.image Z)
      (δ := ρ ^ (f₁ - f₀ + 2 * η)) (by
        intro z hz
        obtain ⟨ω, hω, rfl⟩ := mem_image.mp hz
        obtain ⟨hωS, hpω, hx, hy⟩ := mem_filter.mp hω
        have hc := nested_surprise_chain p hp X Y Z hnest ρ ω hpω
        obtain ⟨hb₀, hb₁⟩ := hbin ω hωS hpω
        obtain ⟨hl₀, hu₀⟩ := abs_le.mp hb₀
        obtain ⟨hl₁, hu₁⟩ := abs_le.mp hb₁
        have hchild : (f₁ - f₀ - 2 * η) ≤
            FiniteObservations.surprise ρ p (fun a => (X a, Y a)) Z ω ∧
            FiniteObservations.surprise ρ p (fun a => (X a, Y a)) Z ω ≤
              (f₁ - f₀ - 2 * η) + 4 * η := ⟨by linarith, by linarith⟩
        have hprob := (FiniteObservations.probability_bounds_of_surprise_bin hp hρ hρ1
          (fun a => (X a, Y a)) Z hpω hchild).1
        have hexp : f₁ - f₀ - 2 * η + 4 * η = f₁ - f₀ + 2 * η := by ring
        rw [hexp, hx, hy] at hprob
        exact (le_div_iff₀ hrow).mp hprob)
    have hδ : 0 < ρ ^ (f₁ - f₀ + 2 * η) := Real.rpow_pos_of_pos hρ _
    have h := (le_div_iff₀ hδ).mpr hcount
    simpa only [one_div, Real.rpow_neg hρ.le] using h
  · have hz : T = ∅ := not_nonempty_iff_eq_empty.mp hT
    change ((T.image Z).card : ℝ) ≤ _
    simp only [hz, image_empty, card_empty, Nat.cast_zero]
    exact (Real.rpow_nonneg hρ.le _)

theorem nested_support_total {Ω P C E : Type*}
    [Fintype Ω] [Fintype P] [Fintype C] [Fintype E]
    [DecidableEq P] [DecidableEq C] [DecidableEq E]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → P) (Y : Ω → C) (Z : Ω → E)
    (hnest : ∀ a b, Z a = Z b → Y a = Y b)
    {ρ f₀ f₁ η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (S : Finset Ω)
    (hbin : ∀ ω ∈ S, 0 < p ω →
      |FiniteObservations.surprise ρ p X Y ω - f₀| ≤ η ∧
      |FiniteObservations.surprise ρ p X Z ω - f₁| ≤ η) (x : P) :
    (((S.filter (fun ω => 0 < p ω ∧ X ω = x)).image Z).card : ℝ) ≤
      (((S.filter (fun ω => 0 < p ω ∧ X ω = x)).image Y).card : ℝ) *
        ρ ^ (-(f₁ - f₀ + 2 * η)) := by
  have h := Submission.Lib.BR3CellCollision.Cover.image_card_le_of_fibers
    (S.filter (fun ω => 0 < p ω ∧ X ω = x)) Z Y (fun c => by
      have hc := nested_support_count p hp X Y Z hnest hρ hρ1 S hbin x c
      simpa only [filter_filter, and_assoc] using hc)
  simpa only [mul_comm] using h

end Submission.Obl.br3_affine_block_law_closure_rules
