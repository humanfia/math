/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ShapeSelection.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalApertures

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3CapRoot
open Submission.Obl.br3_isotropic_uniform_rate_gap

noncomputable def depthGridRound (η b₀ x : ℝ) : ℝ :=
  b₀ + η * (⌊(x - b₀) / η⌋₊ : ℝ)

theorem depthGridRound_bounds {η b₀ x : ℝ} (hη : 0 < η) (hx : b₀ ≤ x) :
    b₀ ≤ depthGridRound η b₀ x ∧ depthGridRound η b₀ x ≤ x ∧
      x < depthGridRound η b₀ x + η := by
  have hh := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) hη.le)
  have hl := Nat.lt_floor_add_one ((x - b₀) / η)
  have hu := (le_div_iff₀ hη).mp hh
  have ht := (div_lt_iff₀ hη).mp hl
  dsimp only [depthGridRound]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hη.le (Nat.cast_nonneg _)), by nlinarith, by nlinarith⟩

theorem depthGridRound_mono {η b₀ : ℝ} (hη : 0 < η) :
    Monotone (depthGridRound η b₀) := by
  intro x y hxy
  have hh := Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hxy b₀) hη.le)
  have hh' : (⌊(x - b₀) / η⌋₊ : ℝ) ≤ (⌊(y - b₀) / η⌋₊ : ℝ) := by exact_mod_cast hh
  dsimp only [depthGridRound]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh' hη.le)

/-- A finite shape tag whose alphabet is fixed before all precision and
all finite particle or observation alphabets. -/
noncomputable def boundedShapeIndex (η L b₀ x : ℝ) (hη : 0 < η)
    (hx : x - b₀ ≤ L) : Fin (⌊L / η⌋₊ + 1) :=
  ⟨⌊(x - b₀) / η⌋₊,
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hx hη.le))⟩

theorem conditional_law_tag {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : Ω → ℝ) (tag : Ω → Q) (q : Q) (ω : Ω)
    (hω : 0 < Obs.condLaw p tag q ω) : tag ω = q := by
  unfold Obs.condLaw at hω
  split_ifs at hω with h
  · exact h
  · exact (lt_irrefl _ hω).elim

namespace ApertureObservation

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {ρ t L : ℝ}
  {p : Ω → ℝ} {particle : Ω → Fin n} {V A : Fin n → ℂ}

noncomputable def shapeTag (F : ApertureObservation ρ t L p particle V A)
    {η b₀ : ℝ} (hη : 0 < η) (hb₀ : 0 ≤ b₀) (ht : 0 ≤ t) :
    Ω → Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1) := fun ω =>
  (boundedShapeIndex η L b₀ (F.b (F.label ω)) hη (by
      have hh := F.shape (F.label ω); linarith),
   boundedShapeIndex η L b₀ (F.a (F.label ω)) hη (by
      have hh := F.shape (F.label ω); linarith))

/-- A positive shape cell supplies valid constant rounded depths. -/
theorem shapeTag_valid (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) {η b₀ : ℝ} (hη : 0 < η) (hb₀ : 0 ≤ b₀) (ht : 0 ≤ t)
    (hmin : ∀ j, b₀ ≤ F.b j)
    (q : Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1))
    (hq : 0 < fiberMass p (F.shapeTag hη hb₀ ht) q) :
    b₀ ≤ b₀ + η * (q.1.val : ℝ) ∧
      b₀ + η * (q.1.val : ℝ) ≤ b₀ + η * (q.2.val : ℝ) ∧
      b₀ + η * (q.2.val : ℝ) + t ≤ L := by
  classical
  obtain ⟨ω, _, hω⟩ := (sum_pos_iff_of_nonneg
    (fun ω _ => ite_nonneg (hp ω) le_rfl)).mp hq
  have heq : F.shapeTag hη hb₀ ht ω = q := by
    by_contra h
    simp only [ite_eq_right h] at hω
    exact lt_irrefl _ hω
  rw [← heq]
  change b₀ ≤ depthGridRound η b₀ (F.b (F.label ω)) ∧
    depthGridRound η b₀ (F.b (F.label ω)) ≤ depthGridRound η b₀ (F.a (F.label ω)) ∧
    depthGridRound η b₀ (F.a (F.label ω)) + t ≤ L
  have hshape := F.shape (F.label ω)
  have hb := depthGridRound_bounds hη (hmin (F.label ω))
  have ha := depthGridRound_bounds hη ((hmin (F.label ω)).trans hshape.2.1)
  exact ⟨hb.1, depthGridRound_mono hη hshape.2.1, by linarith [ha.2.1, hshape.2.2.1]⟩

/-- Condition on the shape tag and round the two depths down. All the
other observations on Ω remain available on the same restricted law. -/
noncomputable def selectShape (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) {η b₀ : ℝ} (hη : 0 < η) (hb₀ : 0 ≤ b₀) (ht : 0 ≤ t)
    (hmin : ∀ j, b₀ ≤ F.b j) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (q : Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1))
    (hq : 0 < fiberMass p (F.shapeTag hη hb₀ ht) q) :
    ApertureObservation ρ t L (Obs.condLaw p (F.shapeTag hη hb₀ ht) q) particle V A where
  k := F.k
  label := F.label
  b := fun _ => b₀ + η * (q.1.val : ℝ)
  a := fun _ => b₀ + η * (q.2.val : ℝ)
  c := F.c
  r := F.r
  z := F.z
  w := F.w
  norm := F.norm
  shape := by
    intro j
    have hh := F.shapeTag_valid hp hη hb₀ ht hmin q hq
    exact ⟨hb₀.trans hh.1, hh.2.1, hh.2.2, (F.shape j).2.2.2⟩
  sep := F.sep
  compat := by
    intro ω hω
    have htag := conditional_law_tag p (F.shapeTag hη hb₀ ht) q ω hω
    have hbase := F.compat ω (conditional_law_support p hp _ q ω hω)
    have hb := depthGridRound_bounds hη (hmin (F.label ω))
    have ha := depthGridRound_bounds hη ((hmin (F.label ω)).trans (F.shape _).2.1)
    have hq₁ : b₀ + η * (q.1.val : ℝ) = depthGridRound η b₀ (F.b (F.label ω)) := by
      rw [← htag]; rfl
    have hq₂ : b₀ + η * (q.2.val : ℝ) = depthGridRound η b₀ (F.a (F.label ω)) := by
      rw [← htag]; rfl
    rw [hq₁, hq₂]
    exact ⟨⟨hbase.1.1.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hb.2.1),
      hbase.1.2.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 ha.2.1)⟩,
      hbase.2.1.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (add_le_add hb.2.1 le_rfl)),
      hbase.2.2.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (add_le_add ha.2.1 le_rfl))⟩

/-- Shape selection loses at most twice the shape mesh in score. -/
theorem selectShape_score (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) {η b₀ γ : ℝ} (hη : 0 < η) (hb₀ : 0 ≤ b₀) (ht : 0 ≤ t)
    (hmin : ∀ j, b₀ ≤ F.b j) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (q : Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1))
    (hq : 0 < fiberMass p (F.shapeTag hη hb₀ ht) q) :
    (F.condition hp (F.shapeTag hη hb₀ ht) q).score γ ≤
      (F.selectShape hp hη hb₀ ht hmin hρ hρ1 q hq).score γ + 2 * η := by
  let p' := Obs.condLaw p (F.shapeTag hη hb₀ ht) q
  have hp' := Obs.condLaw_nonneg hp (F.shapeTag hη hb₀ ht) q
  have hp'1 : ∑ ω, p' ω = 1 := Obs.sum_condLaw _ hq.ne'
  have hpoint (ω : Ω) : p' ω * apertureWeight γ (F.b (F.label ω)) (F.a (F.label ω)) ≤
      p' ω * (apertureWeight γ (b₀ + η * (q.1.val : ℝ)) (b₀ + η * (q.2.val : ℝ)) + 2 * η) := by
    by_cases hω : 0 < p' ω
    · have htag := conditional_law_tag p (F.shapeTag hη hb₀ ht) q ω hω
      have hb := depthGridRound_bounds hη (hmin (F.label ω))
      have ha := depthGridRound_bounds hη ((hmin (F.label ω)).trans (F.shape _).2.1)
      have hq₁ : b₀ + η * (q.1.val : ℝ) = depthGridRound η b₀ (F.b (F.label ω)) := by
        rw [← htag]; rfl
      have hq₂ : b₀ + η * (q.2.val : ℝ) = depthGridRound η b₀ (F.a (F.label ω)) := by
        rw [← htag]; rfl
      apply mul_le_mul_of_nonneg_left _ (hp' ω)
      rw [hq₁, hq₂]
      unfold apertureWeight
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + γ)
        (by linarith [hb.2.2] : 0 ≤ depthGridRound η b₀ (F.b (F.label ω)) + η - F.b (F.label ω)),
        mul_nonneg (by linarith : 0 ≤ 1 - γ)
        (by linarith [ha.2.2] : 0 ≤ depthGridRound η b₀ (F.a (F.label ω)) + η - F.a (F.label ω))]
    · have hz : p' ω = 0 := le_antisymm (le_of_not_gt hω) (hp' ω)
      simp [hz]
  have hsum := sum_le_sum (s := univ) (fun ω _ => hpoint ω)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp'1, one_mul] at hsum
  change (∑ ω, p' ω * apertureWeight γ (F.b (F.label ω)) (F.a (F.label ω))) +
      Obs.score p' particle F.label (fun ω => F.c (F.label ω)) / Real.log (1 / ρ) ≤
    (∑ ω, p' ω * apertureWeight γ (b₀ + η * (q.1.val : ℝ)) (b₀ + η * (q.2.val : ℝ))) +
      Obs.score p' particle F.label (fun ω => F.c (F.label ω)) / Real.log (1 / ρ) + 2 * η
  rw [← sum_mul, hp'1, one_mul]
  linarith only [hsum]

end ApertureObservation
end Submission.Obl.br3_selected_profile_affine_block_laws
