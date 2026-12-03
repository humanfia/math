/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/NestedSurpriseComparison.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 09247aba8a53bc8a95d11450f9fefc0e4d1fc9f0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/NestedSurpriseComparison.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 15145930e5d939eca14954e20d72b27aa0c3a011.
Source: Submission/Obl/br3_transport_of_cap_bounds/NestedSurpriseComparison.lean. Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalSurpriseComparison

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3Homogenization.FiniteObservations (surprise)
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

private lemma surprisal_canonical {Ω A : Type*} [Fintype Ω] [dA : DecidableEq A]
    (p : Ω → ℝ) (x : Ω → A) (ω : Ω) :
    observationSurprisal p x ω =
      @observationSurprisal Ω A _ (fun a b => Classical.propDecidable (a = b)) p x ω := by
  have heq : dA = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases heq
  rfl

/-- Conditional table entropy is independent of its equality deciders.
Fix them explicitly when finite image subtypes introduce local deciders. -/
theorem obsConditional_canonical {Ω A B : Type*} [Fintype Ω]
    [dA : DecidableEq A] [dB : DecidableEq B] (p : Ω → ℝ) (x : Ω → A) (y : Ω → B) :
    Obs.condEnt p x y = @Obs.condEnt Ω _ A B
      (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) p x y := by
  have hA : dA = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  have hB : dB = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hA
  cases hB
  rfl

private lemma surprisal_congr_partitions {Ω A B : Type*}
    [Fintype Ω] [DecidableEq A] [DecidableEq B]
    (p : Ω → ℝ) (x : Ω → A) (y : Ω → B)
    (hpart : ∀ ω ω', x ω' = x ω ↔ y ω' = y ω) (ω : Ω) :
    observationSurprisal p x ω = observationSurprisal p y ω := by
  unfold observationSurprisal
  apply congrArg (fun r : ℝ => -Real.log r)
  unfold fiberMass
  apply sum_congr rfl
  intro ω' _
  by_cases h : x ω' = x ω
  · simp only [h, (hpart ω ω').mp h, ite_true]
  · have hy : ¬y ω' = y ω := fun hy => h ((hpart ω ω').mpr hy)
    simp only [h, hy, ite_false]

private lemma surprisal_nested_joint {Ω P A B : Type*}
    [Fintype Ω] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    (p : Ω → ℝ) (parent : Ω → P) (coarse : Ω → A) (fine : Ω → B)
    (hfactor : Function.FactorsThrough coarse fine) (ω : Ω) :
    observationSurprisal p (fun v => ((parent v, coarse v), fine v)) ω =
      observationSurprisal p (fun v => (parent v, fine v)) ω := by
  apply surprisal_congr_partitions
  intro v v'
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hp, _⟩, hb⟩
    exact ⟨hp, hb⟩
  · rintro ⟨hp, hb⟩
    exact ⟨⟨hp, hfactor hb⟩, hb⟩

/-- For two nested prefix trees, comparing conditional sampled surprises
costs only recovery of their fine and coarse JOINT observations. The
common original parent is retained with no entropy or alphabet charge. -/
theorem normalized_nested_surprise_mean_difference_le
    {Ω P A B A' B' : Type*} [Fintype Ω] [Fintype P]
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (parent : Ω → P)
    (coarse : Ω → A) (fine : Ω → B) (coarse' : Ω → A') (fine' : Ω → B')
    (hfactor : Function.FactorsThrough coarse fine) (hfactor' : Function.FactorsThrough coarse' fine')
    {ε : ℝ} (hell : 0 < Real.log (1 / ε)) :
    (∑ ω, p ω * |surprise ε p (fun v => (parent v, coarse v)) fine ω -
      surprise ε p (fun v => (parent v, coarse' v)) fine' ω|) ≤
      (Obs.condEnt p (fun v => (parent v, fine v)) (fun v => (parent v, fine' v)) +
        Obs.condEnt p (fun v => (parent v, fine' v)) (fun v => (parent v, fine v)) +
        (Obs.condEnt p (fun v => (parent v, coarse v)) (fun v => (parent v, coarse' v)) +
          Obs.condEnt p (fun v => (parent v, coarse' v)) (fun v => (parent v, coarse v)))) /
        Real.log (1 / ε) := by
  let X := fun v => (parent v, fine v)
  let X' := fun v => (parent v, fine' v)
  let Y := fun v => (parent v, coarse v)
  let Y' := fun v => (parent v, coarse' v)
  have heq : (∑ ω, p ω * |surprise ε p Y fine ω - surprise ε p Y' fine' ω|) =
      (∑ ω, p ω * |(observationSurprisal p X ω - observationSurprisal p Y ω) -
        (observationSurprisal p X' ω - observationSurprisal p Y' ω)|) / Real.log (1 / ε) := by
    rw [sum_div]
    apply sum_congr rfl
    intro ω _
    rcases (hp ω).eq_or_lt with hz | hpos
    · simp only [← hz, zero_mul, zero_div]
    · rw [normalized_surprise_eq p hp Y fine ε hpos, normalized_surprise_eq p hp Y' fine' ε hpos]
      unfold conditionalObservationSurprisal
      dsimp only [Y, Y', X, X']
      have hn := surprisal_nested_joint p parent coarse fine hfactor ω
      have hn' := surprisal_nested_joint p parent coarse' fine' hfactor' ω
      simp only [surprisal_canonical] at hn hn' ⊢
      rw [hn, hn', ← sub_div, abs_div, abs_of_pos hell]
      ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ hell.le
  calc
    _ ≤ ∑ ω, p ω * (|observationSurprisal p X ω - observationSurprisal p X' ω| +
        |observationSurprisal p Y ω - observationSurprisal p Y' ω|) := by
      apply sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (hp ω)
      convert abs_sub (observationSurprisal p X ω - observationSurprisal p X' ω)
        (observationSurprisal p Y ω - observationSurprisal p Y' ω) using 1 <;> ring
    _ = (∑ ω, p ω * |observationSurprisal p X ω - observationSurprisal p X' ω|) +
        ∑ ω, p ω * |observationSurprisal p Y ω - observationSurprisal p Y' ω| := by
      simp only [mul_add, sum_add_distrib]
    _ ≤ _ := add_le_add (observationSurprisal_mean_difference_le p hp X X')
      (observationSurprisal_mean_difference_le p hp Y Y')

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
