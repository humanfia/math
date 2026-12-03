/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoarseDisintegration.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.LocalScores
import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalMixture

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_isotropic_uniform_rate_gap

noncomputable def coarseMass {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) : ℝ :=
  fiberMass (Function.uncurry F.p) (coarseObservation N (ρ ^ b) F.V F.A₀ F.c) q

noncomputable def positiveCoarseCells {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) :
    Finset (CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) :=
  univ.filter (fun q => 0 < coarseMass F N q)

abbrev PositiveCoarseCell {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) := ↥(positiveCoarseCells F N)

theorem positiveCoarseCell_pos {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (q : PositiveCoarseCell F N) :
    0 < coarseMass F N q.val := (mem_filter.mp q.property).2

theorem positiveCoarseCells_sum {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) :
    (∑ q : PositiveCoarseCell F N, coarseMass F N q.val) = 1 := by
  classical
  rw [Finset.sum_coe_sort]
  exact positive_conditional_cells_sum (Function.uncurry F.p)
    (fun ω => F.nonneg ω.1 ω.2)
    (by rw [Fintype.sum_prod_type]; exact F.prob)
    (coarseObservation N (ρ ^ b) F.V F.A₀ F.c)

noncomputable def positiveConditionalAperture {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hba : b ≤ a)
    (N : ℕ) (q : PositiveCoarseCell F N) :
    SupportedApertureData ρ (t - dyadicTimeDepth ρ N)
      ((a - b) + (t - dyadicTimeDepth ρ N)) :=
  conditionalLocalAperture F hρ hρ1 hba N q.val (positiveCoarseCell_pos F N q)

theorem positiveConditionalAperture_mixture {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hba : b ≤ a)
    (N : ℕ) (i : Fin F.n) :
    (∑ q : PositiveCoarseCell F N, coarseMass F N q.val *
      (∑ j, (positiveConditionalAperture F hρ hρ1 hba N q).p i j)) = F.μ i := by
  classical
  let C := coarseObservation N (ρ ^ b) F.V F.A₀ F.c
  let g := fun q => coarseMass F N q *
    (∑ j, Obs.condLaw (Function.uncurry F.p) C q (i, j))
  change (∑ q : PositiveCoarseCell F N, g q.val) = F.μ i
  rw [Finset.sum_coe_sort]
  have hout (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c)
      (hq : q ∉ positiveCoarseCells F N) : coarseMass F N q = 0 := by
    have hnonneg := fiberMass_nonneg (Function.uncurry F.p) C
      (fun ω => F.nonneg ω.1 ω.2) q
    have hnot : ¬0 < coarseMass F N q := by
      intro h
      exact hq (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact le_antisymm (le_of_not_gt hnot) hnonneg
  rw [sum_subset (subset_univ (positiveCoarseCells F N))
    (fun q _ hq => by dsimp [g]; rw [hout q hq, zero_mul])]
  exact (conditional_particle_mixture F.p F.nonneg C i).trans (F.row i).symm

/-- Average all actual conditional local scores on positive cells. The
zero-mass fibers are omitted without changing either side. -/
theorem positiveConditionalAperture_score_average {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hba : b ≤ a)
    (N : ℕ) :
    let p := Function.uncurry F.p
    let C := coarseObservation N (ρ ^ b) F.V F.A₀ F.c
    (∑ q : PositiveCoarseCell F N, coarseMass F N q.val *
      let G := positiveConditionalAperture F hρ hρ1 hba N q
      apertureTableScore γ ρ G.b G.a G.c G.p) =
      apertureWeight γ 0 (a - b) +
        (2 * Obs.condEnt p (fun ω => F.c ω.2) (fun ω => (ω.1, C ω)) -
          Obs.condMutInf p Prod.fst Prod.snd C) / Real.log (1 / ρ) := by
  classical
  dsimp only
  let p := Function.uncurry F.p
  let C := coarseObservation N (ρ ^ b) F.V F.A₀ F.c
  let score := fun q => apertureWeight γ 0 (a - b) +
    (2 * Obs.condEnt (Obs.condLaw p C q) (fun ω => F.c ω.2) Prod.fst -
      Obs.mutInf (Obs.condLaw p C q) Prod.fst Prod.snd) / Real.log (1 / ρ)
  have hs (q : PositiveCoarseCell F N) :
      let G := positiveConditionalAperture F hρ hρ1 hba N q
      apertureTableScore γ ρ G.b G.a G.c G.p = score q.val :=
    conditionalLocalAperture_score F hρ hρ1 hba N q.val (positiveCoarseCell_pos F N q)
  simp_rw [hs]
  rw [Finset.sum_coe_sort (positiveCoarseCells F N) (fun q => coarseMass F N q * score q)]
  have hsum : (∑ q ∈ positiveCoarseCells F N, coarseMass F N q * score q) =
      ∑ q, coarseMass F N q * score q := by
    apply sum_subset (subset_univ _)
    intro q _ hq
    have hn := fiberMass_nonneg p C (fun ω => F.nonneg ω.1 ω.2) q
    have hnot : ¬0 < coarseMass F N q := by
      intro h
      exact hq (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hz : coarseMass F N q = 0 := le_antisymm (le_of_not_gt hnot) hn
    rw [hz, zero_mul]
  rw [hsum]
  have hsurj : Function.Surjective C := by
    intro q
    obtain ⟨ω, _, hω⟩ := mem_image.mp q.property
    exact ⟨ω, Subtype.ext hω⟩
  have hh := conditional_aperture_score_average p (fun ω => F.nonneg ω.1 ω.2)
    (by rw [Fintype.sum_prod_type]; exact F.prob) Prod.fst Prod.snd
    (fun ω => F.c ω.2) C (apertureWeight γ 0 (a - b)) (Real.log (1 / ρ))
  have himage : univ.image C = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨ω, rfl⟩ := hsurj q
    exact mem_image_of_mem _ (mem_univ _)
  rw [himage] at hh
  exact hh

end Submission.Obl.br3_selected_profile_affine_block_laws
