/-
Adapted from: here:o071

Finite pair cap helpers written by session x0270 on o071;
PairInformation was written by session x0303 (commit d13489b).
The library form has no dependency on any obligation module.
-/

import Submission.Obl.br3_pair_intersection_information.PairGeometry
import Submission.Obl.br3_pair_intersection_information.PairInformation
import Submission.Obl.br3_pair_intersection_information.RootInformation

namespace Submission.Obl.br3_pair_intersection_information

open Finset
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3Transport
open scoped Classical

lemma copyMass_positive_support {γ ρ a : ℝ} (F : PairCapData γ ρ a)
    (i : Fin F.n) (j k : Fin F.m) (hij : 0 < copyMass F.p F.μ i j k) :
    0 < F.p i j ∧ 0 < F.p i k := by
  constructor
  · by_contra hh
    have hz : F.p i j = 0 := le_antisymm (le_of_not_gt hh) (F.nonneg i j)
    simp [copyMass, hz] at hij
  · by_contra hh
    have hz : F.p i k = 0 := le_antisymm (le_of_not_gt hh) (F.nonneg i k)
    simp [copyMass, hz] at hij

/-- Exact pair-intersection information estimate, before absorbing the
fixed cover constant into the requested tolerance. -/
theorem pair_intersection_information_bound {γ ρ a : ℝ} (F : PairCapData γ ρ a)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a) (v : Fin F.m → Fin F.m → ℝ)
    (hv : ∀ j k, 0 ≤ v j k ∧ v j k ≤ a ∧
      ρ ^ (v j k) = max (ρ ^ a) |(F.r k * star (F.r j)).im|) :
    2 * a - (1 + γ) * (∑ j, ∑ k, pairLaw F.p F.μ j k * v j k) - F.h -
      Real.log 4096 / Real.log (1 / ρ) ≤ pairParticleInfo F.p F.μ / Real.log (1 / ρ) := by
  let q (i : Fin F.n) (jk : Fin F.m × Fin F.m) : ℝ := copyMass F.p F.μ i jk.1 jk.2
  let ν (jk : Fin F.m × Fin F.m) : ℝ := pairLaw F.p F.μ jk.1 jk.2
  let w (jk : Fin F.m × Fin F.m) : ℝ := 2 * a - (1 + γ) * v jk.1 jk.2
  let cap (jk : Fin F.m × Fin F.m) : Finset (Fin F.n) :=
    univ.filter fun i => 0 < F.p i jk.1 ∧ 0 < F.p i jk.2
  have hq (i : Fin F.n) (jk : Fin F.m × Fin F.m) : 0 ≤ q i jk :=
    copyMass_nonneg F.nonneg F.row i jk.1 jk.2
  have hrow (i : Fin F.n) : F.μ i = ∑ jk, q i jk := by
    simp only [q, Fintype.sum_prod_type, sum_copyMass_right F.nonneg F.row, F.row]
  have hcol (jk : Fin F.m × Fin F.m) : ν jk = ∑ i, q i jk := rfl
  have hqprob : (∑ i, ∑ jk, q i jk) = 1 := by
    simp_rw [← hrow, F.row]
    exact F.prob
  have hcap (jk : Fin F.m × Fin F.m) :
      ∑ i ∈ cap jk, F.μ i ≤ 4096 * ρ ^ (w jk - F.h) :=
    pair_support_intersection_mass F hρ hρ1 ha jk.1 jk.2 (v jk.1 jk.2)
      (hv jk.1 jk.2).1 (hv jk.1 jk.2).2.1 (hv jk.1 jk.2).2.2
  have hs := score_le_support_mass_mul q F.μ ν w cap hρ hρ1 (by norm_num : (0 : ℝ) < 4096)
    hq hqprob hrow hcol (fun i jk hij =>
      mem_filter.mpr ⟨mem_univ i, copyMass_positive_support F i jk.1 jk.2 hij⟩) hcap
  have hνsum : (∑ jk, ν jk) = 1 := by
    simpa only [ν, Fintype.sum_prod_type] using pairLaw_prob F.nonneg F.prob F.row F.col
  have hw : (∑ jk, ν jk * w jk) =
      2 * a - (1 + γ) * (∑ j, ∑ k, pairLaw F.p F.μ j k * v j k) := by
    have hp (jk : Fin F.m × Fin F.m) : ν jk * w jk =
        ν jk * (2 * a) - (1 + γ) * (ν jk * v jk.1 jk.2) := by dsimp [w]; ring
    simp_rw [hp]
    rw [sum_sub_distrib, ← sum_mul, hνsum, one_mul, ← mul_sum]
    simp only [ν, Fintype.sum_prod_type]
  have hi : tableInformation q = pairParticleInfo F.p F.μ := by
    rw [tableInformation_eq_sum q hq]
    simp only [← hrow, ← hcol, q, ν, Fintype.sum_prod_type, pairParticleInfo]
  rw [hw, hi] at hs
  linarith

/-- The fixed intersection cover cost vanishes at small precision. Its
threshold is independent even of the upper aspect bound. -/
theorem pair_intersection_information_uniform (γ κ : ℝ) (hκ : 0 < κ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ a : ℝ, 0 ≤ a → ∀ F : PairCapData γ ρ a,
      ∀ v : Fin F.m → Fin F.m → ℝ,
      (∀ j k, 0 ≤ v j k ∧ v j k ≤ a ∧
        ρ ^ (v j k) = max (ρ ^ a) |(F.r k * star (F.r j)).im|) →
      2 * a - (1 + γ) * (∑ j, ∑ k, pairLaw F.p F.μ j k * v j k) - F.h - κ ≤
        pairParticleInfo F.p F.μ / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Herr⟩ := exists_precision_threshold (C := Real.log 4096) hκ
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρsmall a ha F v hv
  have hb := pair_intersection_information_bound F hρ
    (hρsmall.trans_le (min_le_right _ _)) ha v hv
  have he := Herr ρ hρ hρsmall
  linarith

end Submission.Obl.br3_pair_intersection_information
