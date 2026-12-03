/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicKernels.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicConditional
import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalMixture
import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

attribute [local instance] anisotropicObservationDecidableEq

noncomputable def anisoMass {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) (q : AnisoCell F N d) : ℝ :=
  fiberMass (Function.uncurry F.p) (anisoObservation F N d) q

/-- Fill a zero coarse fiber with the original particle marginal. Its
coarse weight is zero, so this normalization preserves every mixture. -/
noncomputable def anisoParticleLaw {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) (i : Fin F.n) : ℝ :=
  if 0 < anisoMass F N d q then
    ∑ j, Obs.condLaw (Function.uncurry F.p)
      (anisoObservation F N d) q (i, j)
  else F.μ i

theorem anisoMass_nonneg {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) : 0 ≤ anisoMass F N d q :=
  fiberMass_nonneg (Function.uncurry F.p)
    (anisoObservation F N d) (fun ω => F.nonneg ω.1 ω.2) q

theorem anisoMass_eq_zero {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d)
    (hq : ¬0 < anisoMass F N d q) : anisoMass F N d q = 0 :=
  le_antisymm (le_of_not_gt hq) (anisoMass_nonneg F N d q)

theorem anisoParticleLaw_nonneg {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) (i : Fin F.n) :
    0 ≤ anisoParticleLaw F N d q i := by
  classical
  unfold anisoParticleLaw
  split_ifs
  · exact sum_nonneg fun j _ => Obs.condLaw_nonneg (P := Function.uncurry F.p)
      (fun ω => F.nonneg ω.1 ω.2) _ _ _
  · rw [F.row]
    exact sum_nonneg fun j _ => F.nonneg i j

theorem anisoParticleLaw_sum {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) :
    (∑ i, anisoParticleLaw F N d q i) = 1 := by
  classical
  unfold anisoParticleLaw
  split_ifs with hq
  · simpa only [Fintype.sum_prod_type] using
      Obs.sum_condLaw (P := Function.uncurry F.p)
        (anisoObservation F N d) hq.ne'
  · simpa only [F.row] using F.prob

theorem anisoParticleLaw_mixture {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) (i : Fin F.n) :
    (∑ q, anisoMass F N d q * anisoParticleLaw F N d q i) = F.μ i := by
  classical
  have hpoint (q : AnisoCell F N d) :
      anisoMass F N d q * anisoParticleLaw F N d q i =
      anisoMass F N d q * (∑ j, Obs.condLaw (Function.uncurry F.p)
        (anisoObservation F N d) q (i, j)) := by
    unfold anisoParticleLaw
    split_ifs with hq
    · rfl
    · rw [anisoMass_eq_zero F N d q hq, zero_mul, zero_mul]
  simp_rw [hpoint]
  exact (conditional_particle_mixture F.p F.nonneg _ i).trans (F.row i).symm

theorem anisoMass_sum {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) : (∑ q, anisoMass F N d q) = 1 := by
  change (∑ q, fiberMass (Function.uncurry F.p)
    (anisoObservation F N d) q) = 1
  rw [conditional_cell_mass_sum, Fintype.sum_prod_type]
  exact F.prob

/-- The coarse mixture table is exactly the pushforward of the original
joint law by (particle, actual coarse cell). -/
theorem anisoParticleLaw_joint {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) :
    (Function.uncurry (fun i q => anisoMass F N d q * anisoParticleLaw F N d q i)) =
      Obs.push (Function.uncurry F.p)
        (fun ω => (ω.1, anisoObservation F N d ω)) := by
  classical
  let p := Function.uncurry F.p
  let C := anisoObservation F N d
  have hp (ω : Fin F.n × Fin F.m) : 0 ≤ p ω := F.nonneg ω.1 ω.2
  have hentry (q : AnisoCell F N d)
      (ω : Fin F.n × Fin F.m) :
      anisoMass F N d q * Obs.condLaw p C q ω = if C ω = q then p ω else 0 := by
    by_cases hω : C ω = q
    · subst q
      simp only [Obs.condLaw, ite_true]
      exact (mul_comm _ _).trans (Obs.div_fiberMass_mul hp C ω)
    · simp only [Obs.condLaw, hω, ite_false, mul_zero]
  ext ⟨i, q⟩
  have hleft : anisoMass F N d q * anisoParticleLaw F N d q i =
      ∑ j, if C (i, j) = q then F.p i j else 0 := by
    unfold anisoParticleLaw
    split_ifs with hq
    · rw [mul_sum]
      exact sum_congr rfl fun j _ => hentry q (i, j)
    · rw [anisoMass_eq_zero F N d q hq, zero_mul]
      symm
      apply sum_eq_zero
      intro j _
      have hh := hentry q (i, j)
      rw [anisoMass_eq_zero F N d q hq, zero_mul] at hh
      exact hh.symm
  change anisoMass F N d q * anisoParticleLaw F N d q i = _
  rw [hleft]
  unfold Obs.push fiberMass
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · apply sum_congr rfl
    intro j _
    simp only [Prod.mk.injEq, true_and]
    rfl
  · intro k _ hki
    simp only [Prod.mk.injEq, hki, false_and, ite_false, sum_const_zero]
  · simp

variable {γ ρ t L b a : ℝ}

theorem anisoParticleLaw_eq (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) (hq : 0 < anisoMass F N d q) :
    anisoParticleLaw F N d q = anisoConditionalParticle F N d q := by
  funext i
  simp only [anisoParticleLaw, hq, ite_true]
  rfl

theorem anisoTimeCenter_range (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) : anisoTimeCenter F N d q ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ω, _, hω⟩ := mem_image.mp q.property
  have htime : anisoTimeCenter F N d q = dyadicTimeRep N (F.c ω.2) := by
    unfold anisoTimeCenter
    rw [← hω]
    rfl
  rw [htime]
  constructor
  · apply div_nonneg
    · exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (F.time ω.2).1.1 (by positivity))
    · positivity
  · exact (dyadicTimeRep_bounds N (F.c ω.2)).1.trans (F.time ω.2).1.2

theorem anisoTimeCenter_sep (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (N : ℕ) (d : ℝ) (q q' : AnisoCell F N d)
    (hne : anisoTimeCenter F N d q ≠ anisoTimeCenter F N d q') :
    ρ ^ dyadicTimeDepth ρ N ≤ |anisoTimeCenter F N d q - anisoTimeCenter F N d q'| := by
  have hqne : q.val.1.1 ≠ q'.val.1.1 := by
    intro h
    exact hne (by simp only [anisoTimeCenter, h])
  have hgap : (1 : ℝ) ≤ |(q.val.1.1 : ℝ) - (q'.val.1.1 : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hqne)
  rw [dyadicTimeDepth_width hρ hρ1]
  unfold anisoTimeCenter dyadicTimeWidth
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ N), ← one_div]
  exact div_le_div_of_nonneg_right hgap (by positivity)

end Submission.Obl.br3_selected_profile_affine_block_laws
