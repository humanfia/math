/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoarseKernels.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoarseDisintegration
import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Fill a zero coarse fiber with the original particle marginal. Its
coarse weight is zero, so this normalization preserves every mixture. -/
noncomputable def coarseParticleLaw {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) (i : Fin F.n) : ℝ :=
  if 0 < coarseMass F N q then
    ∑ j, Obs.condLaw (Function.uncurry F.p)
      (coarseObservation N (ρ ^ b) F.V F.A₀ F.c) q (i, j)
  else F.μ i

theorem coarseMass_nonneg {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) : 0 ≤ coarseMass F N q :=
  fiberMass_nonneg (Function.uncurry F.p)
    (coarseObservation N (ρ ^ b) F.V F.A₀ F.c) (fun ω => F.nonneg ω.1 ω.2) q

theorem coarseMass_eq_zero {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c)
    (hq : ¬0 < coarseMass F N q) : coarseMass F N q = 0 :=
  le_antisymm (le_of_not_gt hq) (coarseMass_nonneg F N q)

theorem coarseParticleLaw_nonneg {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) (i : Fin F.n) :
    0 ≤ coarseParticleLaw F N q i := by
  classical
  unfold coarseParticleLaw
  split_ifs
  · exact sum_nonneg fun j _ => Obs.condLaw_nonneg (P := Function.uncurry F.p)
      (fun ω => F.nonneg ω.1 ω.2) _ _ _
  · rw [F.row]
    exact sum_nonneg fun j _ => F.nonneg i j

theorem coarseParticleLaw_sum {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) :
    (∑ i, coarseParticleLaw F N q i) = 1 := by
  classical
  unfold coarseParticleLaw
  split_ifs with hq
  · simpa only [Fintype.sum_prod_type] using
      Obs.sum_condLaw (P := Function.uncurry F.p)
        (coarseObservation N (ρ ^ b) F.V F.A₀ F.c) hq.ne'
  · simpa only [F.row] using F.prob

theorem coarseParticleLaw_mixture {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (i : Fin F.n) :
    (∑ q, coarseMass F N q * coarseParticleLaw F N q i) = F.μ i := by
  classical
  have hpoint (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) :
      coarseMass F N q * coarseParticleLaw F N q i =
      coarseMass F N q * (∑ j, Obs.condLaw (Function.uncurry F.p)
        (coarseObservation N (ρ ^ b) F.V F.A₀ F.c) q (i, j)) := by
    unfold coarseParticleLaw
    split_ifs with hq
    · rfl
    · rw [coarseMass_eq_zero F N q hq, zero_mul, zero_mul]
  simp_rw [hpoint]
  exact (conditional_particle_mixture F.p F.nonneg _ i).trans (F.row i).symm

theorem coarseMass_sum {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) : (∑ q, coarseMass F N q) = 1 := by
  change (∑ q, fiberMass (Function.uncurry F.p)
    (coarseObservation N (ρ ^ b) F.V F.A₀ F.c) q) = 1
  rw [conditional_cell_mass_sum, Fintype.sum_prod_type]
  exact F.prob

/-- The coarse mixture table is exactly the pushforward of the original
joint law by (particle, actual coarse cell). -/
theorem coarseParticleLaw_joint {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) :
    (Function.uncurry (fun i q => coarseMass F N q * coarseParticleLaw F N q i)) =
      Obs.push (Function.uncurry F.p)
        (fun ω => (ω.1, coarseObservation N (ρ ^ b) F.V F.A₀ F.c ω)) := by
  classical
  let p := Function.uncurry F.p
  let C := coarseObservation N (ρ ^ b) F.V F.A₀ F.c
  have hp (ω : Fin F.n × Fin F.m) : 0 ≤ p ω := F.nonneg ω.1 ω.2
  have hentry (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c)
      (ω : Fin F.n × Fin F.m) :
      coarseMass F N q * Obs.condLaw p C q ω = if C ω = q then p ω else 0 := by
    by_cases hω : C ω = q
    · subst q
      simp only [Obs.condLaw, ite_true]
      exact (mul_comm _ _).trans (Obs.div_fiberMass_mul hp C ω)
    · simp only [Obs.condLaw, hω, ite_false, mul_zero]
  ext ⟨i, q⟩
  have hleft : coarseMass F N q * coarseParticleLaw F N q i =
      ∑ j, if C (i, j) = q then F.p i j else 0 := by
    unfold coarseParticleLaw
    split_ifs with hq
    · rw [mul_sum]
      exact sum_congr rfl fun j _ => hentry q (i, j)
    · rw [coarseMass_eq_zero F N q hq, zero_mul]
      symm
      apply sum_eq_zero
      intro j _
      have hh := hentry q (i, j)
      rw [coarseMass_eq_zero F N q hq, zero_mul] at hh
      exact hh.symm
  change coarseMass F N q * coarseParticleLaw F N q i = _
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

noncomputable def coarseTimeCenter {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) : ℝ :=
  (q.val.1 : ℝ) / (2 : ℝ) ^ N

theorem coarseTimeCenter_range {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) :
    coarseTimeCenter F N q ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ω, _, hω⟩ := mem_image.mp q.property
  have htime : coarseTimeCenter F N q = dyadicTimeRep N (F.c ω.2) := by
    unfold coarseTimeCenter
    rw [← hω]
    rfl
  rw [htime]
  constructor
  · apply div_nonneg
    · exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (F.time ω.2).1.1 (by positivity))
    · positivity
  · exact (dyadicTimeRep_bounds N (F.c ω.2)).1.trans (F.time ω.2).1.2

theorem coarseTimeCenter_sep {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ)
    (q q' : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c)
    (hne : coarseTimeCenter F N q ≠ coarseTimeCenter F N q') :
    ρ ^ dyadicTimeDepth ρ N ≤ |coarseTimeCenter F N q - coarseTimeCenter F N q'| := by
  have hqne : q.val.1 ≠ q'.val.1 := by
    intro h
    exact hne (by simp only [coarseTimeCenter, h])
  have hgap : (1 : ℝ) ≤ |(q.val.1 : ℝ) - (q'.val.1 : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hqne)
  rw [dyadicTimeDepth_width hρ hρ1]
  unfold coarseTimeCenter dyadicTimeWidth
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ N), ← one_div]
  exact div_le_div_of_nonneg_right hgap (by positivity)

end Submission.Obl.br3_selected_profile_affine_block_laws
