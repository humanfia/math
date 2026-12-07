-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/LikelihoodKeys.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.RefinementLikelihood
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Incidence
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.LikelihoodKeys

open Finset
open Submission.Lib.BR3PacketFinite.Information (fiberMass)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (fm lab lab_key lab_eq_iff)

private theorem fm_congr {Ω K K' : Type*} [Fintype Ω] [DecidableEq K] [DecidableEq K']
    (p : Ω → ℝ) (X : Ω → K) (Y : Ω → K')
    (hXY : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) (ω : Ω) :
    fm p X ω = fm p Y ω := by
  classical
  have h := Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.fiberMass_congr p X Y hXY ω
  unfold fm fiberMass
  unfold Submission.Lib.BR3Transport.fiberMass at h
  convert h using 1 <;> apply Finset.sum_congr rfl <;> intro v hv <;> split_ifs <;> rfl

/-- The fine-support pruning applies to arbitrary key spaces, including the
infinite integer grids of the frozen statement. Only the incidence sample
space is finite. -/
theorem prune {Ω S T U : Type*} [Fintype Ω] [DecidableEq S] [DecidableEq T]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (A : Ω → S) (B : Ω → T) (C : Ω → U)
    (f : T → U) (hf : ∀ ω, C ω = f (B ω))
    {ε q β : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hcoarse : (∑ ω, if fm p (fun v => (A v, C v)) ω < q * fm p C ω
      then p ω else 0) ≤ β) :
    ∃ V : Finset Ω, 1 - β - ε ≤ ∑ ω ∈ V, p ω ∧
      (∀ ω ∈ V, 0 < p ω ∧ ε * q * fm p B ω ≤ fm p (fun v => (A v, B v)) ω) ∧
      ∀ b : T, ε * q * (((V.filter (fun ω => B ω = b)).image A).card : ℝ) ≤ 1 := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · letI := hΩ
    simp at hsum
  · letI := hΩ
    let A' := lab A
    let B' := lab B
    let C' := lab C
    have hAC (ω : Ω) : fm p (fun v => (A' v, C' v)) ω = fm p (fun v => (A v, C v)) ω := by
      exact fm_congr p
        (fun v => (A' v, C' v)) (fun v => (A v, C v))
        (fun ω ω' => by simp only [Prod.mk.injEq, A', C', lab_eq_iff]) ω
    have hAB (ω : Ω) : fm p (fun v => (A' v, B' v)) ω = fm p (fun v => (A v, B v)) ω := by
      exact fm_congr p
        (fun v => (A' v, B' v)) (fun v => (A v, B v))
        (fun ω ω' => by simp only [Prod.mk.injEq, A', B', lab_eq_iff]) ω
    have hC (ω : Ω) : fm p C' ω = fm p C ω := by
      exact fm_congr p C' C
        (fun ω ω' => lab_eq_iff C ω' ω) ω
    have hB (ω : Ω) : fm p B' ω = fm p B ω := by
      exact fm_congr p B' B
        (fun ω ω' => lab_eq_iff B ω' ω) ω
    have href (ω : Ω) : C' ω = C' (B' ω) := by
      apply (lab_eq_iff C _ _).mpr
      rw [hf ω, hf (B' ω), lab_key B ω]
    have hcoarse' : (∑ ω, if fm p (fun v => (A' v, C' v)) ω < q * fm p C' ω
        then p ω else 0) ≤ β := by
      simpa only [hAC, hC] using hcoarse
    obtain ⟨V, hVmass, hVfloor, hVsupport⟩ :=
      RefinementLikelihood.prune_fine_atoms p hp hsum A' B' C' C' href hε hq hcoarse'
    refine ⟨V, hVmass, ?_, ?_⟩
    · intro ω hω
      simpa only [hAB, hB] using hVfloor ω hω
    · intro b
      let W := V.filter (fun ω => B ω = b)
      by_cases hW : W.Nonempty
      · obtain ⟨ω₀, hω₀⟩ := hW
        have hω₀b : B ω₀ = b := (Finset.mem_filter.mp hω₀).2
        have heq : V.filter (fun ω => B' ω = B' ω₀) = W := by
          ext ω
          simp only [Finset.mem_filter, B', lab_eq_iff, hω₀b, W]
        have hbound := hVsupport (B' ω₀)
        rw [heq] at hbound
        have himage : (W.image A').image A = W.image A := by
          rw [Finset.image_image]
          apply Finset.image_congr
          intro ω hω
          exact lab_key A ω
        have hcard : (W.image A).card ≤ (W.image A').card := by
          rw [← himage]
          exact Finset.card_image_le
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (mul_pos hε hq).le).trans hbound
      · have hW0 : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
        change ε * q * ((W.image A).card : ℝ) ≤ 1
        simp [hW0]

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.LikelihoodKeys
