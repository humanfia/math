-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/ResampledRootEntropy.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.RootCoarseningCount
import Submission.Lib.BR3PacketCredit.Resampling
import Submission.Lib.BR3PacketScore.ListBound

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace PacketSystem

/-- Actual reverse-coarsening source entropy. Resampling a rounded
root-normal label conditional on the isotropic source cell preserves the
entire old sample and puts every positive source in a derived cap list.
The fixed cover cost is absorbed uniformly before every finite law and
encoding. No supplied faithful-support, source-list or entropy premise. -/
theorem exists_resampled_root_entropy_precision {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, 0 < S.ε → S.ε < min ε₀ 1 →
      ∀ γ g j : ℝ, 0 ≤ j →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
        ((activeRootCap S U z w 0 j).card : ℝ) ≤
          (1 / S.ε) ^ (g - apWeight γ 0 j)) →
      ∀ {Ω Q P : Type} [Fintype Ω] [Fintype Q] [DecidableEq Q] [DecidableEq P]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [MeasurableSpace Q] [MeasurableSingletonClass Q]
        (p : Ω → ℝ) (atom : Ω → Fin S.n) (cell : Fin S.n → P) (old : Ω → Q)
        (decode : Q → Cut.RootNormalLabel) (frame : Ω → E2 →ₗᵢ[ℝ] E2),
        (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 →
        (∀ ω, 0 < p ω → S.co (atom ω) ≠ 0) →
        (∀ i i', cell i = cell i' →
          Cut.rootGridKey (S.ε ^ j) (S.V i) (S.X i) =
            Cut.rootGridKey (S.ε ^ j) (S.V i') (S.X i')) →
        (∀ ω, 0 < p ω → decode (old ω) = Cut.rootNormalLabel (S.ε ^ j) (frame ω)
          (Cut.rootGridKey (S.ε ^ j) (S.V (atom ω)) (S.X (atom ω)))) →
        let q := fun z : Ω × Q => Submission.Lib.BR3PacketCredit.resampledLaw p
          (fun ω => cell (atom ω)) old z.1 z.2
        conditional (tableMeasure q) (fun z => atom z.1) Prod.snd ≤
          (g - (1 - γ) * j + η) * S.ℓ := by
  classical
  obtain ⟨ε₀, hε₀, hlog⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := Real.log 625) hη
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hε hsmall γ g j hj hcount Ω Q P _ _ _ _ _ _ _ _ p atom cell old decode frame hp hsum
    hsource hcell hdecode
  dsimp only
  let q := fun z : Ω × Q => Submission.Lib.BR3PacketCredit.resampledLaw p
    (fun ω => cell (atom ω)) old z.1 z.2
  have hspec := Submission.Lib.BR3PacketCredit.resampledLaw_spec p (fun ω => cell (atom ω)) old hp
  have hq : ∀ z, 0 ≤ q z := fun z => hspec.1 z.1 z.2
  have hqsum : ∑ z, q z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [q, hspec.2.1]
    exact hsum
  let list (a : Q) := rootCoarseningSources S (S.ε ^ j) (decode a)
  have hsupp (z : Ω × Q) (hz : 0 < q z) : atom z.1 ∈ list z.2 := by
    have hrow := hspec.2.1 z.1
    have hcurrent : 0 < p z.1 := by
      rw [← hrow]
      exact hz.trans_le (Finset.single_le_sum (fun a _ => hspec.1 z.1 a) (Finset.mem_univ z.2))
    obtain ⟨ω', hω', hcell', hold⟩ := hspec.2.2.2.2 z.1 z.2 hz
    have hlabel : decode z.2 = Cut.rootNormalLabel (S.ε ^ j) (frame ω')
        (Cut.rootGridKey (S.ε ^ j) (S.V (atom ω')) (S.X (atom ω'))) := by
      rw [← hold]
      exact hdecode ω' hω'
    have hframe : (decode z.2).1 = frame ω' := by rw [hlabel]; rfl
    have hkey := hcell (atom z.1) (atom ω') hcell'.symm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hsource z.1 hcurrent, ?_⟩
    rw [hframe, hkey]
    exact hlabel.symm
  have hent := Submission.Lib.BR3PacketScore.conditional_le_mean_log_lists
    q hq hqsum (fun z => atom z.1) Prod.snd list hsupp
  have hε1 : S.ε < 1 := hsmall.trans_le (min_le_right _ _)
  have hell : 0 < S.ℓ := Real.log_pos (one_lt_one_div hε hε1)
  have hcost : Real.log 625 ≤ η * S.ℓ := (div_le_iff₀ hell).mp ((hlog S.ε hε hsmall).le)
  have hlist (z : Ω × Q) (hz : 0 < q z) :
      Real.log ((list z.2).card : ℝ) ≤ (g - (1 - γ) * j + η) * S.ℓ := by
    have hc := card_rootCoarseningSources_le (S := S) rfl hε hε1.le hj hcount (decode z.2)
    have hpos : (0 : ℝ) < (list z.2).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨atom z.1, hsupp z hz⟩)
    have hl := Real.log_le_log hpos hc
    rw [Real.log_mul (by norm_num : (625 : ℝ) ≠ 0)
      (Real.rpow_pos_of_pos (one_div_pos.mpr hε) _).ne',
      Real.log_rpow (one_div_pos.mpr hε)] at hl
    change Real.log ((list z.2).card : ℝ) ≤ Real.log 625 +
      (g - (1 - γ) * j) * S.ℓ at hl
    nlinarith
  refine hent.trans ?_
  calc
    _ ≤ ∑ z, q z * ((g - (1 - γ) * j + η) * S.ℓ) := by
      apply Finset.sum_le_sum
      intro z _
      rcases (hq z).eq_or_lt with hzero | hz
      · simp only [← hzero, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (hlist z hz) hz.le
    _ = _ := by rw [← Finset.sum_mul, hqsum, one_mul]

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
