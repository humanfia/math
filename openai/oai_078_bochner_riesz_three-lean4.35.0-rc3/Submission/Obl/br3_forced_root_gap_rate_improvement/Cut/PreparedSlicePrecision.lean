import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedCount
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PreparedSlices

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

/-- Adding any fixed finite geometric mark to the numerical preparation
still has negligible entropy, uniformly before all physical populations. -/
theorem uniform_prepared_slice_tag_precision (B' : ClassBounds) (hB' : B'.Valid)
    (C Q : ℝ) (hC : 0 < C) (hQ : 0 ≤ Q) (nm ng : ℕ)
    (hnm : 0 < nm) (hng : 0 < ng) (A : Type*) [Fintype A] [Nonempty A]
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e < min ε₀ 1 →
      Real.log (Fintype.card (FiniteCut.PreparedSliceTag nm ng
        ⌊max C 1 * e ^ (-(Q * B'.Hhi))⌋₊ A) : ℝ) ≤ η * Real.log (1 / e) := by
  obtain ⟨εN, hεN, hnum⟩ := uniform_prepared_tag_precision B' hB' C Q hC hQ nm ng hnm hng
    (show 0 < η / 2 by positivity)
  obtain ⟨εA, hεA, hmark⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := Real.log (Fintype.card A : ℝ)) (show 0 < η / 2 by positivity)
  refine ⟨min εN εA, lt_min hεN hεA, ?_⟩
  intro e he heps
  have heN : e < min εN 1 := lt_min
    ((heps.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
    (heps.trans_le (min_le_right _ _))
  have heA : e < min εA 1 := lt_min
    ((heps.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
    (heps.trans_le (min_le_right _ _))
  have hn := hnum e he heN
  have hell : 0 < Real.log (1 / e) :=
    Real.log_pos ((one_lt_div he).mpr (heps.trans_le (min_le_right _ _)))
  have ha := (div_lt_iff₀ hell).mp (hmark e he heA)
  let N := ⌊max C 1 * e ^ (-(Q * B'.Hhi))⌋₊
  have hcard : Fintype.card (FiniteCut.PreparedSliceTag nm ng N A) =
      Fintype.card (FiniteCut.PreparedTag nm ng N) * Fintype.card A := by
    simp only [FiniteCut.PreparedSliceTag, FiniteCut.PreparedTag, Fintype.card_prod,
      Fintype.card_fin]
    ring
  have hnumpos : 0 < (Fintype.card (FiniteCut.PreparedTag nm ng N) : ℝ) := by
    simp only [FiniteCut.PreparedTag, Fintype.card_prod, Fintype.card_fin]
    positivity
  have hApos : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  change Real.log (Fintype.card (FiniteCut.PreparedSliceTag nm ng N A) : ℝ) ≤ _
  rw [hcard, Nat.cast_mul, Real.log_mul hnumpos.ne' hApos.ne']
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
