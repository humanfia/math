import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.SubclassTruncation

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace Cut

/-- A negligible numerical alphabet transfers the original physical floor
with just three precision powers. The threshold precedes all arrays. -/
theorem exists_small_tag_floor_precision (Ce Cm : ℝ) (hCe : 0 ≤ Ce) (hCm : 0 ≤ Cm) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε Eoriginal Elocal Moriginal Mlocal P : ℝ,
      0 < ε → ε < ε₀ → 0 ≤ Mlocal → ∀ q : ℕ,
      Elocal ≤ Ce * Eoriginal → ε ^ P * Eoriginal ≤ Moriginal →
      Moriginal ≤ Cm * (q : ℝ) ^ 2 * Mlocal → (q : ℝ) ≤ ε ^ (-(1 : ℝ)) →
      ε ^ (P + 3) * Elocal ≤ Mlocal := by
  refine ⟨1 / (Ce * Cm + 1), by positivity, ?_⟩
  intro ε Eoriginal Elocal Moriginal Mlocal P he hsmall hM q hE hfloor hwin hq
  have hCε : Ce * Cm * ε ≤ 1 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < Ce * Cm + 1)).mp hsmall
    nlinarith only [hh, he]
  have hqε : 0 ≤ ε * (q : ℝ) ∧ ε * (q : ℝ) ≤ 1 := by
    refine ⟨mul_nonneg he.le (Nat.cast_nonneg _), ?_⟩
    have hm := mul_le_mul_of_nonneg_left hq he.le
    rw [Real.rpow_neg_one, mul_inv_cancel₀ he.ne'] at hm
    exact hm
  have hq2 : (ε * (q : ℝ)) ^ 2 ≤ 1 := by nlinarith only [hqε.1, hqε.2]
  have hcoeff : (Ce * Cm * ε) * (ε * (q : ℝ)) ^ 2 ≤ 1 := by
    exact mul_le_one₀ hCε (sq_nonneg _) hq2
  have hpow : ε ^ (P + 3) = ε ^ 3 * ε ^ P := by
    rw [Real.rpow_add he]
    norm_num
    ring
  calc
    _ = ε ^ 3 * (ε ^ P * Elocal) := by rw [hpow]; ring
    _ ≤ ε ^ 3 * (ε ^ P * (Ce * Eoriginal)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE
        (Real.rpow_pos_of_pos he _).le) (by positivity)
    _ = ε ^ 3 * Ce * (ε ^ P * Eoriginal) := by ring
    _ ≤ ε ^ 3 * Ce * Moriginal :=
      mul_le_mul_of_nonneg_left hfloor (by positivity)
    _ ≤ ε ^ 3 * Ce * (Cm * (q : ℝ) ^ 2 * Mlocal) :=
      mul_le_mul_of_nonneg_left hwin (by positivity)
    _ = ((Ce * Cm * ε) * (ε * (q : ℝ)) ^ 2) * Mlocal := by ring
    _ ≤ Mlocal := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff hM

end Cut

namespace PacketSystem

/-- Native candidate truncation for the full prepared alphabet once its
already proved logarithmic bound gives q<=eps^-1. Original energy, actual
winner domination and physical omission geometry supply every tail guard. -/
theorem exists_uniform_small_tag_subclass_truncation
    (B : ClassBounds) (hB : B.Valid) (Ce Cm : ℝ) (hCe : 0 ≤ Ce) (hCm : 0 ≤ Cm)
    {θ P : ℝ} (hθ : 0 < θ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ (Eoriginal Moriginal : ℝ) (q : ℕ) (F cand : Finset (Fin S.n)) (O : Fin S.m),
      (∑ i, ‖S.co i‖ ^ 2) ≤ Ce * Eoriginal →
      S.ε ^ P * Eoriginal ≤ Moriginal →
      Moriginal ≤ Cm * (q : ℝ) ^ 2 * ‖S.pairing O (S.superpos F S.co)‖ ^ 2 →
      (q : ℝ) ≤ S.ε ^ (-(1 : ℝ)) → cand ⊆ F →
      (∀ i ∈ F, i ∉ cand → S.co i ≠ 0 →
        S.ε ^ (-θ) * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - (1 / 2 : ℝ)) • S.V i‖ ∨
          B.R * (S.ρ0 + S.ρt) < ‖S.W O - S.V i‖) →
      ‖S.pairing O (S.superpos F S.co)‖ ^ 2 ≤
        4 * ‖S.pairing O (S.superpos cand S.co)‖ ^ 2 := by
  obtain ⟨εF, hεF, Hfloor⟩ := Cut.exists_small_tag_floor_precision Ce Cm hCe hCm
  obtain ⟨εT, hεT, Htail⟩ := exists_uniform_subclass_truncation B hB (A := P + 3) hθ
  refine ⟨min εF εT, lt_min hεF hεT, ?_⟩
  intro S hS hsmall Eoriginal Moriginal q F cand O hE hfloor hwin hq hsub hfar
  have hf := Hfloor S.ε Eoriginal (∑ i, ‖S.co i‖ ^ 2) Moriginal
    (‖S.pairing O (S.superpos F S.co)‖ ^ 2) P hS.1 (hsmall.trans_le (min_le_left _ _))
    (sq_nonneg _) q hE hfloor hwin hq
  exact Htail S hS (hsmall.trans_le (min_le_right _ _)) F cand O hsub hfar hf

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
