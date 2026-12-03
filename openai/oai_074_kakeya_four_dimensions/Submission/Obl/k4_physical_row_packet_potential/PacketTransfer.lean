import Submission.Lib.K4ParentSignalPreparation.Census
import Submission.Obl.k4_physical_row_packet_potential.Interface

set_option autoImplicit false

namespace Submission.Obl.k4_physical_row_packet_potential

open Set MeasureTheory
open Submission.Lib.K4ParentSignalPreparation.Census

/-- A physical support census passes to a subset and an enlarged loss
constant, with its original admissibility condition and physical units. -/
theorem census_restrict_enlarge {Ω : Type*} {n : ℕ}
    (Se S : Set Ω) (hSSe : S ⊆ Se) (z : Ω → Fin n → ℝ) (X : Ω → ℝ)
    {ε a h K Kf d : ℝ} (hε : 0 < ε) (hh : 0 ≤ h) (hK : 0 ≤ K) (hKKf : K ≤ Kf)
    (hcensus : ∀ p w : ℝ, ε ≤ p → p ≤ 1 → ε ≤ w → w ≤ 1 →
      K ^ (100 : ℕ) * h * p ≤ a * w →
      (occupied Se z X p w).Finite ∧
        ((occupied Se z X p w).ncard : ℝ) ≤ K / (p ^ n * w ^ d)) :
    ∀ p w : ℝ, ε ≤ p → p ≤ 1 → ε ≤ w → w ≤ 1 →
      Kf ^ (100 : ℕ) * h * p ≤ a * w →
      (occupied S z X p w).Finite ∧
        ((occupied S z X p w).ncard : ℝ) ≤ Kf / (p ^ n * w ^ d) := by
  intro p w hp hp1 hw hw1 hrel
  have hp0 : 0 < p := hε.trans_le hp
  have hw0 : 0 < w := hε.trans_le hw
  have hpow : K ^ (100 : ℕ) ≤ Kf ^ (100 : ℕ) := pow_le_pow_left₀ hK hKKf _
  have hrel0 : K ^ (100 : ℕ) * h * p ≤ a * w :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hh) hp0.le)).trans hrel
  obtain ⟨hfin, hcard⟩ := hcensus p w hp hp1 hw hw1 hrel0
  have hsub : occupied S z X p w ⊆ occupied Se z X p w := by
    rintro k ⟨x, hx, hcode⟩
    exact ⟨x, hSSe hx, hcode⟩
  refine ⟨hfin.subset hsub, ?_⟩
  calc
    _ ≤ ((occupied Se z X p w).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ K / (p ^ n * w ^ d) := hcard
    _ ≤ _ := div_le_div_of_nonneg_right hKKf
      (mul_nonneg (pow_nonneg hp0.le n) (Real.rpow_nonneg hw0.le d))

/-- Restrictions preserve an absolute event cap, and enlarging its real
constant preserves the same original reference and geometric factors. -/
theorem event_cap_restrict_enlarge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Se S : Set Ω) (hSe : MeasurableSet Se) (hS : MeasurableSet S)
    (hSSe : S ⊆ Se) (U : Set Ω) {K Kf : ℝ} (hKKf : K ≤ Kf)
    (R V : ENNReal) (hcap : (μ.restrict Se) U ≤ ENNReal.ofReal K * R * V) :
    (μ.restrict S) U ≤ ENNReal.ofReal Kf * R * V := by
  calc
    _ ≤ (μ.restrict Se) U := by
      rw [Measure.restrict_apply' hS, Measure.restrict_apply' hSe]
      exact measure_mono (inter_subset_inter_right _ hSSe)
    _ ≤ ENNReal.ofReal K * R * V := hcap
    _ ≤ _ := mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hKKf) le_rfl) le_rfl

/-- The native pointwise jet clauses are monotone in the packet loss.
The first derivative ceiling itself supplies the required sign of `B`. -/
theorem pointwise_packet_enlarge (P : Po) (l : Ln) (s : ℝ) (z : P3)
    {K Kf B : ℝ} (hK : 0 < K) (hKKf : K ≤ Kf)
    (hp : ‖z‖ ≤ K ∧ ‖v l‖ ≤ K ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |MvPolynomial.eval (xp l t) P| ≤ K ∧
        |MvPolynomial.eval (xp l t) (MvPolynomial.pderiv 3 P)| ≤ K * B ∧
        |MvPolynomial.eval (xp l t) (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 P))| ≤ K * B ^ 2) ∧
      B / K ≤ |MvPolynomial.eval (xp l s) (MvPolynomial.pderiv 3 P)|) :
    ‖z‖ ≤ Kf ∧ ‖v l‖ ≤ Kf ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |MvPolynomial.eval (xp l t) P| ≤ Kf ∧
        |MvPolynomial.eval (xp l t) (MvPolynomial.pderiv 3 P)| ≤ Kf * B ∧
        |MvPolynomial.eval (xp l t) (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 P))| ≤ Kf * B ^ 2) ∧
      B / Kf ≤ |MvPolynomial.eval (xp l s) (MvPolynomial.pderiv 3 P)| := by
  have hKB : 0 ≤ K * B := (abs_nonneg _).trans (hp.2.2.1 0 (by constructor <;> norm_num)).2.1
  have hB : 0 ≤ B := (mul_nonneg_iff_of_pos_left hK).mp hKB
  refine ⟨hp.1.trans hKKf, hp.2.1.trans hKKf, ?_, ?_⟩
  · intro t ht
    obtain ⟨h0, h1, h2⟩ := hp.2.2.1 t ht
    exact ⟨h0.trans hKKf, h1.trans (mul_le_mul_of_nonneg_right hKKf hB),
      h2.trans (mul_le_mul_of_nonneg_right hKKf (sq_nonneg B))⟩
  · exact (div_le_div_of_nonneg_left hB hK hKKf).trans hp.2.2.2

end Submission.Obl.k4_physical_row_packet_potential
