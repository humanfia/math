import Mathlib
import WangZahlLot.Obl.kakeya_three_le_dimH_of_tube_estimate.Packing

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace Submission.Obl.k4_lower_of_discrete

/-- Outer volume of a bounded slope set is controlled by any finite net. -/
theorem volume_le_eight_card_cube
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    (F : Finset (EuclideanSpace ℝ (Fin 3))) {r : ℝ} (hr : 0 ≤ r)
    (hcover : B ⊆ ⋃ p ∈ F, closedBall p r) :
    volume B ≤ ENNReal.ofReal (8 * (F.card : ℝ) * r ^ 3) := by
  have hball (p : EuclideanSpace ℝ (Fin 3)) :
      volume (closedBall p r) ≤ ENNReal.ofReal (8 * r ^ 3) := by
    rw [EuclideanSpace.volume_closedBall_fin_three,
      ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      r ^ 3 * (Real.pi * 4 / 3) ≤ r ^ 3 * 8 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
        linarith [Real.pi_lt_four]
      _ = 8 * r ^ 3 := by ring
  calc
    volume B ≤ ∑ p ∈ F, volume (closedBall p r) :=
      (measure_mono hcover).trans (measure_biUnion_finset_le F _)
    _ ≤ ∑ _p ∈ F, ENNReal.ofReal (8 * r ^ 3) :=
      Finset.sum_le_sum fun p _ => hball p
    _ = ENNReal.ofReal (8 * (F.card : ℝ) * r ^ 3) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp [mul_comm, mul_assoc]

/-- Finite selection from a slope set needs only total boundedness and outer volume. -/
theorem exists_finite_slope_selection
    (B : Set (EuclideanSpace ℝ (Fin 3)))
    (hB : B ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {a r : ℝ} (hr : 0 < r) (ha : ENNReal.ofReal a ≤ volume B) :
    ∃ (n : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin 3)),
      (∀ i, u i ∈ B) ∧
      (∀ i j, i ≠ j → r ≤ ‖u i - u j‖) ∧
      a ≤ 8 * (n : ℝ) * r ^ 3 := by
  classical
  obtain ⟨F, hFB, hsep, hcover⟩ :=
    WangZahlLot.Obl.kakeya_three_le_dimH_of_tube_estimate.exists_finset_separated_cover
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).totallyBounded.subset hB) hr
  let u : Fin F.card → EuclideanSpace ℝ (Fin 3) := fun i => F.equivFin.symm i
  have hu (i : Fin F.card) : u i ∈ F := (F.equivFin.symm i).property
  have hinj : Function.Injective u := by
    intro i j hij
    apply F.equivFin.symm.injective
    exact Subtype.ext hij
  refine ⟨F.card, u, fun i => hFB (hu i), ?_, ?_⟩
  · intro i j hij
    have hne : u i ≠ u j := fun h => hij (hinj h)
    exact (hsep (u i) (hu i) (u j) (hu j) hne).le.trans_eq (dist_eq_norm _ _)
  · exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (ha.trans (volume_le_eight_card_cube F hr.le hcover))

/-- Rewrite the packing estimate in the normalization of the discrete hypothesis. -/
theorem discrete_card_bound {w c : ℝ} (hc : c ≤ w / 32) (k n : ℕ)
    (h : w / (4 * ((k : ℝ) + 1) ^ 2) ≤
      8 * (n : ℝ) * ((2 : ℝ) ^ (-(k : ℤ))) ^ 3) :
    c * (2 : ℝ) ^ (3 * k) / ((k : ℝ) + 1) ^ 2 ≤ (n : ℝ) := by
  have hD : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
  have hP : 0 < (2 : ℝ) ^ (3 * k) := by positivity
  have hpow : ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 = ((2 : ℝ) ^ (3 * k))⁻¹ := by
    simp only [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, Nat.mul_comm k 3]
  rw [hpow] at h
  have h1 := (div_le_iff₀ (show 0 < 4 * ((k : ℝ) + 1) ^ 2 by positivity)).mp h
  have h2 := mul_le_mul_of_nonneg_right h1 hP.le
  have h3 : w * (2 : ℝ) ^ (3 * k) ≤ 32 * (n : ℝ) * ((k : ℝ) + 1) ^ 2 := by
    calc
      w * (2 : ℝ) ^ (3 * k) ≤
          (8 * (n : ℝ) * ((2 : ℝ) ^ (3 * k))⁻¹ *
            (4 * ((k : ℝ) + 1) ^ 2)) * (2 : ℝ) ^ (3 * k) := h2
      _ = 32 * (n : ℝ) * ((k : ℝ) + 1) ^ 2 := by
        field_simp
        ring
  have h4 : 32 * c * (2 : ℝ) ^ (3 * k) ≤ w * (2 : ℝ) ^ (3 * k) :=
    mul_le_mul_of_nonneg_right (by linarith) hP.le
  apply (div_le_iff₀ hD).mpr
  nlinarith

end Submission.Obl.k4_lower_of_discrete
