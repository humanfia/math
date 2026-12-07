-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralPointPreparation.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralNormalDirections

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralAffine

open Submission.Lib.BR3Incidence
open Submission.Lib.BR3AffineGain.Affine.NormalChart

/-- Sample the points to their own dimension and choose an actual net at
the normal-direction scale, retaining absolute Katz--Tao bounds and mass. -/
theorem prepare_point_net {θ κ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hκ : 0 < κ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ η : ℝ, 0 < ρ → ρ < D →
      0 ≤ η → η ≤ κ / 32 → ∀ P : Finset Plane, P.Nonempty →
      (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
      Nonconcentrated ρ θ (ρ ^ (-η)) P →
      ∃ Q ⊆ P, Q.Nonempty ∧
        (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 4 * ρ ≤ dist x y) ∧
        (4 * ρ) ^ (κ - θ) ≤ (Q.card : ℝ) ∧
        ∀ (z : Plane) (R : ℝ), 4 * ρ ≤ R →
          ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤
            (4 * ρ) ^ (-κ) * (R / (4 * ρ)) ^ θ := by
  classical
  let h := κ / 16
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨D₁, hD₁, hsample⟩ := Submission.Lib.BR3AffineGain.SamplingCore.sample_planar_population
    hθ (by linarith : θ ≤ 2) hh
  let C := 512 * (4 : ℝ) ^ (κ + 2)
  obtain ⟨D₂, hD₂, hpower⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (t := κ / 2) (C := C) (by positivity) (by dsimp [C]; positivity)
  refine ⟨min 1 (min D₁ D₂), lt_min zero_lt_one (lt_min hD₁ hD₂), ?_⟩
  intro ρ η hρ hsmall hη hηκ P hP hb hsep hNC
  have hρ1 : ρ ≤ 1 := hsmall.le.trans (min_le_left _ _)
  have hρD₁ : ρ < D₁ := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρD₂ : ρ < D₂ := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have reserve (B a : ℝ) (hB : 0 ≤ B) (hBC : B ≤ C) (ha : κ / 2 ≤ a) :
      B * ρ ^ a ≤ 1 :=
    (mul_le_mul hBC (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 ha)
      (by positivity) (by dsimp [C]; positivity)).trans (hpower ρ hρ hρD₂)
  have hlowReserve : 64 * (4 : ℝ) ^ (κ - θ) * ρ ^ (κ - η - h) ≤ 1 := by
    apply reserve _ _ (by positivity) _ (by dsimp [h]; linarith)
    dsimp [C]
    exact mul_le_mul (by norm_num : (64 : ℝ) ≤ 512)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity) (by norm_num)
  have hhighReserve : 2 * (4 : ℝ) ^ (κ + θ) * ρ ^ (κ - h) ≤ 1 := by
    apply reserve _ _ (by positivity) _ (by dsimp [h]; linarith)
    dsimp [C]
    exact mul_le_mul (by norm_num : (2 : ℝ) ≤ 512)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity) (by norm_num)
  obtain ⟨A, hAP, hA, _, hAmass, hAcount⟩ := hsample ρ η hρ hρD₁ hη
    (by dsimp [h]; linarith only [hηκ]) P hP hb hsep hNC
  obtain ⟨Q, hQA, hQsep, hQnet⟩ := exists_separated_image_net A id
    (by positivity : 0 < 4 * ρ)
  have hQ : Q.Nonempty := by
    obtain ⟨x, hx⟩ := hA
    obtain ⟨q, hq, _⟩ := hQnet x hx
    exact ⟨q, hq⟩
  have hfour : (4 : ℝ) ^ θ ≤ 4 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hθ1
  have hnear : ∀ z : Plane,
      ((A.filter (fun x => dist x z ≤ 4 * ρ)).card : ℝ) ≤ 8 * ρ ^ (-h) := by
    intro z
    calc
      _ ≤ 2 * ρ ^ (-θ - h) * (4 * ρ) ^ θ := hAcount z (4 * ρ) (by linarith)
      _ = (2 * (4 : ℝ) ^ θ) * ρ ^ (-h) := by
        rw [Real.mul_rpow (by norm_num) hρ.le]
        have he : ρ ^ (-θ - h) * ρ ^ θ = ρ ^ (-h) := by
          rw [← Real.rpow_add hρ]
          congr 1
          ring
        calc _ = (2 * (4 : ℝ) ^ θ) * (ρ ^ (-θ - h) * ρ ^ θ) := by ring
             _ = _ := by rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hcover : A ⊆ Q.biUnion (fun q => A.filter (fun x => dist x q ≤ 4 * ρ)) := by
    intro x hx
    obtain ⟨q, hq, hd⟩ := hQnet x hx
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hx, hd.le⟩⟩
  have hAupper : (A.card : ℝ) ≤ (8 * ρ ^ (-h)) * Q.card := by
    calc
      _ ≤ ∑ q ∈ Q, ((A.filter (fun x => dist x q ≤ 4 * ρ)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Q, 8 * ρ ^ (-h) := Finset.sum_le_sum (fun q _ => hnear q)
      _ = _ := by simp [mul_comm]
  have hlow : (8 * ρ ^ (-h)) * (4 * ρ) ^ (κ - θ) ≤ ρ ^ (η - θ) / 8 := by
    have he : ρ ^ (-h) * ρ ^ (κ - θ) = ρ ^ (κ - η - h) * ρ ^ (η - θ) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
      congr 1
      ring
    calc
      _ = 8 * (4 : ℝ) ^ (κ - θ) * (ρ ^ (-h) * ρ ^ (κ - θ)) := by
        rw [Real.mul_rpow (by norm_num) hρ.le]
        ring
      _ = (64 * (4 : ℝ) ^ (κ - θ) * ρ ^ (κ - η - h)) * (ρ ^ (η - θ) / 8) := by
        rw [he]
        ring
      _ ≤ 1 * (ρ ^ (η - θ) / 8) := mul_le_mul_of_nonneg_right hlowReserve (by positivity)
      _ = _ := one_mul _
  have hQmass : (4 * ρ) ^ (κ - θ) ≤ (Q.card : ℝ) :=
    (mul_le_mul_iff_right₀ (by positivity : 0 < 8 * ρ ^ (-h))).mp
      (hlow.trans (hAmass.trans hAupper))
  refine ⟨Q, hQA.trans hAP, hQ, ?_, hQmass, ?_⟩
  · simpa only [id_eq] using hQsep
  · intro z R hR
    have hRpos : 0 < R := (show 0 < 4 * ρ by positivity).trans_le hR
    have hcoef : 2 * ρ ^ (-θ - h) ≤ (4 * ρ) ^ (-κ - θ) := by
      have he : ρ ^ (-θ - h) = ρ ^ (κ - h) * ρ ^ (-κ - θ) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      have hf : 2 * ρ ^ (κ - h) ≤ (4 : ℝ) ^ (-κ - θ) := by
        apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (κ + θ))).mp
        have hcancel : (4 : ℝ) ^ (-κ - θ) * 4 ^ (κ + θ) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
          convert Real.rpow_zero 4 using 1
          congr 1
          ring
        rw [hcancel]
        nlinarith only [hhighReserve]
      calc
        _ = (2 * ρ ^ (κ - h)) * ρ ^ (-κ - θ) := by rw [he]; ring
        _ ≤ (4 : ℝ) ^ (-κ - θ) * ρ ^ (-κ - θ) :=
          mul_le_mul_of_nonneg_right hf (by positivity)
        _ = _ := (Real.mul_rpow (by norm_num) hρ.le).symm
    calc
      _ ≤ ((A.filter (fun x => dist x z ≤ R)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hQA))
      _ ≤ 2 * ρ ^ (-θ - h) * R ^ θ := hAcount z R (by linarith)
      _ ≤ (4 * ρ) ^ (-κ - θ) * R ^ θ := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by
        rw [Real.div_rpow hRpos.le (by positivity : 0 ≤ 4 * ρ),
          Real.rpow_sub (by positivity : 0 < 4 * ρ)]
        ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralAffine
