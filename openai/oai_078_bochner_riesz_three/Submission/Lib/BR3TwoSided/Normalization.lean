/- Adapted from: here:o161

Own o161/x0586 proofs, commits 5e7d0c8, d3c7ceb, 04eebc0, fe805bc, 1d8e738;
promoted from `Submission/Obl/br3_rw_saturated_small_slope_normalization/Normalization.lean`.
-/

import Submission.Lib.BR3TwoSided.SlopeLaw
import Submission.Lib.BR3TwoSided.Regularization

namespace Submission.Lib.BR3TwoSided

open scoped BigOperators

def CollisionWitness (s d t ξ η D : ℝ) : Prop :=
  ∃ ρ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T,
    Configuration ρ η s d P m T ∧ Lower ρ η d P ∧
    (∀ x ∈ P, Lower ρ η s (T x)) ∧
    ((P.biUnion T).card : ℝ) < ρ ^ (-(t + ξ)) * m ∧
    ρ ^ (s + ξ) ≤ ∑ k ∈ (P.biUnion T).image (slopeTag ρ),
      (incidenceLaw P m T (slopeTag ρ) k) ^ 2

def CollisionFamily (s d t : ℝ) : Prop :=
  ∀ ξ η D, 0 < ξ → 0 < η → 0 < D → CollisionWitness s d t ξ η D

/-- Collision-rich actual near-extremizers give the required small TOTAL
slope support after selection and two-sided regularization. -/
theorem collision_regularization {s d t ε : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ ε s d P m T → Lower ρ ε d P →
      (∀ x ∈ P, Lower ρ ε s (T x)) →
      ((P.biUnion T).card : ℝ) < ρ ^ (-(t + ε)) * m →
      ρ ^ (s + ε) ≤ ∑ k ∈ (P.biUnion T).image (slopeTag ρ),
        (incidenceLaw P m T (slopeTag ρ) k) ^ 2 →
      ∃ (Q : Finset Plane) (m' : ℕ) (W : Plane → Finset Plane),
        Configuration ρ (16 * ε) s d Q m' W ∧ Lower ρ (16 * ε) d Q ∧
        (∀ x ∈ Q, Lower ρ (16 * ε) s (W x)) ∧
        ((Q.biUnion W).card : ℝ) < ρ ^ (-(t + 9 * ε)) * m' ∧
        (((Q.biUnion W).image (slopeTag ρ)).card : ℝ) ≤ ρ ^ (-s - 4 * ε) := by
  classical
  obtain ⟨D₀, hD₀, hreg⟩ := regularize_retained_system hs hs2 hd hd2
    (show 0 < 4 * ε by positivity)
  obtain ⟨D₁, hD₁, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := 2 * ε) (C := 33) (by positivity) (by norm_num)
  refine ⟨min D₀ D₁, lt_min hD₀ hD₁, ?_⟩
  intro ρ hρ hρD hρ1 P m T hC hLP hLT hbad hcollision
  let B := (P.biUnion T).image (slopeTag ρ)
  have hB : ∀ x ∈ P, ∀ l ∈ T x, slopeTag ρ l ∈ B := by
    intro x hx l hl
    exact Finset.mem_image.mpr ⟨l, Finset.mem_biUnion.mpr ⟨x, hx, hl⟩, rfl⟩
  have hbudget := hsmall ρ hρ (hρD.trans_le (min_le_right D₀ D₁))
  have hcut : ρ ^ (s + 4 * ε) + 2 * (16 * ρ ^ (s - ε)) * ρ ^ (4 * ε) ≤
      ∑ k ∈ B, (incidenceLaw P m T (slopeTag ρ) k) ^ 2 := by
    refine le_trans ?_ hcollision
    have hprod : ρ ^ (s - ε) * ρ ^ (4 * ε) = ρ ^ (s + 3 * ε) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    calc
      _ = ρ ^ (s + 4 * ε) + 32 * ρ ^ (s + 3 * ε) := by
        calc
          _ = ρ ^ (s + 4 * ε) + 32 * (ρ ^ (s - ε) * ρ ^ (4 * ε)) := by ring
          _ = _ := by rw [hprod]
      _ ≤ ρ ^ (s + 3 * ε) + 32 * ρ ^ (s + 3 * ε) := by
        have hh : ρ ^ (s + 4 * ε) ≤ ρ ^ (s + 3 * ε) :=
          Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
        linarith only [hh]
      _ = (33 * ρ ^ (2 * ε)) * ρ ^ (s + ε) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        have he : 2 * ε + (s + ε) = s + 3 * ε := by ring
        rw [he]
        ring
      _ ≤ ρ ^ (s + ε) := mul_le_of_le_one_left (Real.rpow_nonneg hρ.le _) hbudget
  obtain ⟨Q, V, J, hQP, hQne, hQret, hV, hJB, hJcard, htags⟩ :=
    retain_heavy_tags P m T (slopeTag ρ) B hC.1 hC.2.2.2.2.1
      (fun x hx => (hC.2.2.2.2.2 x hx).1) hB
      (show 0 < 16 * ρ ^ (s - ε) by positivity)
      (Real.rpow_nonneg hρ.le _) (Real.rpow_pos_of_pos hρ _)
      (fun k _ => hC.slope_law_atom hρ hρ1.le hε.le hs hs2 k) hcut
  have hC4 := hC.weaken hρ hρ1.le (show ε ≤ 4 * ε by linarith)
  have hLP4 := hLP.weaken hρ hρ1.le (show ε ≤ 4 * ε by linarith)
  have hLT4 := fun x hx => (hLT x hx).weaken hρ hρ1.le (show ε ≤ 4 * ε by linarith)
  obtain ⟨Q', m', W, hQ'Q, hWsub, hPret, hmret, hC', hLP', hLT'⟩ :=
    hreg ρ hρ (hρD.trans_le (min_le_left D₀ D₁)) hρ1.le P m T
      hC4 hLP4 hLT4 Q V hQP hQret hV
  have hsub : Q'.biUnion W ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr
      ⟨x, hQP (hQ'Q hx), (hV x (hQ'Q hx)).1 (hWsub x hx hl)⟩
  have hsubV : Q'.biUnion W ⊆ Q.biUnion V := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hQ'Q hx, hWsub x hx hl⟩
  have htagssub : (Q'.biUnion W).image (slopeTag ρ) ⊆ J :=
    (Finset.image_subset_image hsubV).trans htags
  have htol : 4 * (4 * ε) = 16 * ε := by ring
  rw [htol] at hC' hLP' hLT'
  refine ⟨Q', m', W, hC', hLP', hLT', ?_, ?_⟩
  · calc
      ((Q'.biUnion W).card : ℝ) ≤ ((P.biUnion T).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ < ρ ^ (-(t + ε)) * m := hbad
      _ = ρ ^ (-(t + 9 * ε)) * (ρ ^ (2 * (4 * ε)) * m) := by
        rw [← mul_assoc, ← Real.rpow_add hρ]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmret (Real.rpow_nonneg hρ.le _)
  · have hJ : ρ ^ (s + 4 * ε) *
        (((Q'.biUnion W).image (slopeTag ρ)).card : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card htagssub))
        (Real.rpow_nonneg hρ.le _)).trans hJcard
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hρ (s + 4 * ε))).mp
    calc
      _ ≤ 1 := hJ
      _ = ρ ^ (s + 4 * ε) * ρ ^ (-s - 4 * ε) := by
        rw [← Real.rpow_add hρ, show s + 4 * ε + (-s - 4 * ε) = 0 by ring,
          Real.rpow_zero]

theorem smallSlope_of_collisionFamily {s d t : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (h : CollisionFamily s d t) : SmallSlope s d t := by
  intro ξ η D hξ hη hD
  let ε := min (ξ / 16) (η / 32)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεξ : ε ≤ ξ / 16 := min_le_left _ _
  have hεη : ε ≤ η / 32 := min_le_right _ _
  obtain ⟨D₀, hD₀, hnormalize⟩ := collision_regularization hs hs2 hd hd2 hε
  obtain ⟨ρ, hρ, hρD, hρ1, P, m, T, hC, hLP, hLT, hbad, hcollision⟩ :=
    h ε ε (min D D₀) hε hε (lt_min hD hD₀)
  obtain ⟨Q, m', W, hC', hLP', hLT', hbad', hslopes⟩ :=
    hnormalize ρ hρ (hρD.trans_le (min_le_right D D₀)) hρ1
      P m T hC hLP hLT hbad hcollision
  refine ⟨ρ, hρ, hρD.trans_le (min_le_left D D₀), hρ1, Q, m', W,
    hC'.weaken hρ hρ1.le (by linarith), hLP'.weaken hρ hρ1.le (by linarith),
    fun x hx => (hLT' x hx).weaken hρ hρ1.le (by linarith), ?_, ?_⟩
  · exact hbad'.trans_le (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) (Nat.cast_nonneg _))
  · exact hslopes.trans
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))

end Submission.Lib.BR3TwoSided
