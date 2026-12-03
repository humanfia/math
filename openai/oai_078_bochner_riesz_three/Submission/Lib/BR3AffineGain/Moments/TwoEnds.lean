import Submission.Lib.BR3AffineGain.Moments.Power
import Submission.Lib.BR3Wolff

-- Adapted from same-workspace o005, x0114 a69f754, Submission/Obl/br3_ren_wang/TwoEndedTubeMoments.lean.

namespace Submission.Lib.BR3AffineGain.Moments

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns

/-- Assigned point sets that spread beyond `R` give a dimension-free tube
second moment. The count uses only pairs farther apart than `R`. -/
theorem twoended_strip_second_moment {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h4 : 4 * r ≤ R) (Y : Finset E2) (hY : ∀ y ∈ Y, ‖y‖ ≤ 4)
    (J : Finset (E2 × E2)) (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : (J : Set (E2 × E2)).Pairwise (StripSep r))
    (Q : E2 × E2 → Finset E2) (hQ : ∀ j ∈ J, Q j ⊆ Y)
    (hinc : ∀ j ∈ J, ∀ y ∈ Q j, |inner ℝ (y - j.1) j.2| < r)
    (hends : ∀ j ∈ J, ∀ z ∈ Q j,
      (((Q j).filter (fun y => dist y z ≤ R)).card : ℝ) ≤ (Q j).card / 2) :
    (∑ j ∈ J, ((Q j).card : ℝ) ^ 2) ≤
      2 * (1536 / R + 24) * (Y.card : ℝ) ^ 2 := by
  classical
  let U := J.biUnion Q
  have hUY : U ⊆ Y := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hy
    exact hQ j hj hyj
  have hpair (q : E2 × E2) (hq : q ∈ U ×ˢ U) :
      ((J.filter (fun j => q.1 ∈ Q j ∧ q.2 ∈ Q j ∧ R < dist q.1 q.2)).card : ℝ) ≤
        1536 / R + 24 := by
    by_cases hfar : R < dist q.1 q.2
    · have hd : 4 * r ≤ ‖q.1 - q.2‖ := by
        simpa only [dist_eq_norm] using h4.trans hfar.le
      have hgeom := card_strips_through_two_points hr J hJ hsep
        (hY q.1 (hUY (mem_product.mp hq).1)) hd
      have hsub : J.filter (fun j => q.1 ∈ Q j ∧ q.2 ∈ Q j ∧ R < dist q.1 q.2) ⊆
          J.filter (fun j => |inner ℝ (q.1 - j.1) j.2| < r ∧
            |inner ℝ (q.2 - j.1) j.2| < r) := by
        intro j hj
        obtain ⟨hjJ, hy, hy', _⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hjJ, hinc j hjJ q.1 hy, hinc j hjJ q.2 hy'⟩
      calc
        _ ≤ ((J.filter (fun j => |inner ℝ (q.1 - j.1) j.2| < r ∧
            |inner ℝ (q.2 - j.1) j.2| < r)).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
        _ ≤ 1536 / ‖q.1 - q.2‖ + 24 := hgeom
        _ ≤ _ := by
          have hdist : R ≤ ‖q.1 - q.2‖ := by simpa only [dist_eq_norm] using hfar.le
          gcongr
    · have hempty : J.filter
          (fun j => q.1 ∈ Q j ∧ q.2 ∈ Q j ∧ R < dist q.1 q.2) = ∅ := by
        simp only [hfar, and_false, filter_false]
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
  have hfarcount :
      (∑ j ∈ J, ((((Q j) ×ˢ (Q j)).filter (fun q => R < dist q.1 q.2)).card : ℝ)) ≤
        (1536 / R + 24) * (Y.card : ℝ) ^ 2 := by
    have heq := Submission.Lib.BR3Wolff.far_pair_double_count J Q R
    simp only [Finset.product_eq_sprod] at heq
    rw [heq]
    calc
      _ ≤ ∑ _q ∈ U ×ˢ U, (1536 / R + 24) := sum_le_sum hpair
      _ = (1536 / R + 24) * (U.card : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
        ring
      _ ≤ _ := by
        have hc : (U.card : ℝ) ≤ Y.card := Nat.cast_le.mpr (card_le_card hUY)
        gcongr
  calc
    _ ≤ 2 * ∑ j ∈ J,
        ((((Q j) ×ˢ (Q j)).filter (fun q => R < dist q.1 q.2)).card : ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have h := Submission.Lib.BR3Wolff.far_pair_card_lower (Q j) R (hends j hj)
      simp only [Finset.product_eq_sprod] at h
      linarith
    _ ≤ _ := by nlinarith [hfarcount]

/-- The same estimate for a fixed width/separation ratio. The logarithmic
count loss is explicit, and no point Frostman bound is needed. -/
theorem twoended_wide_second_moment {r w R : ℝ} (hr : 0 < r) (hrw : r ≤ w)
    (hw2 : w ≤ 1 / 2) (hR : 0 < R) (h4 : 4 * w ≤ R)
    (Y : Finset E2) (hY : ∀ y ∈ Y, ‖y‖ ≤ 4)
    (J : Finset (E2 × E2)) (hJ : ∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hsep : (J : Set (E2 × E2)).Pairwise (StripSep r))
    (Q : E2 × E2 → Finset E2) (hQ : ∀ j ∈ J, Q j ⊆ Y)
    (hinc : ∀ j ∈ J, ∀ y ∈ Q j, |inner ℝ (y - j.1) j.2| < w)
    (hends : ∀ j ∈ J, ∀ z ∈ Q j,
      (((Q j).filter (fun y => dist y z ≤ R)).card : ℝ) ≤ (Q j).card / 2)
    (K : ℕ) (hK : (Y.card : ℝ) ≤ (2 : ℝ) ^ K) :
    (∑ j ∈ J, ((Q j).card : ℝ) ^ 2) ≤
      8 * (2 * K + 1) * (64 * w / r + 2) * (36 * w / r + 2) *
        (1536 / R + 24) * (Y.card : ℝ) ^ 2 := by
  classical
  have hw : 0 < w := hr.trans_le hrw
  let q := (64 * w / r + 2) * (36 * w / r + 2)
  let H := 1536 / R + 24
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hmom := second_moment_of_weak_quadratic J (fun j => (Q j).card) K
    (4 * q * H * (Y.card : ℝ) ^ 2)
    (fun j hj => (Nat.cast_le.mpr (card_le_card (hQ j hj))).trans hK) ?_
  · convert hmom using 1 <;> dsimp only [q, H] <;> ring
  intro a ha S hSJ hrich
  obtain ⟨F, hFS, hFsep, hlarge⟩ := strip_coarse_subfamily hr hw hw2 S
    (fun j hj => hJ j (hSJ hj)) (hsep.mono hSJ)
  have hFJ : F ⊆ J := hFS.trans hSJ
  have hmoment := twoended_strip_second_moment hw hR h4 Y hY F
    (fun j hj => hJ j (hFJ hj)) hFsep Q
    (fun j hj => hQ j (hFJ hj)) (fun j hj => hinc j (hFJ hj))
    (fun j hj => hends j (hFJ hj))
  have hlow : a ^ 2 * (F.card : ℝ) ≤ ∑ j ∈ F, ((Q j).card : ℝ) ^ 2 := by
    calc
      _ = ∑ _j ∈ F, a ^ 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun j hj =>
        (sq_le_sq₀ ha.le (Nat.cast_nonneg _)).mpr (hrich j (hFS hj)))
  calc
    _ ≤ a ^ 2 * (2 * (64 * w / r + 2) * (36 * w / r + 2) * F.card) :=
      mul_le_mul_of_nonneg_left hlarge (sq_nonneg a)
    _ = (2 * q) * (a ^ 2 * F.card) := by dsimp [q]; ring
    _ ≤ (2 * q) * (2 * H * (Y.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (hlow.trans hmoment) (by positivity)
    _ = _ := by ring

/-- If the two-ends radius is at least `δ^(ν/2)`, the width ratio and count
logarithm are absorbed in one arbitrarily small fine-scale power. -/
theorem twoended_wide_second_moment_power {A D ν : ℝ}
    (hA : 1 ≤ A) (hD : 0 < D) (hν : 0 < ν) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ r w R : ℝ, 0 < δ → δ ≤ δ₀ → 0 < r → δ ≤ w → r ≤ w →
        w ≤ 1 / 2 → w ≤ A * r → 0 < R → R ≤ 1 → 4 * w ≤ R → δ ^ (ν / 2) ≤ R →
      ∀ (Y : Finset E2), (Y.card : ℝ) ≤ δ ^ (-D) → (∀ y ∈ Y, ‖y‖ ≤ 4) →
      ∀ (J : Finset (E2 × E2)), (∀ j ∈ J, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1) →
        (J : Set (E2 × E2)).Pairwise (StripSep r) →
      ∀ (Q : E2 × E2 → Finset E2), (∀ j ∈ J, Q j ⊆ Y) →
        (∀ j ∈ J, ∀ y ∈ Q j, |inner ℝ (y - j.1) j.2| < w) →
        (∀ j ∈ J, ∀ z ∈ Q j,
          (((Q j).filter (fun y => dist y z ≤ R)).card : ℝ) ≤ (Q j).card / 2) →
      (∑ j ∈ J, ((Q j).card : ℝ) ^ 2) ≤ δ ^ (-ν) * (Y.card : ℝ) ^ 2 := by
  obtain ⟨δ₀, hδ₀, hδ₀1, hcoeff⟩ :=
    tube_second_moment_power_coefficient hA hD (show 0 < ν / 2 by positivity)
  refine ⟨δ₀, hδ₀, hδ₀1, ?_⟩
  intro δ r w R hδ hsmall hr hδw hrw hw2 hwr hR hR1 h4 hRδ Y hYcard hY
    J hJ hsep Q hQ hinc hends
  obtain ⟨hK, hc⟩ := hcoeff δ r w hδ hsmall hr hδw hw2 hwr Y.card hYcard
  let K := Nat.log 2 Y.card + 1
  have hw : 0 < w := hδ.trans_le hδw
  have hlog : 1 ≤ 1 + Real.log (1 / w) := by
    have hw1 : w ≤ 1 := by linarith
    have hwinv : 1 ≤ 1 / w := (le_div_iff₀ hw).mpr (by linarith)
    linarith [Real.log_nonneg hwinv]
  have hratio : 8 * (1536 / R + 24) ≤ 64000 / R := by
    apply (le_div_iff₀ hR).mpr
    have heq : 8 * (1536 / R + 24) * R = 8 * (1536 + 24 * R) := by field_simp
    rw [heq]
    linarith
  have hmom := twoended_wide_second_moment hr hrw hw2 hR h4 Y hY J hJ hsep Q
    hQ hinc hends K hK
  have hbound :
      8 * (2 * K + 1) * (64 * w / r + 2) * (36 * w / r + 2) *
        (1536 / R + 24) ≤ δ ^ (-ν) := by
    calc
      _ = (8 * (1536 / R + 24)) *
          ((64 * w / r + 2) * (36 * w / r + 2) * (2 * K + 1)) := by ring
      _ ≤ (64000 / R) *
          ((64 * w / r + 2) * (36 * w / r + 2) * (2 * K + 1)) := by gcongr
      _ = (64000 * (64 * w / r + 2) * (36 * w / r + 2) * (2 * K + 1)) / R := by ring
      _ ≤ (64000 * (64 * w / r + 2) * (36 * w / r + 2) *
          (1 + Real.log (1 / w)) * (2 * K + 1)) / R := by
        apply div_le_div_of_nonneg_right _ hR.le
        calc
          _ = (64000 * (64 * w / r + 2) * (36 * w / r + 2) * (2 * K + 1)) * 1 := by ring
          _ ≤ (64000 * (64 * w / r + 2) * (36 * w / r + 2) * (2 * K + 1)) *
              (1 + Real.log (1 / w)) := mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = _ := by ring
      _ ≤ δ ^ (-(ν / 2)) / R := div_le_div_of_nonneg_right hc hR.le
      _ ≤ δ ^ (-(ν / 2)) / δ ^ (ν / 2) := by gcongr
      _ = δ ^ (-ν) := by rw [← Real.rpow_sub hδ]; congr 1; ring
  exact hmom.trans (mul_le_mul_of_nonneg_right hbound (sq_nonneg _))

end Submission.Lib.BR3AffineGain.Moments
