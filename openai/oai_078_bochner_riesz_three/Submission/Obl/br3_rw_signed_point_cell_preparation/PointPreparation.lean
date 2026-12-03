/-
Adapted from this LOT tree, o162, branch x0587, commit b6738e8.
Source: Submission/Obl/br3_rw_small_slope_preprojection_extraction/PointPreparation.lean.
Earlier source attributions in the file are retained.
-/
import Submission.Obl.br3_rw_signed_point_cell_preparation.Preparation
import Submission.Obl.br3_rw_signed_point_cell_preparation.Tolerances
import Submission.Obl.br3_rw_signed_point_cell_preparation.SignedGeometry
import Submission.Obl.br3_rw_signed_point_cell_preparation.Cells
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

namespace Submission.Obl.br3_rw_signed_point_cell_preparation

open Finset
open Submission.Obl.br3_rw_original_marginal_robust_completion (cell)

theorem signed_cell_count_in_ball {σ r : ℝ} (hσ : σ ^ 2 = 1) (hr : 0 < r)
    (P : Finset Plane) (z : Plane) :
    (((P.filter (fun x => dist x z ≤ 2 * r)).image
      (fun x => cell r (SignedChart.point σ x))).card : ℝ) ≤ 49 := by
  classical
  have hh := Submission.Obl.br3_isotropic_grid_projections.integer_box_card
    ((P.filter (fun x => dist x z ≤ 2 * r)).image
      (fun x => cell r (SignedChart.point σ x))) (cell r (SignedChart.point σ z))
    (by norm_num : (0 : ℝ) ≤ 2) (by
      intro i hi j
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      have hdist : dist (SignedChart.point σ x) (SignedChart.point σ z) ≤ r := by
        rw [SignedChart.point_dist hσ]
        linarith [(mem_filter.mp hx).2]
      have hcoord : |SignedChart.point σ x j - SignedChart.point σ z j| ≤ r := by
        calc
          _ ≤ dist (SignedChart.point σ x) (SignedChart.point σ z) := by
            simpa only [Real.dist_eq] using
              PiLp.dist_apply_le (SignedChart.point σ x) (SignedChart.point σ z) j
          _ ≤ r := hdist
      have hscaled : |SignedChart.point σ x j / r - SignedChart.point σ z j / r| ≤ 1 := by
        rw [← sub_div, abs_div, abs_of_pos hr]
        exact (div_le_one hr).mpr hcoord
      simpa only [cell, show (1 : ℝ) + 1 = 2 by norm_num] using
        Submission.Obl.br3_isotropic_grid_projections.floor_sub_abs_le hscaled)
  norm_num at hh
  exact_mod_cast hh

/-- Source upper ball counts pulled through the signed coordinate chart.
The source estimate is extended above radius one by normalization. -/
theorem signed_upper_count {δ η d σ : ℝ} {P : Finset Plane}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hσ : σ ^ 2 = 1) (HU : UpperPopulation δ η d P)
    (z : Plane) {R : ℝ} (hδR : δ ≤ R) :
    ((P.filter (fun x => dist (SignedChart.point σ x) z ≤ R)).card : ℝ) ≤
      ((2 : ℝ) ^ d * δ ^ (-η)) * R ^ d * P.card := by
  classical
  have hR : 0 < R := hδ.trans_le hδR
  have hC : 1 ≤ δ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (neg_nonpos.mpr hη)
  have heq : P.filter (fun x => dist (SignedChart.point σ x) z ≤ R) =
      P.filter (fun x => dist x (SignedChart.inverse σ z) ≤ 2 * R) := by
    ext x
    simp only [mem_filter, SignedChart.point_ball_iff hσ]
  rw [heq]
  have h := HU.count_le hC hd (SignedChart.inverse σ z) (2 * R) (by linarith)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le] at h
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

/-- Actual uniform point laws with global and conditional bounds in the
original signed-chart cells. All parameters precede the source population. -/
theorem signed_point_preparation {d ε : ℝ} (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hε : 0 < ε) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ r : ℝ, 0 < r → r < D →
      ∀ σ : ℝ, σ ^ 2 = 1 →
      ∀ P : Finset Plane, P.Nonempty → UpperPopulation (r * r) η d P →
        LowerPopulation (r * r) η d P →
      ∃ Q : Finset Plane, PreparedPoints d ε r σ P Q := by
  classical
  let η : ℝ := ε / 8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D₀, hD₀, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := ε / 2) (C := 44100) (half_pos hε) (by norm_num)
  refine ⟨η, min (1 / 4) D₀, hη, lt_min (by norm_num) hD₀, ?_⟩
  intro r hr hrD σ hσ P hP HU HL
  have hrquarter : r < 1 / 4 := hrD.trans_le (min_le_left _ _)
  have hr1 : r ≤ 1 := by linarith
  let δ : ℝ := r * r
  have hδ : 0 < δ := mul_pos hr hr
  have hδ1 : δ ≤ 1 := by dsimp [δ]; nlinarith
  have hδr : δ ≤ r := by dsimp [δ]; nlinarith
  have hthird : δ ≤ (2 * r) / 3 := by dsimp [δ]; nlinarith
  have hthird1 : (2 * r) / 3 ≤ 1 := by linarith
  have hbudget (A a : ℝ) (hA : 0 ≤ A) (hAmax : A ≤ 44100)
      (ha : ε / 2 ≤ 2 * (ε - a)) : A * δ ^ (-a) ≤ δ ^ (-ε) := by
    have hpower : δ ^ (ε - a) = r ^ (2 * (ε - a)) := by
      dsimp [δ]
      rw [Real.mul_rpow hr.le hr.le, ← Real.rpow_add hr]
      congr 1
      ring
    have hres : A * δ ^ (ε - a) ≤ 1 := by
      rw [hpower]
      exact (mul_le_mul hAmax (Real.rpow_le_rpow_of_exponent_ge hr hr1 ha)
        (by positivity) (by norm_num)).trans
          (hsmall r hr (hrD.trans_le (min_le_right _ _)))
    calc
      _ = (A * δ ^ (ε - a)) * δ ^ (-ε) := by
        rw [mul_assoc, ← Real.rpow_add hδ]
        congr 1
        congr 1
        ring
      _ ≤ 1 * δ ^ (-ε) := mul_le_mul_of_nonneg_right hres (by positivity)
      _ = _ := one_mul _
  let label (x : Plane) := cell r (SignedChart.point σ x)
  let L : ℝ := δ ^ η * ((2 * r) / 3) ^ d / 49
  have hL : 0 < L := by dsimp [L]; positivity
  have hcount : (δ ^ η * ((2 * r) / 3) ^ d) * ((P.image label).card : ℝ) ≤ 49 := by
    apply PointCells.weighted_image_count_of_centered_lower P id (fun _ => (1 : ℝ)) label
      hP (show 0 < 2 * r by positivity) (by positivity) (by norm_num)
      (fun _ => zero_le_one) (by simpa using (Nat.cast_pos.mpr hP.card_pos : (0 : ℝ) < P.card))
    · intro x hx
      simpa only [sum_const, nsmul_eq_mul, mul_one, id_eq] using
        HL x hx ((2 * r) / 3) hthird hthird1
    · exact signed_cell_count_in_ball hσ hr P
  have hcover : L * ((P.image label).card : ℝ) ≤ 1 := by
    dsimp [L]
    nlinarith only [hcount]
  obtain ⟨Q, hQP, hQmass, hfloors⟩ :=
    PointCells.exists_label_mass_floor P label (fun _ => (1 : ℝ))
      (L := L) (ε := 1 / 100) (fun _ => zero_le_one) hL (by norm_num) hcover
  simp only [sum_const, nsmul_eq_mul, mul_one] at hQmass hfloors
  have hQpop : (99 / 100 : ℝ) * P.card ≤ (Q.card : ℝ) := by
    norm_num at hQmass ⊢
    exact hQmass
  have h2pow : (2 : ℝ) ^ d ≤ 4 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd2).trans
      (by norm_num)
  have h3pow : (3 : ℝ) ^ d ≤ 9 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hd2).trans
      (by norm_num)
  have h2P : (2 : ℝ) ^ d * P.card ≤ 8 * (Q.card : ℝ) := by
    have h4P := mul_le_mul_of_nonneg_right h2pow (Nat.cast_nonneg (α := ℝ) P.card)
    nlinarith [Nat.cast_nonneg (α := ℝ) Q.card]
  refine ⟨Q, hQP, hQpop, ?_, ?_⟩
  · intro z R hrR hR1
    have hR : 0 < R := hr.trans_le hrR
    have hupper := signed_upper_count hδ hδ1 hη.le hd hσ HU z (hδr.trans hrR)
    have hsub : Q.filter (fun x => dist (SignedChart.point σ x) z ≤ R) ⊆
        P.filter (fun x => dist (SignedChart.point σ x) z ≤ R) := filter_subset_filter _ hQP
    change ((Q.filter (fun x => dist (SignedChart.point σ x) z ≤ R)).card : ℝ) ≤ _
    calc
      _ ≤ ((P.filter (fun x => dist (SignedChart.point σ x) z ≤ R)).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ ((2 : ℝ) ^ d * δ ^ (-η)) * R ^ d * P.card := hupper
      _ = (δ ^ (-η) * R ^ d) * ((2 : ℝ) ^ d * P.card) := by ring
      _ ≤ (δ ^ (-η) * R ^ d) * (8 * Q.card) :=
        mul_le_mul_of_nonneg_left h2P (by positivity)
      _ = (8 * δ ^ (-η)) * R ^ d * Q.card := by ring
      _ ≤ δ ^ (-ε) * R ^ d * Q.card := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (hbudget 8 η (by norm_num) (by norm_num) (by dsimp [η]; linarith))
            (Real.rpow_nonneg hR.le _)) (Nat.cast_nonneg _)
  · intro i z R hδR hRr
    let B : Finset Plane := Q.filter (fun x => label x = i)
    let S : Finset Plane := Q.filter (fun x => label x = i ∧ dist (SignedChart.point σ x) z ≤ R)
    change (S.card : ℝ) ≤ δ ^ (-ε) * (R / r) ^ d * B.card
    have hSB : S ⊆ B := by intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
    by_cases hB : (B.card : ℝ) = 0
    · have hSc : (S.card : ℝ) ≤ B.card := Nat.cast_le.mpr (card_le_card hSB)
      rw [hB, mul_zero]
      exact hSc.trans_eq hB
    · have hf : ((1 / 100 : ℝ) * P.card) * L ≤ (B.card : ℝ) := (hfloors i).resolve_left hB
      have hSP : S ⊆ P.filter (fun x => dist (SignedChart.point σ x) z ≤ R) := by
        intro x hx
        exact mem_filter.mpr ⟨hQP (mem_filter.mp hx).1, (mem_filter.mp hx).2.2⟩
      have hupper := (Nat.cast_le.mpr (card_le_card hSP)).trans
        (signed_upper_count hδ hδ1 hη.le hd hσ HU z hδR)
      have hR : 0 < R := hδ.trans_le hδR
      have hpower : δ ^ (-(2 * η)) * δ ^ η = δ ^ (-η) := by
        rw [← Real.rpow_add hδ]
        congr 1
        ring
      have hrad : (R / r) ^ d * ((2 * r) / 3) ^ d = (2 / 3 : ℝ) ^ d * R ^ d := by
        rw [← Real.mul_rpow (by positivity : 0 ≤ R / r) (by positivity : 0 ≤ (2 * r) / 3)]
        have heq : (R / r) * ((2 * r) / 3) = (2 / 3 : ℝ) * R := by field_simp
        rw [heq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 3) hR.le]
      have h32 : (3 : ℝ) ^ d * (2 / 3 : ℝ) ^ d = (2 : ℝ) ^ d := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        norm_num
      have hid : ((4900 * (3 : ℝ) ^ d) * δ ^ (-(2 * η))) * (R / r) ^ d *
          (((1 / 100 : ℝ) * P.card) * L) =
            ((2 : ℝ) ^ d * δ ^ (-η)) * R ^ d * P.card := by
        dsimp [L]
        calc
          _ = (δ ^ (-(2 * η)) * δ ^ η) *
              ((3 : ℝ) ^ d * ((R / r) ^ d * ((2 * r) / 3) ^ d)) * P.card := by ring
          _ = _ := by
            rw [hpower, hrad,
              ← mul_assoc ((3 : ℝ) ^ d) ((2 / 3 : ℝ) ^ d) (R ^ d), h32]
            ring
      have hcountS : (S.card : ℝ) ≤
          ((4900 * (3 : ℝ) ^ d) * δ ^ (-(2 * η))) * (R / r) ^ d * B.card := by
        apply hupper.trans
        rw [← hid]
        exact mul_le_mul_of_nonneg_left hf (by positivity)
      have hcoef : (4900 * (3 : ℝ) ^ d) * δ ^ (-(2 * η)) ≤ δ ^ (-ε) := by
        apply le_trans (mul_le_mul_of_nonneg_right
          (show 4900 * (3 : ℝ) ^ d ≤ 44100 by linarith) (by positivity))
        exact hbudget 44100 (2 * η) (by norm_num) le_rfl (by dsimp [η]; linarith)
      exact hcountS.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) _))
        (Nat.cast_nonneg _))

/-- Uniformity for every source tolerance below one chosen threshold,
with the quantifier order of the signed point preparation obligation. -/
theorem signed_point_preparation_uniform (d ε : ℝ) (hd : 0 < d) (hd2 : d ≤ 2)
    (hε : 0 < ε) :
    ∃ η₀ D : ℝ, 0 < η₀ ∧ 0 < D ∧
      ∀ η r : ℝ, 0 < η → η < η₀ → 0 < r → r < D → r < 1 →
      ∀ P : Finset Plane, P.Nonempty → UpperPopulation (r * r) η d P →
        LowerPopulation (r * r) η d P →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ Q : Finset Plane, PreparedPoints d ε r σ P Q := by
  obtain ⟨η₀, D, hη₀, hD, H⟩ := signed_point_preparation hd.le hd2 hε
  refine ⟨η₀, D, hη₀, hD, ?_⟩
  intro η r hη hηη hr hrD hr1 P hP HU HL σ hσ
  have hδ : 0 < r * r := mul_pos hr hr
  have hδ1 : r * r ≤ 1 := by nlinarith
  apply H r hr hrD σ (by rcases hσ with rfl | rfl <;> norm_num) P hP
  · exact upperPopulation_mono_eta hδ hδ1 hηη.le HU
  · exact lowerPopulation_mono_eta hδ hδ1 hηη.le HL

end Submission.Obl.br3_rw_signed_point_cell_preparation
