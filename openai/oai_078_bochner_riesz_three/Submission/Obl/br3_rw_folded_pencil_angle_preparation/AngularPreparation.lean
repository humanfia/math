/-
Adapted from this LOT tree, o162, branch x0587, commit b6738e8.
Source: Submission/Obl/br3_rw_small_slope_preprojection_extraction/AngularPreparation.lean.
Module paths and namespaces changed for the frozen o171 child.
-/
import Submission.Obl.br3_rw_folded_pencil_angle_preparation.Preparation
import Submission.Obl.br3_rw_folded_pencil_angle_preparation.Tolerances
import Submission.Obl.br3_rw_folded_pencil_angle_preparation.SignedGeometry
import Submission.Obl.br3_rw_folded_pencil_angle_preparation.Cells
import Submission.Lib.BR3AffineGain.Affine.SamplingGeometry

namespace Submission.Obl.br3_rw_folded_pencil_angle_preparation

open Finset

/-- Fine rounding and folding preserve source slope interval counts up to
an absolute constant. Only the original pencil is used in this estimate. -/
theorem folded_slope_count {δ η s : ℝ} {T : Finset Plane} {x : Plane}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : |x 0| ≤ 1) (HU : UpperPopulation δ η s T)
    (hinc : ∀ l ∈ T, |Submission.Lib.BR3Incidence.residual x l| ≤ δ)
    (z : ℝ) {R : ℝ} (hδR : δ ≤ R) :
    ((T.filter (fun l => |SignedChart.slope δ (SignedChart.tag δ l) - z| ≤ R)).card : ℝ) ≤
      (32 * δ ^ (-η)) * R ^ s * T.card := by
  classical
  have hR : 0 < R := hδ.trans_le hδR
  let A := T.filter (fun l => z - 2 * R ≤ l 0 ∧ l 0 ≤ z + 2 * R)
  let B := T.filter (fun l => -z - 2 * R ≤ l 0 ∧ l 0 ≤ -z + 2 * R)
  have hsub : T.filter (fun l => |SignedChart.slope δ (SignedChart.tag δ l) - z| ≤ R) ⊆ A ∪ B := by
    intro l hl
    obtain ⟨hlT, hclose⟩ := mem_filter.mp hl
    have habs : abs (|l 0| - z) ≤ 2 * R := by
      calc
        _ ≤ abs (|l 0| - SignedChart.slope δ (SignedChart.tag δ l)) +
            |SignedChart.slope δ (SignedChart.tag δ l) - z| := abs_sub_le _ _ _
        _ ≤ δ + R := add_le_add (SignedChart.tag_slope_close hδ l) hclose
        _ ≤ _ := by linarith
    have hh := abs_le.mp habs
    by_cases hl0 : 0 ≤ l 0
    · apply mem_union_left
      exact mem_filter.mpr ⟨hlT, by rw [abs_of_nonneg hl0] at hh; constructor <;> linarith⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨hlT, by rw [abs_of_neg (lt_of_not_ge hl0)] at hh; constructor <;> linarith⟩
  have hC : 1 ≤ δ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (neg_nonpos.mpr hη)
  have hinterval (a : ℝ) :
      ((T.filter (fun l => a - 2 * R ≤ l 0 ∧ l 0 ≤ a + 2 * R)).card : ℝ) ≤
        δ ^ (-η) * (16 * R) ^ s * T.card := by
    have h := Submission.Lib.BR3AffineGain.Affine.Sampling.slope_interval_count_le
      hδ hs hC hx hinc HU (a - 2 * R) (a + 2 * R)
    have hw : |a + 2 * R - (a - 2 * R)| = 4 * R := by
      rw [show a + 2 * R - (a - 2 * R) = 4 * R by ring, abs_of_pos (by positivity)]
    simpa only [hw, max_eq_right (show δ ≤ 4 * R by linarith),
      show 4 * (4 * R) = 16 * R by ring] using h
  have hp : (16 : ℝ) ^ s ≤ 16 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hs1
  calc
    _ ≤ (A.card : ℝ) + B.card := by exact_mod_cast (card_le_card hsub).trans (card_union_le A B)
    _ ≤ δ ^ (-η) * (16 * R) ^ s * T.card + δ ^ (-η) * (16 * R) ^ s * T.card :=
      add_le_add (hinterval z) (hinterval (-z))
    _ = (2 * (16 : ℝ) ^ s * δ ^ (-η)) * R ^ s * T.card := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) hR.le]
      ring
    _ ≤ _ := by
      have hc : 2 * (16 : ℝ) ^ s * δ ^ (-η) ≤ 32 * δ ^ (-η) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hδ.le _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hR.le _)) (Nat.cast_nonneg _)

/-- A source parameter ball meets at most nine original coarse bins of the
rounded folded slopes. No grid nesting or boundary assumption is needed. -/
theorem folded_bin_count_in_ball {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hδr : δ ≤ r)
    (T : Finset Plane) (z : Plane) :
    (((T.filter (fun l => dist l z ≤ r)).image
      (fun l => ⌊SignedChart.slope δ (SignedChart.tag δ l) / r⌋)).card : ℝ) ≤ 9 := by
  classical
  let a := fun l : Plane => SignedChart.slope δ (SignedChart.tag δ l)
  let j : ℤ := ⌊a z / r⌋
  have hsub : (T.filter (fun l => dist l z ≤ r)).image (fun l => ⌊a l / r⌋) ⊆
      Icc (j - 4) (j + 4) := by
    intro i hi
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
    have hcoord : |l 0 - z 0| ≤ r := by
      calc
        _ ≤ dist l z := by simpa only [Real.dist_eq] using PiLp.dist_apply_le l z 0
        _ ≤ r := (mem_filter.mp hl).2
    have habs : abs (|l 0| - |z 0|) ≤ r := (abs_abs_sub_abs_le_abs_sub _ _).trans hcoord
    have hclose : |a l - a z| ≤ 3 * r := by
      calc
        _ ≤ abs (a l - |l 0|) + abs (|l 0| - a z) := abs_sub_le _ _ _
        _ ≤ abs (a l - |l 0|) + (abs (|l 0| - |z 0|) + abs (|z 0| - a z)) := by
          gcongr
          exact abs_sub_le _ _ _
        _ ≤ δ + (r + δ) := by
          apply add_le_add
          · simpa only [abs_sub_comm] using SignedChart.tag_slope_close hδ l
          · exact add_le_add habs (SignedChart.tag_slope_close hδ z)
        _ ≤ _ := by linarith
    have hscaled : |a l / r - a z / r| ≤ 3 := by
      rw [← sub_div, abs_div, abs_of_pos hr]
      exact (div_le_iff₀ hr).mpr (by linarith)
    have hf := Submission.Obl.br3_isotropic_grid_projections.floor_sub_abs_le hscaled
    have hfi : |⌊a l / r⌋ - j| ≤ (4 : ℤ) := by exact_mod_cast hf
    exact mem_Icc.mpr (by have hh := abs_le.mp hfi; constructor <;> omega)
  have hcard := card_le_card hsub
  have hIcc : (Icc (j - 4) (j + 4)).card = 9 := by simp only [Int.card_Icc]; omega
  exact_mod_cast hcard.trans_eq hIcc

theorem folded_pencil_preparation {s ε : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 < ε) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ r : ℝ, 0 < r → r < D →
      ∀ (x : Plane) (T : Finset Plane), |x 0| ≤ 1 →
        UpperPopulation (r * r) η s T → LowerPopulation (r * r) η s T →
        (∀ l ∈ T, |Submission.Lib.BR3Incidence.residual x l| ≤ r * r) →
      ∃ V : Finset Plane, PreparedPencil s ε r T V := by
  classical
  let η : ℝ := ε / 8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D₀, hD₀, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := ε / 2) (C := 86400) (half_pos hε) (by norm_num)
  refine ⟨η, min (1 / 4) D₀, hη, lt_min (by norm_num) hD₀, ?_⟩
  intro r hr hrD x T hx HU HL hinc
  obtain hT | hT := T.eq_empty_or_nonempty
  · refine ⟨∅, ?_⟩
    simp [PreparedPencil, hT]
  have hrquarter : r < 1 / 4 := hrD.trans_le (min_le_left _ _)
  have hr1 : r ≤ 1 := by linarith
  let δ : ℝ := r * r
  have hδ : 0 < δ := mul_pos hr hr
  have hδ1 : δ ≤ 1 := by dsimp [δ]; nlinarith
  have hδr : δ ≤ r := by dsimp [δ]; nlinarith
  have hthird : δ ≤ r / 3 := by dsimp [δ]; nlinarith
  have hthird1 : r / 3 ≤ 1 := by linarith
  have hbudget (A a : ℝ) (hA : 0 ≤ A) (hAmax : A ≤ 86400)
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
  let a (l : Plane) : ℝ := SignedChart.slope δ (SignedChart.tag δ l)
  let label (l : Plane) : ℤ := ⌊a l / r⌋
  let L : ℝ := δ ^ η * (r / 3) ^ s / 9
  have hL : 0 < L := by dsimp [L]; positivity
  have hcount : (δ ^ η * (r / 3) ^ s) * ((T.image label).card : ℝ) ≤ 9 := by
    apply PointCells.weighted_image_count_of_centered_lower T id (fun _ => (1 : ℝ)) label
      hT hr (by positivity) (by norm_num) (fun _ => zero_le_one)
      (by simpa using (Nat.cast_pos.mpr hT.card_pos : (0 : ℝ) < T.card))
    · intro l hl
      simpa only [sum_const, nsmul_eq_mul, mul_one, id_eq] using HL l hl (r / 3) hthird hthird1
    · exact folded_bin_count_in_ball hδ hr hδr T
  have hcover : L * ((T.image label).card : ℝ) ≤ 1 := by dsimp [L]; nlinarith only [hcount]
  obtain ⟨V, hVT, hVmass, hfloors⟩ := PointCells.exists_label_mass_floor T label (fun _ => (1 : ℝ))
    (L := L) (ε := 1 / 100) (fun _ => zero_le_one) hL (by norm_num) hcover
  simp only [sum_const, nsmul_eq_mul, mul_one] at hVmass hfloors
  have hVpop : (99 / 100 : ℝ) * T.card ≤ (V.card : ℝ) := by norm_num at hVmass ⊢; exact hVmass
  have hTV : (T.card : ℝ) ≤ 2 * V.card := by nlinarith [Nat.cast_nonneg (α := ℝ) V.card]
  have h3pow : (3 : ℝ) ^ s ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hs1
  refine ⟨V, hVT, hVpop, ?_, ?_⟩
  · intro z R hrR hR1
    have hR : 0 < R := hr.trans_le hrR
    have hsub : V.filter (fun l => |a l - z| ≤ R) ⊆ T.filter (fun l => |a l - z| ≤ R) :=
      filter_subset_filter _ hVT
    calc
      ((V.filter (fun l => |a l - z| ≤ R)).card : ℝ) ≤
          ((T.filter (fun l => |a l - z| ≤ R)).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ (32 * δ ^ (-η)) * R ^ s * T.card :=
        folded_slope_count hδ hδ1 hη.le hs hs1 hx HU hinc z (hδr.trans hrR)
      _ ≤ (32 * δ ^ (-η)) * R ^ s * (2 * V.card) :=
        mul_le_mul_of_nonneg_left hTV (by positivity)
      _ = (64 * δ ^ (-η)) * R ^ s * V.card := by ring
      _ ≤ δ ^ (-ε) * R ^ s * V.card := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbudget 64 η (by norm_num) (by norm_num)
          (by dsimp [η]; linarith)) (Real.rpow_nonneg hR.le _)) (Nat.cast_nonneg _)
  · intro i z R hδR hRr
    let B : Finset Plane := V.filter (fun l => label l = i)
    let S : Finset Plane := V.filter (fun l => label l = i ∧ |a l - z| ≤ R)
    change (S.card : ℝ) ≤ δ ^ (-ε) * (R / r) ^ s * B.card
    have hSB : S ⊆ B := by intro l hl; exact mem_filter.mpr ⟨(mem_filter.mp hl).1, (mem_filter.mp hl).2.1⟩
    by_cases hB : (B.card : ℝ) = 0
    · have hSc : (S.card : ℝ) ≤ B.card := Nat.cast_le.mpr (card_le_card hSB)
      rw [hB, mul_zero]
      exact hSc.trans_eq hB
    · have hf : ((1 / 100 : ℝ) * T.card) * L ≤ (B.card : ℝ) := (hfloors i).resolve_left hB
      have hST : S ⊆ T.filter (fun l => |a l - z| ≤ R) := by
        intro l hl
        exact mem_filter.mpr ⟨hVT (mem_filter.mp hl).1, (mem_filter.mp hl).2.2⟩
      have hupper := (Nat.cast_le.mpr (card_le_card hST)).trans
        (folded_slope_count hδ hδ1 hη.le hs hs1 hx HU hinc z hδR)
      have hR : 0 < R := hδ.trans_le hδR
      have hpower : δ ^ (-(2 * η)) * δ ^ η = δ ^ (-η) := by
        rw [← Real.rpow_add hδ]; congr 1; ring
      have hrad : (R / r) ^ s * (r / 3) ^ s = (1 / 3 : ℝ) ^ s * R ^ s := by
        rw [← Real.mul_rpow (by positivity : 0 ≤ R / r) (by positivity : 0 ≤ r / 3)]
        have heq : (R / r) * (r / 3) = (1 / 3 : ℝ) * R := by field_simp
        rw [heq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 3) hR.le]
      have h31 : (3 : ℝ) ^ s * (1 / 3 : ℝ) ^ s = 1 := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        norm_num
      have hid : ((28800 * (3 : ℝ) ^ s) * δ ^ (-(2 * η))) * (R / r) ^ s *
          (((1 / 100 : ℝ) * T.card) * L) = (32 * δ ^ (-η)) * R ^ s * T.card := by
        dsimp [L]
        calc
          _ = 32 * (δ ^ (-(2 * η)) * δ ^ η) *
              ((3 : ℝ) ^ s * ((R / r) ^ s * (r / 3) ^ s)) * T.card := by ring
          _ = _ := by
            rw [hpower, hrad, ← mul_assoc ((3 : ℝ) ^ s) ((1 / 3 : ℝ) ^ s) (R ^ s), h31]
            ring
      have hcountS : (S.card : ℝ) ≤
          ((28800 * (3 : ℝ) ^ s) * δ ^ (-(2 * η))) * (R / r) ^ s * B.card := by
        apply hupper.trans
        rw [← hid]
        exact mul_le_mul_of_nonneg_left hf (by positivity)
      have hcoef : (28800 * (3 : ℝ) ^ s) * δ ^ (-(2 * η)) ≤ δ ^ (-ε) := by
        apply le_trans (mul_le_mul_of_nonneg_right
          (show 28800 * (3 : ℝ) ^ s ≤ 86400 by linarith) (by positivity))
        exact hbudget 86400 (2 * η) (by norm_num) le_rfl (by dsimp [η]; linarith)
      exact hcountS.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) _))
        (Nat.cast_nonneg _))

/-- The folded angular preparation is uniform in every smaller positive
source tolerance. The bounds, separation and nonemptiness assumptions of
the frozen child are stronger than this statement needs. -/
theorem folded_pencil_preparation_uniform (s ε : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hε : 0 < ε) :
    ∃ η₀ D : ℝ, 0 < η₀ ∧ 0 < D ∧
      ∀ η r : ℝ, 0 < η → η < η₀ → 0 < r → r < D → r < 1 →
      ∀ (x : Plane) (T : Finset Plane), |x 0| ≤ 1 →
        UpperPopulation (r * r) η s T → LowerPopulation (r * r) η s T →
        (∀ l ∈ T, |Submission.Lib.BR3Incidence.residual x l| ≤ r * r) →
      ∃ V : Finset Plane, PreparedPencil s ε r T V := by
  obtain ⟨η₀, D, hη₀, hD, H⟩ := folded_pencil_preparation hs.le hs1 hε
  refine ⟨η₀, D, hη₀, hD, ?_⟩
  intro η r hη hηη hr hrD hr1 x T hx HU HL hinc
  have hδ : 0 < r * r := mul_pos hr hr
  have hδ1 : r * r ≤ 1 := by nlinarith
  exact H r hr hrD x T hx
    (upperPopulation_mono_eta hδ hδ1 hηη.le HU)
    (lowerPopulation_mono_eta hδ hδ1 hηη.le HL) hinc

end Submission.Obl.br3_rw_folded_pencil_angle_preparation
