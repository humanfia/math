/- Adapted from LOT o169, branch x0619, file ZoomGeometry.lean. -/
import Submission.Obl.br3_rw_degree_controlled_collision_localization.Interfaces
import Submission.Obl.br3_rw_original_marginal_robust_completion.CellZoom

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open Submission.Obl.br3_rw_original_marginal_robust_completion
  (cellZoom cellUnzoom cellZoom_injective cellZoom_dist cellZoom_coord cellZoom_support
    cellZoom_cellUnzoom cellUnzoom_cellZoom)
open Submission.Lib.BR3Incidence (plane_dist_sq)

/-- A fixed coordinate contraction keeps points and incident lines in the
original bounded slope/intercept chart. -/
noncomputable def compressPoint (x : Plane) : Plane :=
  WithLp.toLp 2 ![x 0 / 2, x 1 / 4]

noncomputable def expandPoint (x : Plane) : Plane :=
  WithLp.toLp 2 ![2 * x 0, 4 * x 1]

theorem expand_compress (x : Plane) : expandPoint (compressPoint x) = x := by
  ext j
  fin_cases j <;> simp [expandPoint, compressPoint] <;> ring

theorem compress_expand (x : Plane) : compressPoint (expandPoint x) = x := by
  ext j
  fin_cases j <;> simp [expandPoint, compressPoint]

theorem compressPoint_injective : Function.Injective compressPoint :=
  Function.LeftInverse.injective expand_compress

theorem compressPoint_dist_lower (x y : Plane) :
    dist x y / 4 ≤ dist (compressPoint x) (compressPoint y) := by
  have h0 : 0 ≤ dist x y := dist_nonneg
  have h1 : 0 ≤ dist (compressPoint x) (compressPoint y) := dist_nonneg
  have hsq := plane_dist_sq (compressPoint x) (compressPoint y)
  have hsq' := plane_dist_sq x y
  change dist (compressPoint x) (compressPoint y) ^ 2 =
    (x 0 / 2 - y 0 / 2) ^ 2 + (x 1 / 4 - y 1 / 4) ^ 2 at hsq
  nlinarith [sq_nonneg (x 0 - y 0)]

theorem compressPoint_dist_upper (x y : Plane) :
    dist (compressPoint x) (compressPoint y) ≤ dist x y / 2 := by
  have h0 : 0 ≤ dist x y := dist_nonneg
  have h1 : 0 ≤ dist (compressPoint x) (compressPoint y) := dist_nonneg
  have hsq := plane_dist_sq (compressPoint x) (compressPoint y)
  have hsq' := plane_dist_sq x y
  change dist (compressPoint x) (compressPoint y) ^ 2 =
    (x 0 / 2 - y 0 / 2) ^ 2 + (x 1 / 4 - y 1 / 4) ^ 2 at hsq
  nlinarith [sq_nonneg (x 1 - y 1)]

noncomputable def pointZoom (a : ℝ) (i : Fin 2 → ℤ) (x : Plane) : Plane :=
  compressPoint (cellZoom a i x)

noncomputable def pointUnzoom (a : ℝ) (i : Fin 2 → ℤ) (x : Plane) : Plane :=
  cellUnzoom a i (expandPoint x)

theorem pointUnzoom_pointZoom {a : ℝ} (ha : 0 < a) (i : Fin 2 → ℤ) (x : Plane) :
    pointUnzoom a i (pointZoom a i x) = x := by
  simp only [pointUnzoom, pointZoom, expand_compress, cellUnzoom_cellZoom ha]

theorem pointZoom_pointUnzoom {a : ℝ} (ha : 0 < a) (i : Fin 2 → ℤ) (x : Plane) :
    pointZoom a i (pointUnzoom a i x) = x := by
  simp only [pointZoom, pointUnzoom, cellZoom_cellUnzoom ha, compress_expand]

theorem pointZoom_injective {a : ℝ} (ha : 0 < a) (i : Fin 2 → ℤ) :
    Function.Injective (pointZoom a i) :=
  Function.LeftInverse.injective (pointUnzoom_pointZoom ha i)

theorem pointZoom_dist_lower {a : ℝ} (ha : 0 < a) (i : Fin 2 → ℤ) (x y : Plane) :
    dist x y / (4 * a) ≤ dist (pointZoom a i x) (pointZoom a i y) := by
  have h := compressPoint_dist_lower (cellZoom a i x) (cellZoom a i y)
  rw [cellZoom_dist ha] at h
  simpa only [pointZoom, div_div, mul_comm a (4 : ℝ)] using h

theorem pointZoom_dist_upper {a : ℝ} (ha : 0 < a) (i : Fin 2 → ℤ) (x y : Plane) :
    dist (pointZoom a i x) (pointZoom a i y) ≤ dist x y / (2 * a) := by
  have h := compressPoint_dist_upper (cellZoom a i x) (cellZoom a i y)
  rw [cellZoom_dist ha] at h
  simpa only [pointZoom, div_div, mul_comm a (2 : ℝ)] using h

theorem pointZoom_zero {a : ℝ} (ha : 0 < a) (i : Fin 2 → ℤ) (x : Plane) :
    pointZoom a i x 0 = (x 0 / a - (i 0 : ℝ)) / 2 := by
  change cellZoom a i x 0 / 2 = _
  rw [cellZoom_coord ha]

theorem pointZoom_one {a : ℝ} (ha : 0 < a) (i : Fin 2 → ℤ) (x : Plane) :
    pointZoom a i x 1 = (x 1 / a - (i 1 : ℝ)) / 4 := by
  change cellZoom a i x 1 / 4 = _
  rw [cellZoom_coord ha]

theorem pointZoom_support {a : ℝ} (ha : 0 < a) {i : Fin 2 → ℤ} {x : Plane}
    (hx : pointTag a x = i) :
    pointZoom a i x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      pointZoom a i x 1 ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  have hh := cellZoom_support ha hx
  change cellZoom a i x 0 / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
    cellZoom a i x 1 / 4 ∈ Set.Icc (0 : ℝ) (1 / 4)
  constructor <;> constructor
  · linarith [(hh 0).1]
  · linarith [(hh 0).2]
  · linarith [(hh 1).1]
  · linarith [(hh 1).2]

/-- Actual conditional point ball counts transfer to the relative precision.
The condition is on the original point subset in its original spatial cell. -/
theorem pointZoom_nonconcentrated {ρ a d C : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (hd : 0 ≤ d) (hC : 1 ≤ C) (i : Fin 2 → ℤ) (Q : Finset Plane)
    (hNC : ∀ (z : Plane) (R : ℝ), ρ ≤ R → R ≤ a →
      ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ C * (R / a) ^ d * Q.card) :
    Submission.Lib.BR3Incidence.Nonconcentrated (ρ / (4 * a)) d (C * 4 ^ d)
      (Q.image (pointZoom a i)) := by
  classical
  intro z R hR hR1
  have hRpos : 0 < R := (div_pos hρ (by positivity)).trans_le hR
  have hcard : (Q.image (pointZoom a i)).card = Q.card :=
    Finset.card_image_of_injective Q (pointZoom_injective ha i)
  by_cases hsmall : R ≤ 1 / 4
  · have hsub : (Q.image (pointZoom a i)).filter (fun y => dist y z ≤ R) ⊆
        (Q.filter (fun x => dist x (pointUnzoom a i z) ≤ 4 * a * R)).image
          (pointZoom a i) := by
      intro y hy
      obtain ⟨hyQ, hyR⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyQ
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
      have hlower := pointZoom_dist_lower ha i x (pointUnzoom a i z)
      rw [pointZoom_pointUnzoom ha] at hlower
      have hh := (div_le_iff₀ (show 0 < 4 * a by positivity)).mp (hlower.trans hyR)
      simpa only [mul_comm] using hh
    have hscale : ρ ≤ 4 * a * R := by
      have hh := (div_le_iff₀ (by positivity : 0 < 4 * a)).mp hR
      nlinarith
    have hscalea : 4 * a * R ≤ a := by nlinarith
    have hbound := hNC (pointUnzoom a i z) (4 * a * R) hscale hscalea
    have hquot : 4 * a * R / a = 4 * R := by field_simp
    rw [hquot, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hRpos.le] at hbound
    calc
      _ ≤ (((Q.filter (fun x => dist x (pointUnzoom a i z) ≤ 4 * a * R)).image
          (pointZoom a i)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ ((Q.filter (fun x => dist x (pointUnzoom a i z) ≤ 4 * a * R)).card : ℝ) :=
        Nat.cast_le.mpr Finset.card_image_le
      _ ≤ C * (4 ^ d * R ^ d) * Q.card := hbound
      _ = _ := by rw [hcard]; ring
  · have hfourR : 1 ≤ 4 * R := by linarith
    have hfac : 1 ≤ C * (4 * R) ^ d :=
      one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hfourR hd)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hRpos.le] at hfac
    calc
      _ ≤ ((Q.image (pointZoom a i)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ ≤ (C * (4 ^ d * R ^ d)) * (Q.image (pointZoom a i)).card :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) hfac
      _ = _ := by ring

/-- The induced affine transformation of the original line parameters. -/
noncomputable def lineZoom (a : ℝ) (i : Fin 2 → ℤ) (l : Plane) : Plane :=
  WithLp.toLp 2 ![l 0 / 2, (l 0 * (i 0 : ℝ) + l 1 / a - (i 1 : ℝ)) / 4]

theorem lineZoom_zero (a : ℝ) (i : Fin 2 → ℤ) (l : Plane) :
    lineZoom a i l 0 = l 0 / 2 := rfl

theorem lineZoom_one (a : ℝ) (i : Fin 2 → ℤ) (l : Plane) :
    lineZoom a i l 1 = (l 0 * (i 0 : ℝ) + l 1 / a - (i 1 : ℝ)) / 4 := rfl

theorem lineZoom_injective {a : ℝ} (ha : 0 < a) (i : Fin 2 → ℤ) :
    Function.Injective (lineZoom a i) := by
  intro l l' h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  rw [lineZoom_zero, lineZoom_zero] at h0
  rw [lineZoom_one, lineZoom_one] at h1
  have hl0 : l 0 = l' 0 := by linarith
  have hl1 : l 1 = l' 1 := by
    rw [hl0] at h1
    have hdiv : l 1 / a = l' 1 / a := by linarith
    exact (div_left_inj' ha.ne').mp hdiv
  ext j
  fin_cases j
  · exact hl0
  · exact hl1

theorem zoom_residual {a : ℝ} (ha : 0 < a) (i : Fin 2 → ℤ) (x l : Plane) :
    pointZoom a i x 1 - lineZoom a i l 0 * pointZoom a i x 0 - lineZoom a i l 1 =
      (x 1 - l 0 * x 0 - l 1) / (4 * a) := by
  rw [pointZoom_zero ha, pointZoom_one ha, lineZoom_zero, lineZoom_one]
  field_simp
  ring

theorem zoom_incident {ρ a : ℝ} (ha : 0 < a) (i : Fin 2 → ℤ) {x l : Plane}
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |pointZoom a i x 1 - lineZoom a i l 0 * pointZoom a i x 0 - lineZoom a i l 1| ≤
      ρ / (4 * a) := by
  rw [zoom_residual ha, abs_div, abs_of_pos (by positivity : 0 < 4 * a)]
  exact div_le_div_of_nonneg_right hinc (by positivity)

theorem lineZoom_support {ρ a : ℝ} (ha : 0 < a) (hρa : ρ ≤ a)
    {i : Fin 2 → ℤ} {x l : Plane} (hx : pointTag a x = i)
    (hl : |l 0| ≤ 1) (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |lineZoom a i l 0| ≤ 1 ∧ |lineZoom a i l 1| ≤ 1 := by
  have hslope : |lineZoom a i l 0| ≤ 1 / 2 := by
    rw [lineZoom_zero, abs_div]
    norm_num
    linarith
  have hpoint := pointZoom_support ha hx
  have hres := zoom_incident ha i hinc
  have hwidth : ρ / (4 * a) ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hx0 : |pointZoom a i x 0| ≤ 1 / 2 := by
    rw [abs_of_nonneg hpoint.1.1]
    exact hpoint.1.2
  have hx1 : |pointZoom a i x 1| ≤ 1 / 4 := by
    rw [abs_of_nonneg hpoint.2.1]
    exact hpoint.2.2
  have hprod : |lineZoom a i l 0 * pointZoom a i x 0| ≤ 1 / 4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (lineZoom a i l 0), abs_nonneg (pointZoom a i x 0)]
  constructor
  · linarith
  · have hh := abs_add_le (pointZoom a i x 1 - lineZoom a i l 0 * pointZoom a i x 0)
      (-(pointZoom a i x 1 - lineZoom a i l 0 * pointZoom a i x 0 - lineZoom a i l 1))
    have hh' := abs_sub (pointZoom a i x 1) (lineZoom a i l 0 * pointZoom a i x 0)
    rw [show pointZoom a i x 1 - lineZoom a i l 0 * pointZoom a i x 0 +
      -(pointZoom a i x 1 - lineZoom a i l 0 * pointZoom a i x 0 - lineZoom a i l 1) =
      lineZoom a i l 1 by ring, abs_neg] at hh
    linarith

end Submission.Obl.br3_rw_degree_controlled_collision_localization
