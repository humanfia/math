import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LocalLists
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.NominalGrid

/-!
# The incoming coarse label lists the geometric localizer of a site

Paper, Section 11, "A faithful aperture and the incoming information": the localizer has
the coarser width (`b_* ≤ u_t - h`), so the incoming coarse label determines it up to a
bounded list. Here the localizer of a site is the literal nominal grid label
`nominalGridLocalizerLabel ε r s_v c W Y` (time box at depth `r`, velocity cell of side
`s_v`, transported position cell of side `ε^r s_v` at the anchor of the box), and the
incoming label records an anchor time `a` and centres `(v_c, x_c)` with
`|a - c| ≤ C_a`, `‖W - v_c‖ ≤ C_v`, `‖Y + (a - c) W - x_c‖ ≤ C_x`.
-/

open scoped BigOperators

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
open Submission.Obl.br3_critical_packet_forced_root_reduction.PacketSystem

/-- The nominal grid localizer labels listed by an incoming coarse label. -/
noncomputable def localizerList (ε r sv a : ℝ) (vc xc : E2) (Kt Nv Nx : ℕ) :
    Finset LocalizerGridLabel :=
  (Finset.Icc (⌊a * 2 ^ TimeBoxes.exponent ε r⌋ - Kt)
    (⌊a * 2 ^ TimeBoxes.exponent ε r⌋ + Kt)).biUnion (fun k =>
      ((nearCells sv vc Nv) ×ˢ
        (nearCells (ε ^ r * sv) (xc + (nominalGridAnchor ε r k - a) • vc) Nx)).image
          (fun x => (k, x.1, x.2)))

theorem card_localizerList_le (ε r sv a : ℝ) (vc xc : E2) (Kt Nv Nx : ℕ) :
    (localizerList ε r sv a vc xc Kt Nv Nx).card ≤
      (2 * Kt + 1) * ((2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2) := by
  unfold localizerList
  refine (Finset.card_biUnion_le).trans ?_
  have hterm : ∀ k ∈ Finset.Icc (⌊a * 2 ^ TimeBoxes.exponent ε r⌋ - Kt)
      (⌊a * 2 ^ TimeBoxes.exponent ε r⌋ + Kt),
      (((nearCells sv vc Nv) ×ˢ
        (nearCells (ε ^ r * sv) (xc + (nominalGridAnchor ε r k - a) • vc) Nx)).image
          (fun x => (k, x.1, x.2))).card ≤ (2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2 := by
    intro k _
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, card_nearCells, card_nearCells]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
  apply Nat.mul_le_mul_right
  omega

theorem localizerGridIndex_eq (s : ℝ) (v : E2) :
    localizerGridIndex s v = (⌊v 0 / s⌋, ⌊v 1 / s⌋) := by
  unfold localizerGridIndex Submission.Obl.br3_fixed_shape_cap_standardization.gridIndex
  simp [Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex]

/-- **Localizer list.** The nominal grid localizer of a site is listed by its incoming
coarse label. -/
theorem localizerLabel_mem_localizerList {ε r sv : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 ≤ r)
    (hsv : 0 < sv) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (W Y : E2) (a : ℝ) (vc xc : E2)
    {Ca Cv Cx : ℝ} (ha : |a - c| ≤ Ca) (hv : ‖W - vc‖ ≤ Cv) (hx : ‖Y + (a - c) • W - xc‖ ≤ Cx)
    (Kt Nv Nx : ℕ) (hKt : Ca * 2 ^ TimeBoxes.exponent ε r + 2 ≤ Kt) (hNv : Cv / sv + 1 ≤ Nv)
    (hNx : (Cx + (ε ^ r / 2 + Ca) * Cv) / (ε ^ r * sv) + 1 ≤ Nx) :
    nominalGridLocalizerLabel ε r sv c W Y ∈ localizerList ε r sv a vc xc Kt Nv Nx := by
  set n := TimeBoxes.exponent ε r with hn
  set k := TimeBoxes.box n c with hk
  set Cr := nominalGridAnchor ε r k with hCr
  have hsc : 0 < ε ^ r := Real.rpow_pos_of_pos he r
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  -- the time box
  have hbox := TimeBoxes.box_bounds n hc
  have hkmem : k ∈ Finset.Icc (⌊a * 2 ^ n⌋ - Kt) (⌊a * 2 ^ n⌋ + Kt) := by
    have f1 := Int.floor_le (a * 2 ^ n)
    have f2 := Int.lt_floor_add_one (a * 2 ^ n)
    have hdiff : |a * 2 ^ n - c * 2 ^ n| ≤ Ca * 2 ^ n := by
      rw [← sub_mul, abs_mul, abs_of_pos hN]
      exact mul_le_mul_of_nonneg_right ha hN.le
    rw [abs_le] at hdiff
    have hKt' : Ca * 2 ^ n + 2 ≤ (Kt : ℝ) := hKt
    obtain ⟨-, -, hb1, hb2⟩ := hbox
    rw [Finset.mem_Icc]
    constructor
    · have : ((⌊a * 2 ^ n⌋ - Kt : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (k : ℝ) ≤ ((⌊a * 2 ^ n⌋ + Kt : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  -- the anchor is within half a box of the site time
  have hsite := nominalGridLocalizer_site_bounds he he1 hr hsv hc W Y
  have hloc : nominalLocalTime (ε ^ r) Cr c ∈ Set.Icc (0 : ℝ) 1 := hsite.2.1
  have hcCr : |c - Cr| ≤ ε ^ r / 2 := by
    unfold nominalLocalTime at hloc
    obtain ⟨h0, h1⟩ := hloc
    have e1 : (c - Cr) / ε ^ r * ε ^ r = c - Cr := by field_simp
    rw [abs_le]
    constructor <;> nlinarith
  -- velocity and transported position
  have hvel : ∀ q : Fin 2, |vc q - W q| ≤ Cv := by
    intro q
    have := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm (W - vc) q).trans hv
    rw [abs_sub_comm]
    simpa only [PiLp.sub_apply] using this
  have hpos : ∀ q : Fin 2, |(xc + (Cr - a) • vc) q - (Y + (Cr - c) • W) q| ≤
      Cx + (ε ^ r / 2 + Ca) * Cv := by
    intro q
    have hkey : Y + (Cr - c) • W - (xc + (Cr - a) • vc) =
        (Y + (a - c) • W - xc) + (Cr - a) • (W - vc) := by module
    have hnorm : ‖Y + (Cr - c) • W - (xc + (Cr - a) • vc)‖ ≤ Cx + (ε ^ r / 2 + Ca) * Cv := by
      rw [hkey]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hCra : |Cr - a| ≤ ε ^ r / 2 + Ca := by
        have := abs_sub_le Cr c a
        rw [abs_sub_comm Cr c, abs_sub_comm c a] at this
        linarith
      have hCv0 : 0 ≤ Cv := (norm_nonneg _).trans hv
      have hCa0 : 0 ≤ Ca := (abs_nonneg _).trans ha
      have := mul_le_mul hCra hv (norm_nonneg _) (by positivity)
      linarith
    have := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm _ q).trans hnorm
    rw [abs_sub_comm]
    simpa only [PiLp.sub_apply] using this
  unfold localizerList nominalGridLocalizerLabel
  rw [← hn, ← hk, localizerGridIndex_eq, localizerGridIndex_eq]
  refine Finset.mem_biUnion.mpr ⟨k, hkmem, Finset.mem_image.mpr ⟨((⌊W 0 / sv⌋, ⌊W 1 / sv⌋),
    (⌊(Y + (Cr - c) • W) 0 / (ε ^ r * sv)⌋, ⌊(Y + (Cr - c) • W) 1 / (ε ^ r * sv)⌋)), ?_, rfl⟩⟩
  refine Finset.mem_product.mpr ⟨?_, ?_⟩
  · unfold nearCells
    exact Finset.mem_product.mpr
      ⟨floor_close (R := Cv) hsv (hvel 0) Nv hNv, floor_close (R := Cv) hsv (hvel 1) Nv hNv⟩
  · unfold nearCells
    exact Finset.mem_product.mpr
      ⟨floor_close (R := Cx + (ε ^ r / 2 + Ca) * Cv) (mul_pos hsc hsv) (hpos 0) Nx hNx,
        floor_close (R := Cx + (ε ^ r / 2 + Ca) * Cv) (mul_pos hsc hsv) (hpos 1) Nx hNx⟩

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
