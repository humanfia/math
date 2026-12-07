-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/BallChart.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.FullyRawEstimate
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.DensityZoom

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/BallChart.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

noncomputable def ballPoint (R : ℝ) (a x : Plane) : Plane := (4 * R)⁻¹ • (x - a)

noncomputable def unballPoint (R : ℝ) (a z : Plane) : Plane := (4 * R) • z + a

noncomputable def ballLine (R : ℝ) (a l : Plane) : Plane :=
  WithLp.toLp 2 ![l 0, (l 1 + l 0 * a 0 - a 1) / (4 * R)]

noncomputable def unballLine (R : ℝ) (a l : Plane) : Plane :=
  WithLp.toLp 2 ![l 0, (4 * R) * l 1 - l 0 * a 0 + a 1]

@[simp] theorem ballPoint_apply (R : ℝ) (a x : Plane) (i : Fin 2) :
    ballPoint R a x i = (x i - a i) / (4 * R) := by
  simp [ballPoint, div_eq_mul_inv, mul_comm]

@[simp] theorem ballLine_zero (R : ℝ) (a l : Plane) : ballLine R a l 0 = l 0 := rfl
@[simp] theorem ballLine_one (R : ℝ) (a l : Plane) :
    ballLine R a l 1 = (l 1 + l 0 * a 0 - a 1) / (4 * R) := rfl
@[simp] theorem unballLine_zero (R : ℝ) (a l : Plane) : unballLine R a l 0 = l 0 := rfl
@[simp] theorem unballLine_one (R : ℝ) (a l : Plane) :
    unballLine R a l 1 = (4 * R) * l 1 - l 0 * a 0 + a 1 := rfl

@[simp] theorem unballPoint_ballPoint {R : ℝ} (hR : 0 < R) (a x : Plane) :
    unballPoint R a (ballPoint R a x) = x := by
  simp only [unballPoint, ballPoint, smul_smul,
    mul_inv_cancel₀ (show 4 * R ≠ 0 by positivity), one_smul, sub_add_cancel]

@[simp] theorem ballPoint_unballPoint {R : ℝ} (hR : 0 < R) (a x : Plane) :
    ballPoint R a (unballPoint R a x) = x := by
  simp only [unballPoint, ballPoint, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ (show 4 * R ≠ 0 by positivity), one_smul]

@[simp] theorem unballLine_ballLine {R : ℝ} (hR : 0 < R) (a l : Plane) :
    unballLine R a (ballLine R a l) = l := by
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · change 4 * R * ((l 1 + l 0 * a 0 - a 1) / (4 * R)) - l 0 * a 0 + a 1 = l 1
    field_simp [hR.ne']
    ring

@[simp] theorem ballLine_unballLine {R : ℝ} (hR : 0 < R) (a l : Plane) :
    ballLine R a (unballLine R a l) = l := by
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · change (4 * R * l 1 - l 0 * a 0 + a 1 + l 0 * a 0 - a 1) / (4 * R) = l 1
    field_simp [hR.ne']
    ring

theorem ballPoint_injective {R : ℝ} (hR : 0 < R) (a : Plane) :
    Function.Injective (ballPoint R a) :=
  Function.LeftInverse.injective (unballPoint_ballPoint hR a)

theorem ballLine_injective {R : ℝ} (hR : 0 < R) (a : Plane) :
    Function.Injective (ballLine R a) :=
  Function.LeftInverse.injective (unballLine_ballLine hR a)

theorem ballPoint_dist {R : ℝ} (hR : 0 < R) (a x y : Plane) :
    dist (ballPoint R a x) (ballPoint R a y) = dist x y / (4 * R) := by
  rw [dist_eq_norm]
  simp only [ballPoint, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (show 0 < 4 * R by positivity)),
    inv_mul_eq_div, ← dist_eq_norm]

theorem ballChart_residual (R : ℝ) (a x l : Plane) :
    ballPoint R a x 1 - ballLine R a l 0 * ballPoint R a x 0 - ballLine R a l 1 =
      (x 1 - l 0 * x 0 - l 1) / (4 * R) := by
  simp only [ballPoint_apply, ballLine_zero, ballLine_one]
  ring

theorem ballPoint_box {R : ℝ} (hR : 0 < R) {a x : Plane} (hx : dist x a ≤ R) :
    |ballPoint R a x 0| ≤ 1 ∧ |ballPoint R a x 1| ≤ 1 := by
  have hcoord (i : Fin 2) : |ballPoint R a x i| ≤ 1 := by
    rw [ballPoint_apply, abs_div, abs_of_pos (show 0 < 4 * R by positivity)]
    apply (div_le_one (show 0 < 4 * R by positivity)).mpr
    have hh := (Submission.Obl.br3_discrete_high_low.coordinate_dist_le x a i).trans hx
    linarith
  exact ⟨hcoord 0, hcoord 1⟩

theorem ballLine_box {ρ R : ℝ} (hR : 0 < R) (hρR : ρ ≤ R) {a x l : Plane}
    (hx : dist x a ≤ R) (hl : |l 0| ≤ 1) (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |ballLine R a l 0| ≤ 1 ∧ |ballLine R a l 1| ≤ 1 := by
  have h0 := (Submission.Obl.br3_discrete_high_low.coordinate_dist_le x a 0).trans hx
  have h1 := (Submission.Obl.br3_discrete_high_low.coordinate_dist_le x a 1).trans hx
  have he : l 1 + l 0 * a 0 - a 1 =
      -(x 1 - l 0 * x 0 - l 1) + l 0 * (a 0 - x 0) + (x 1 - a 1) := by ring
  have hb : |l 1 + l 0 * a 0 - a 1| ≤ 4 * R := by
    rw [he]
    calc
      _ ≤ |-(x 1 - l 0 * x 0 - l 1)| + |l 0 * (a 0 - x 0)| + |x 1 - a 1| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ ρ + 1 * R + R := by
        rw [abs_neg, abs_mul, abs_sub_comm (a 0)]
        gcongr
      _ ≤ 4 * R := by linarith
  refine ⟨hl, ?_⟩
  rw [ballLine_one, abs_div, abs_of_pos (show 0 < 4 * R by positivity)]
  exact (div_le_one (show 0 < 4 * R by positivity)).mpr hb

/-- Line balls pull back with a fixed factor; slopes are not expanded by
the point zoom. No separation of either line population is used. -/
theorem unballLine_dist_le {R : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1) {a : Plane}
    (ha : |a 0| ≤ 1) (l v : Plane) :
    dist (unballLine R a l) (unballLine R a v) ≤ 8 * dist l v := by
  have h0 := Submission.Obl.br3_discrete_high_low.coordinate_dist_le l v 0
  have h1 := Submission.Obl.br3_discrete_high_low.coordinate_dist_le l v 1
  have hb : |unballLine R a l 1 - unballLine R a v 1| ≤
      4 * R * |l 1 - v 1| + |a 0| * |l 0 - v 0| := by
    rw [unballLine_one, unballLine_one,
      show 4 * R * l 1 - l 0 * a 0 + a 1 - (4 * R * v 1 - v 0 * a 0 + a 1) =
        4 * R * (l 1 - v 1) - a 0 * (l 0 - v 0) by ring]
    exact (abs_sub _ _).trans_eq (by norm_num [abs_mul, abs_of_nonneg hR])
  calc
    _ ≤ |l 0 - v 0| + |unballLine R a l 1 - unballLine R a v 1| :=
      Submission.Lib.BR3Incidence.plane_dist_le _ _
    _ ≤ |l 0 - v 0| + (4 * R * |l 1 - v 1| + |a 0| * |l 0 - v 0|) := by gcongr
    _ ≤ 8 * dist l v := by
      have hh0 := mul_le_mul_of_nonneg_right ha (abs_nonneg (l 0 - v 0))
      have hh1 := mul_le_mul_of_nonneg_right hR1 (abs_nonneg (l 1 - v 1))
      nlinarith [dist_nonneg (x := l) (y := v)]

/-- Pencils remain attached to the inverse image of their own pin. -/
noncomputable def ballFamily (R : ℝ) (a : Plane) (T : Plane → Finset Plane)
    (z : Plane) : Finset Plane := (T (unballPoint R a z)).image (ballLine R a)

@[simp] theorem ballFamily_ballPoint {R : ℝ} (hR : 0 < R) (a : Plane)
    (T : Plane → Finset Plane) (x : Plane) :
    ballFamily R a T (ballPoint R a x) = (T x).image (ballLine R a) := by
  simp only [ballFamily, unballPoint_ballPoint hR]

theorem ballFamily_union_card {R : ℝ} (hR : 0 < R) (a : Plane)
    (P : Finset Plane) (T : Plane → Finset Plane) :
    (((P.image (ballPoint R a)).biUnion (ballFamily R a T)).card : ℝ) =
      ((P.biUnion T).card : ℝ) := by
  classical
  have he : (P.image (ballPoint R a)).biUnion (ballFamily R a T) =
      (P.biUnion T).image (ballLine R a) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, hl⟩
      rw [ballFamily_ballPoint hR] at hl
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
      exact ⟨v, ⟨x, hx, hv⟩, rfl⟩
    · rintro ⟨v, ⟨x, hx, hv⟩, rfl⟩
      refine ⟨ballPoint R a x, ⟨x, hx, rfl⟩, ?_⟩
      rw [ballFamily_ballPoint hR]
      exact Finset.mem_image_of_mem _ hv
  rw [he, Finset.card_image_of_injective _ (ballLine_injective hR a)]

theorem ballPoint_local_card {R u : ℝ} (hR : 0 < R) (a : Plane)
    (P : Finset Plane) (z : Plane) :
    ((P.image (ballPoint R a)).filter (fun x => dist x z ≤ u)).card =
      (P.filter (fun x => dist x (unballPoint R a z) ≤ 4 * R * u)).card := by
  classical
  have hd (x : Plane) : dist (ballPoint R a x) z =
      dist x (unballPoint R a z) / (4 * R) := by
    conv_lhs => rhs; rw [← ballPoint_unballPoint hR a z]
    exact ballPoint_dist hR _ _ _
  rw [Finset.filter_image, Finset.card_image_of_injective _ (ballPoint_injective hR a)]
  congr 1
  apply Finset.filter_congr
  intro x hx
  rw [hd, div_le_iff₀ (show 0 < 4 * R by positivity), mul_comm u]

theorem ballLine_local_card_le {R u : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    {a : Plane} (ha : |a 0| ≤ 1) (L : Finset Plane) (z : Plane) :
    (((L.image (ballLine R a)).filter (fun l => dist l z ≤ u)).card : ℝ) ≤
      ((L.filter (fun l => dist l (unballLine R a z) ≤ 8 * u)).card : ℝ) := by
  classical
  rw [Finset.filter_image, Finset.card_image_of_injective _ (ballLine_injective hR a)]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro l hl
  obtain ⟨hlL, hld⟩ := Finset.mem_filter.mp hl
  refine Finset.mem_filter.mpr ⟨hlL, ?_⟩
  have hh := unballLine_dist_le hR.le hR1 ha (ballLine R a l) z
  rw [unballLine_ballLine hR] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hld (by norm_num))

/-- A density-selected point ball gives a fully raw incidence configuration
in the zoomed coordinates. Both fixed Frostman factors are explicit. -/
theorem ballChart_toFullyRaw {ρ R η η' s d β : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s)
    (hρR : ρ ≤ R) (hR1 : R ≤ 1)
    {P A : Finset Plane} {m : ℕ} {T : Plane → Finset Plane} {a : Plane}
    (cfg : FullyRawConfiguration ρ η s d P m T) (hAP : A ⊆ P) (ha : a ∈ A)
    (hrad : ∀ x ∈ A, dist x a ≤ R)
    (hcounts : ∀ (z : Plane) (r : ℝ), ρ ≤ r →
      ((A.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ (2 * r / R) ^ β * A.card)
    (hpointfactor : (8 : ℝ) ^ β ≤ (ρ / (4 * R)) ^ (-η'))
    (hlinefactor : ρ ^ (-η) * (8 : ℝ) ^ s ≤ (ρ / (4 * R)) ^ (-η')) :
    FullyRawConfiguration (ρ / (4 * R)) η' s β
      (A.image (ballPoint R a)) m (ballFamily R a T) := by
  classical
  have hR : 0 < R := hρ.trans_le hρR
  have h4R : 0 < 4 * R := by positivity
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (neg_nonpos.mpr hη)
  have hapos := (cfg.point_box a (hAP ha)).1
  refine ⟨(show A.Nonempty from ⟨a, ha⟩).image _, ?_, ?_, cfg.mass_pos, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ballPoint_box hR (hrad x hx)
  · intro z u hρu hu1
    have hu : 0 < u := (div_pos hρ h4R).trans_le hρu
    have hρ4u : ρ ≤ 4 * R * u := by
      have hh := (div_le_iff₀ h4R).mp hρu
      nlinarith
    rw [ballPoint_local_card hR,
      Finset.card_image_of_injective _ (ballPoint_injective hR a)]
    calc
      _ ≤ (2 * (4 * R * u) / R) ^ β * A.card := hcounts _ _ hρ4u
      _ = (8 : ℝ) ^ β * u ^ β * A.card := by
        rw [show 2 * (4 * R * u) / R = 8 * u by field_simp; ring,
          Real.mul_rpow (by norm_num) hu.le]
      _ ≤ (ρ / (4 * R)) ^ (-η') * u ^ β * A.card :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpointfactor
          (Real.rpow_nonneg hu.le _)) (Nat.cast_nonneg _)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [ballFamily_ballPoint hR]
    obtain ⟨hcard, hbox, hnc, hinc⟩ := cfg.fiber x (hAP hx)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (ballLine_injective hR a), hcard]
    · intro l hl
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
      exact ballLine_box hR hρR (hrad x hx) (hbox v hv).1 (hinc v hv)
    · intro q u hρu hu1
      have hu : 0 < u := (div_pos hρ h4R).trans_le hρu
      have hρ8u : ρ ≤ 8 * u := by
        have hh := (div_le_iff₀ h4R).mp hρu
        have hh' := mul_le_mul_of_nonneg_right hR1 hu.le
        nlinarith
      rw [Finset.card_image_of_injective _ (ballLine_injective hR a)]
      calc
        _ ≤ (((T x).filter (fun l => dist l (unballLine R a q) ≤ 8 * u)).card : ℝ) :=
          ballLine_local_card_le hR hR1 hapos _ _
        _ ≤ ρ ^ (-η) * (8 * u) ^ s * (T x).card :=
          (show Submission.Lib.BR3Incidence.Nonconcentrated ρ s (ρ ^ (-η)) (T x)
            from hnc).count_le hC hs _ _ hρ8u
        _ = (ρ ^ (-η) * (8 : ℝ) ^ s) * u ^ s * (T x).card := by
          rw [Real.mul_rpow (by norm_num) hu.le]; ring
        _ ≤ (ρ / (4 * R)) ^ (-η') * u ^ s * (T x).card :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlinefactor
            (Real.rpow_nonneg hu.le _)) (Nat.cast_nonneg _)
    · intro l hl
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
      rw [ballChart_residual, abs_div, abs_of_pos h4R]
      exact div_le_div_of_nonneg_right (hinc v hv) h4R.le

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
