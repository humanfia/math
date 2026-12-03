-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/TubeChart.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Mathlib
import Submission.Lib.BR3HighLow
import Submission.Obl.br3_critical_sparse_of_kt.HighLow
import Submission.Obl.br3_discrete_high_low.Packing

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/TubeChart.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Submission.Lib.BR3HighLow (incidenceCount HighLow)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Straighten a tube and expand its transverse coordinate. -/
noncomputable def tubePoint (r : ℝ) (anchor x : Plane) : Plane :=
  WithLp.toLp 2 ![x 0, (x 1 - anchor 0 * x 0 - anchor 1) / r]

/-- The matching affine change on line parameters. -/
noncomputable def tubeLine (r : ℝ) (anchor l : Plane) : Plane :=
  r⁻¹ • (l - anchor)

@[simp] theorem tubePoint_zero (r : ℝ) (anchor x : Plane) :
    tubePoint r anchor x 0 = x 0 := rfl

@[simp] theorem tubePoint_one (r : ℝ) (anchor x : Plane) :
    tubePoint r anchor x 1 = (x 1 - anchor 0 * x 0 - anchor 1) / r := rfl

@[simp] theorem tubeLine_apply (r : ℝ) (anchor l : Plane) (i : Fin 2) :
    tubeLine r anchor l i = (l i - anchor i) / r := by
  simp [tubeLine, div_eq_mul_inv, mul_comm]

/-- The incidence width is divided by the transverse tube width. -/
theorem tubeChart_residual (r : ℝ) (anchor x l : Plane) :
    tubePoint r anchor x 1 - tubeLine r anchor l 0 * tubePoint r anchor x 0 -
      tubeLine r anchor l 1 = (x 1 - l 0 * x 0 - l 1) / r := by
  simp only [tubePoint_zero, tubePoint_one, tubeLine_apply]
  ring

theorem tubePoint_injective {r : ℝ} (hr : r ≠ 0) (anchor : Plane) :
    Function.Injective (tubePoint r anchor) := by
  intro x y hxy
  have h0 := congrArg (fun z : Plane => z 0) hxy
  have h1 := congrArg (fun z : Plane => z 1) hxy
  simp only [tubePoint_zero, tubePoint_one, div_left_inj' hr] at h0 h1
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · change x 1 = y 1
    simp only [h0] at h1
    linarith

theorem tubeLine_injective {r : ℝ} (hr : r ≠ 0) (anchor : Plane) :
    Function.Injective (tubeLine r anchor) := by
  intro l l' h
  apply PiLp.ext
  intro i
  have hi := congrArg (fun z : Plane => z i) h
  simpa only [tubeLine_apply, div_left_inj' hr, sub_left_inj] using hi

theorem tubePoint_box {r : ℝ} (hr : 0 < r) {anchor x : Plane}
    (hx : |x 0| ≤ 1) (hstrip : |x 1 - anchor 0 * x 0 - anchor 1| ≤ r) :
    |tubePoint r anchor x 0| ≤ 1 ∧ |tubePoint r anchor x 1| ≤ 1 := by
  refine ⟨hx, ?_⟩
  simp only [tubePoint_one, abs_div, abs_of_pos hr]
  exact (div_le_one hr).mpr hstrip

theorem tubeLine_box {r : ℝ} (hr : 0 < r) {anchor l : Plane}
    (h0 : |l 0 - anchor 0| ≤ r) (h1 : |l 1 - anchor 1| ≤ r) :
    |tubeLine r anchor l 0| ≤ 1 ∧ |tubeLine r anchor l 1| ≤ 1 := by
  simp only [tubeLine_apply, abs_div, abs_of_pos hr]
  exact ⟨(div_le_one hr).mpr h0, (div_le_one hr).mpr h1⟩

/-- The inverse point change makes it possible to keep each pencil
attached to the image of its own original point. -/
noncomputable def untubePoint (r : ℝ) (anchor z : Plane) : Plane :=
  WithLp.toLp 2 ![z 0, r * z 1 + anchor 0 * z 0 + anchor 1]

@[simp] theorem untubePoint_zero (r : ℝ) (anchor z : Plane) :
    untubePoint r anchor z 0 = z 0 := rfl

@[simp] theorem untubePoint_one (r : ℝ) (anchor z : Plane) :
    untubePoint r anchor z 1 = r * z 1 + anchor 0 * z 0 + anchor 1 := rfl

@[simp] theorem untubePoint_tubePoint {r : ℝ} (hr : r ≠ 0) (anchor x : Plane) :
    untubePoint r anchor (tubePoint r anchor x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · change r * ((x 1 - anchor 0 * x 0 - anchor 1) / r) + anchor 0 * x 0 + anchor 1 = x 1
    field_simp
    ring

@[simp] theorem tubePoint_untubePoint {r : ℝ} (hr : r ≠ 0) (anchor z : Plane) :
    tubePoint r anchor (untubePoint r anchor z) = z := by
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · change (r * z 1 + anchor 0 * z 0 + anchor 1 - anchor 0 * z 0 - anchor 1) / r = z 1
    field_simp
    ring

/-- The inverse tube chart has a fixed Lipschitz bound when the physical
tube width and anchor slope are bounded. This keeps all original pins. -/
theorem untubePoint_dist_le (r : ℝ) (anchor x y : Plane) :
    dist (untubePoint r anchor x) (untubePoint r anchor y) ≤
      (1 + |r| + |anchor 0|) * dist x y := by
  have h0 := Submission.Obl.br3_discrete_high_low.coordinate_dist_le x y 0
  have h1 := Submission.Obl.br3_discrete_high_low.coordinate_dist_le x y 1
  have hv : |untubePoint r anchor x 1 - untubePoint r anchor y 1| ≤
      |r| * |x 1 - y 1| + |anchor 0| * |x 0 - y 0| := by
    rw [untubePoint_one, untubePoint_one,
      show r * x 1 + anchor 0 * x 0 + anchor 1 -
        (r * y 1 + anchor 0 * y 0 + anchor 1) =
        r * (x 1 - y 1) + anchor 0 * (x 0 - y 0) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  calc
    _ ≤ |x 0 - y 0| + |untubePoint r anchor x 1 - untubePoint r anchor y 1| :=
      Submission.Lib.BR3Incidence.plane_dist_le _ _
    _ ≤ |x 0 - y 0| + (|r| * |x 1 - y 1| + |anchor 0| * |x 0 - y 0|) := by gcongr
    _ ≤ dist x y + (|r| * dist x y + |anchor 0| * dist x y) := by gcongr
    _ = _ := by ring

/-- A chart ball pulls back to a physical ball around the inverse image
of its actual center, with the whole radius factor visible. -/
theorem physical_ball_of_tube_ball {r R : ℝ} (hr : r ≠ 0)
    (anchor x z : Plane) (hball : dist (tubePoint r anchor x) z ≤ R) :
    dist x (untubePoint r anchor z) ≤ (1 + |r| + |anchor 0|) * R := by
  have hh := untubePoint_dist_le r anchor (tubePoint r anchor x) z
  rw [untubePoint_tubePoint hr] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hball (by positivity))

/-- The inverse change on line parameters. -/
noncomputable def untubeLine (r : ℝ) (anchor z : Plane) : Plane := anchor + r • z

@[simp] theorem untubeLine_tubeLine {r : ℝ} (hr : r ≠ 0) (anchor l : Plane) :
    untubeLine r anchor (tubeLine r anchor l) = l := by
  simp only [untubeLine, tubeLine, smul_smul, mul_inv_cancel₀ hr, one_smul]
  abel

@[simp] theorem tubeLine_untubeLine {r : ℝ} (hr : r ≠ 0) (anchor z : Plane) :
    tubeLine r anchor (untubeLine r anchor z) = z := by
  simp only [tubeLine, untubeLine, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- Push each pencil forward using the inverse point chart for its pin. -/
noncomputable def tubeFamily (r : ℝ) (anchor : Plane)
    (T : Plane → Finset Plane) (z : Plane) : Finset Plane := by
  classical
  exact (T (untubePoint r anchor z)).image (tubeLine r anchor)

@[simp] theorem tubeFamily_tubePoint {r : ℝ} (hr : r ≠ 0) (anchor : Plane)
    (T : Plane → Finset Plane) (x : Plane) :
    tubeFamily r anchor T (tubePoint r anchor x) = (T x).image (tubeLine r anchor) := by
  simp only [tubeFamily, untubePoint_tubePoint hr]

/-- The union of the transformed attached pencils is exactly the image
of the original union. -/
theorem tubeFamily_biUnion {r : ℝ} (hr : r ≠ 0) (anchor : Plane)
    (P : Finset Plane) (T : Plane → Finset Plane) :
    (P.image (tubePoint r anchor)).biUnion (tubeFamily r anchor T) =
      (P.biUnion T).image (tubeLine r anchor) := by
  classical
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, hl⟩
    rw [tubeFamily_tubePoint hr] at hl
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
    exact ⟨l', ⟨x, hx, hl'⟩, rfl⟩
  · rintro ⟨l', ⟨x, hx, hl'⟩, rfl⟩
    refine ⟨tubePoint r anchor x, ⟨x, hx, rfl⟩, ?_⟩
    rw [tubeFamily_tubePoint hr]
    exact Finset.mem_image_of_mem _ hl'

theorem tubeFamily_union_card {r : ℝ} (hr : r ≠ 0) (anchor : Plane)
    (P : Finset Plane) (T : Plane → Finset Plane) :
    ((P.image (tubePoint r anchor)).biUnion (tubeFamily r anchor T)).card =
      (P.biUnion T).card := by
  classical
  rw [tubeFamily_biUnion hr, Finset.card_image_of_injective _ (tubeLine_injective hr anchor)]

/-- The line map expands both coordinates by the same factor. -/
theorem tubeLine_dist {r : ℝ} (hr : 0 < r) (anchor l l' : Plane) :
    dist (tubeLine r anchor l) (tubeLine r anchor l') = dist l l' / r := by
  simp only [tubeLine, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hr, div_eq_mul_inv]
  ring

/-- Every near-collision in the transformed point set lies in this explicit
thin rectangle in the original point coordinates. -/
theorem tubePoint_near {r R : ℝ} (hr : 0 < r) {anchor x y : Plane}
    (hnear : dist (tubePoint r anchor y) (tubePoint r anchor x) ≤ R) :
    |y 0 - x 0| ≤ R ∧ |(y 1 - x 1) - anchor 0 * (y 0 - x 0)| ≤ r * R := by
  have h0 := (Submission.Obl.br3_discrete_high_low.coordinate_dist_le
    (tubePoint r anchor y) (tubePoint r anchor x) 0).trans hnear
  have h1 := (Submission.Obl.br3_discrete_high_low.coordinate_dist_le
    (tubePoint r anchor y) (tubePoint r anchor x) 1).trans hnear
  refine ⟨h0, ?_⟩
  simp only [tubePoint_one, ← sub_div, abs_div, abs_of_pos hr] at h1
  have h := (div_le_iff₀ hr).mp h1
  have heq : (y 1 - anchor 0 * y 0 - anchor 1) -
      (x 1 - anchor 0 * x 0 - anchor 1) =
      (y 1 - x 1) - anchor 0 * (y 0 - x 0) := by ring
  rw [heq] at h
  simpa only [mul_comm] using h

/-- The incidence count is preserved exactly, with the width rescaled. -/
theorem incidenceCount_tubeChart {r : ℝ} (hr : 0 < r) (anchor : Plane)
    (P L : Finset Plane) (δ : ℝ) :
    incidenceCount (δ / r) (P.image (tubePoint r anchor)) (L.image (tubeLine r anchor)) =
      incidenceCount δ P L := by
  classical
  unfold incidenceCount
  rw [Finset.sum_image (fun _ _ _ _ h => tubePoint_injective hr.ne' anchor h)]
  apply Finset.sum_congr rfl
  intro x hx
  have hfilter : (L.image (tubeLine r anchor)).filter
      (fun l => |tubePoint r anchor x 1 - l 0 * tubePoint r anchor x 0 - l 1| ≤ δ / r) =
      (L.filter (fun l => |x 1 - l 0 * x 0 - l 1| ≤ δ)).image (tubeLine r anchor) := by
    rw [Finset.filter_image]
    congr 1
    apply Finset.filter_congr
    intro l hl
    rw [tubeChart_residual, abs_div, abs_of_pos hr, div_le_div_iff_of_pos_right hr]
  rw [hfilter, Finset.card_image_of_injective _ (tubeLine_injective hr.ne' anchor)]

/-- A transformed ball is bounded by an actual thin-rectangle population.
The bound retains every original point; no representative selection occurs. -/
theorem tubePoint_local_card_le {r R : ℝ} (hr : 0 < r) (anchor : Plane)
    (P : Finset Plane) (x : Plane) :
    (((P.image (tubePoint r anchor)).filter
      (fun y => dist y (tubePoint r anchor x) ≤ R)).card : ℝ) ≤
      ((P.filter (fun y => |y 0 - x 0| ≤ R ∧
        |(y 1 - x 1) - anchor 0 * (y 0 - x 0)| ≤ r * R)).card : ℝ) := by
  classical
  rw [Finset.filter_image]
  refine (Nat.cast_le.mpr Finset.card_image_le).trans (Nat.cast_le.mpr ?_)
  apply Finset.card_le_card
  intro y hy
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
    tubePoint_near hr (Finset.mem_filter.mp hy).2⟩

/-- Unlike the point map, the line map is a uniform dilation, so its local
population is exactly the original ball population at the contracted scale. -/
theorem tubeLine_local_card {r R : ℝ} (hr : 0 < r) (anchor : Plane)
    (L : Finset Plane) (l : Plane) :
    ((L.image (tubeLine r anchor)).filter
      (fun l' => dist l' (tubeLine r anchor l) ≤ R)).card =
      (L.filter (fun l' => dist l' l ≤ r * R)).card := by
  classical
  rw [Finset.filter_image,
    Finset.card_image_of_injective _ (tubeLine_injective hr.ne' anchor)]
  congr 1
  apply Finset.filter_congr
  intro l' hl'
  rw [tubeLine_dist hr, div_le_iff₀ hr, mul_comm]

/-- High-low in a straightened tube. `DP` measures the actual thin-rectangle
point collisions and `DL` measures local line collisions. Both losses occur
in the high error; the low coefficient retains its original constant. -/
theorem tube_high_low {A δ r K DP DL : ℝ} (hHL : HighLow A)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hr : 0 < r) (hK : 2 ≤ K)
    (hKr : K * δ ≤ r) (hDP : 1 ≤ DP) (hDL : 1 ≤ DL)
    (anchor : Plane) (P L : Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1)
    (hPstrip : ∀ x ∈ P, |x 1 - anchor 0 * x 0 - anchor 1| ≤ r)
    (hLbox : ∀ l ∈ L, |l 0 - anchor 0| ≤ r ∧ |l 1 - anchor 1| ≤ r)
    (hPpop : ∀ x ∈ P,
      ((P.filter (fun y => |y 0 - x 0| ≤ δ / r ∧
        |(y 1 - x 1) - anchor 0 * (y 0 - x 0)| ≤ δ)).card : ℝ) ≤ DP)
    (hLpop : ∀ l ∈ L, ((L.filter (fun l' => dist l' l ≤ δ)).card : ℝ) ≤ DL) :
    incidenceCount δ P L ≤
      A * K ^ 2 * Real.sqrt ((DP * DL) * (P.card : ℝ) * L.card / (δ / r)) +
        A / K * incidenceCount (K * δ) P L := by
  classical
  have hwidth : K * (δ / r) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_one hr).mpr hKr
  have h := Submission.Obl.br3_critical_sparse_of_kt.high_low_of_local_card
    hHL hA (div_pos hδ hr) hK hwidth hDP hDL
    (P.image (tubePoint r anchor)) (L.image (tubeLine r anchor))
    (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact tubePoint_box hr (hPbox y hy) (hPstrip y hy))
    (by
      intro l hl
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
      exact tubeLine_box hr (hLbox l' hl').1 (hLbox l' hl').2)
    (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hp := tubePoint_local_card_le (R := δ / r) hr anchor P y
      have heq : r * (δ / r) = δ := by field_simp
      rw [heq] at hp
      exact hp.trans (hPpop y hy))
    (by
      intro l hl
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
      rw [tubeLine_local_card hr]
      have heq : r * (δ / r) = δ := by field_simp
      rw [heq]
      exact hLpop l' hl')
  rw [incidenceCount_tubeChart hr, Finset.card_image_of_injective _
    (tubePoint_injective hr.ne' anchor), Finset.card_image_of_injective _
    (tubeLine_injective hr.ne' anchor)] at h
  have hscale : K * (δ / r) = (K * δ) / r := by ring
  rw [hscale, incidenceCount_tubeChart hr] at h
  exact h

/-- The high branch controls the retained line population with all point
collision multiplicities visible; the low branch grows the actual count. -/
theorem tube_high_low_alternative {A δ r K DP DL : ℝ} (hHL : HighLow A)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hr : 0 < r) (hK : 2 ≤ K)
    (hKr : K * δ ≤ r) (hDP : 1 ≤ DP) (hDL : 1 ≤ DL)
    (anchor : Plane) (P L : Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1)
    (hPstrip : ∀ x ∈ P, |x 1 - anchor 0 * x 0 - anchor 1| ≤ r)
    (hLbox : ∀ l ∈ L, |l 0 - anchor 0| ≤ r ∧ |l 1 - anchor 1| ≤ r)
    (hPpop : ∀ x ∈ P,
      ((P.filter (fun y => |y 0 - x 0| ≤ δ / r ∧
        |(y 1 - x 1) - anchor 0 * (y 0 - x 0)| ≤ δ)).card : ℝ) ≤ DP)
    (hLpop : ∀ l ∈ L, ((L.filter (fun l' => dist l' l ≤ δ)).card : ℝ) ≤ DL) :
    δ * incidenceCount δ P L ^ 2 ≤
      4 * A ^ 2 * K ^ 4 * DP * DL * r * (P.card : ℝ) * L.card ∨
      K * incidenceCount δ P L ≤ 2 * A * incidenceCount (K * δ) P L := by
  have h := tube_high_low hHL hA hδ hr hK hKr hDP hDL anchor P L
    hPbox hPstrip hLbox hPpop hLpop
  by_cases hh : incidenceCount δ P L ≤
      2 * (A * K ^ 2 * Real.sqrt ((DP * DL) * (P.card : ℝ) * L.card / (δ / r)))
  · left
    have hDP0 : 0 ≤ DP := by linarith
    have hDL0 : 0 ≤ DL := by linarith
    have hsq := Submission.Lib.BR3HighLow.high_case_squared
      (p := 1) (l := (DP * DL) * (P.card : ℝ) * L.card)
      (m := incidenceCount δ P L) (div_pos hδ hr) hA zero_lt_one
      (by positivity) (Submission.Lib.BR3HighLow.incidenceCount_nonneg δ P L)
      (by simpa only [one_mul] using hh)
    have hsq' := mul_le_mul_of_nonneg_right hsq hr.le
    have heq : δ / r * 1 * incidenceCount δ P L ^ 2 * r =
        δ * incidenceCount δ P L ^ 2 := by field_simp
    rw [heq] at hsq'
    convert hsq' using 1
    ring
  · right
    have hK0 : 0 < K := by linarith
    have hl : incidenceCount δ P L ≤
        2 * (A / K * incidenceCount (K * δ) P L) := by linarith
    have hl' := mul_le_mul_of_nonneg_left hl hK0.le
    have heq : K * (2 * (A / K * incidenceCount (K * δ) P L)) =
        2 * A * incidenceCount (K * δ) P L := by field_simp
    rwa [heq] at hl'

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
