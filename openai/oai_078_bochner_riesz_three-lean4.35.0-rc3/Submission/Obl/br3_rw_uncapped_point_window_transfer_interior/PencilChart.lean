/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/PencilChart.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Model
import Submission.Obl.br3_rw_regularize.Grid
import Submission.Obl.br3_isotropic_grid_projections.Counting

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- A point cell of side `r`, with lower corner `o`, is placed in a square
of side one quarter. The spare room also bounds the actual line intercepts. -/
noncomputable def pointChart (r : ℝ) (o x : Plane) : Plane :=
  (4 * r)⁻¹ • (x - o)

/-- The actual change of line parameters under `pointChart`; its first
coordinate is still the original slope. -/
noncomputable def pencilChart (r : ℝ) (o l : Plane) : Plane :=
  WithLp.toLp 2 ![l 0, (l 1 + l 0 * o 0 - o 1) / (4 * r)]

theorem pointChart_apply (r : ℝ) (o x : Plane) (i : Fin 2) :
    pointChart r o x i = (x i - o i) / (4 * r) := by
  simp [pointChart, div_eq_mul_inv, mul_comm]

theorem pencilChart_zero (r : ℝ) (o l : Plane) :
    pencilChart r o l 0 = l 0 := rfl

theorem pencilChart_one (r : ℝ) (o l : Plane) :
    pencilChart r o l 1 = (l 1 + l 0 * o 0 - o 1) / (4 * r) := rfl

theorem pointChart_injective {r : ℝ} (hr : 0 < r) (o : Plane) :
    Function.Injective (pointChart r o) := by
  intro x y h
  apply sub_left_injective (b := o)
  exact (smul_right_injective _ (inv_ne_zero (by positivity : 4 * r ≠ 0))) h

theorem pencilChart_injective {r : ℝ} (hr : 0 < r) (o : Plane) :
    Function.Injective (pencilChart r o) := by
  intro l l' h
  have h0 : l 0 = l' 0 := by
    simpa only [pencilChart_zero] using congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [pencilChart_one] at h1
  have hb : l 1 = l' 1 := by
    have := (div_left_inj' (by positivity : 4 * r ≠ 0)).mp h1
    rw [h0] at this
    linarith
  ext i
  fin_cases i <;> assumption

/-- The original residual is changed by exactly the point dilation. -/
theorem residual {r : ℝ} (hr : 0 < r) (o x l : Plane) :
    pointChart r o x 1 - pencilChart r o l 0 * pointChart r o x 0 -
        pencilChart r o l 1 = (x 1 - l 0 * x 0 - l 1) / (4 * r) := by
  rw [pointChart_apply, pointChart_apply, pencilChart_zero, pencilChart_one]
  ring

theorem incident {r ρ : ℝ} (hr : 0 < r) (o x l : Plane)
    (hi : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |pointChart r o x 1 - pencilChart r o l 0 * pointChart r o x 0 -
      pencilChart r o l 1| ≤ ρ / (4 * r) := by
  rw [residual hr, abs_div, abs_of_pos (by positivity : 0 < 4 * r)]
  exact div_le_div_of_nonneg_right hi (by positivity)

theorem pointChart_box {r : ℝ} (hr : 0 < r) (o x : Plane)
    (hx : ∀ i : Fin 2, 0 ≤ x i - o i ∧ x i - o i ≤ r) :
    ∀ i : Fin 2, 0 ≤ pointChart r o x i ∧ pointChart r o x i ≤ 1 / 4 := by
  intro i
  rw [pointChart_apply]
  refine ⟨div_nonneg (hx i).1 (by positivity), ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 4 * r)).mpr
  linarith [(hx i).2]

theorem pencilChart_box {r ρ : ℝ} (hr : 0 < r) (hρr : ρ ≤ r)
    (o x l : Plane) (hx : ∀ i : Fin 2, 0 ≤ x i - o i ∧ x i - o i ≤ r)
    (hl : |l 0| ≤ 1) (hi : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |pencilChart r o l 0| ≤ 1 ∧ |pencilChart r o l 1| ≤ 1 := by
  refine ⟨hl, ?_⟩
  have hbox := pointChart_box hr o x hx
  have hinc := incident hr o x l hi
  have h0 : |pointChart r o x 0| ≤ 1 / 4 := by
    rw [abs_of_nonneg (hbox 0).1]
    exact (hbox 0).2
  have h1 : |pointChart r o x 1| ≤ 1 / 4 := by
    rw [abs_of_nonneg (hbox 1).1]
    exact (hbox 1).2
  have hmul : |pencilChart r o l 0 * pointChart r o x 0| ≤ 1 / 4 := by
    rw [abs_mul]
    simpa only [pencilChart_zero, one_mul] using
      mul_le_mul hl h0 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hbudget : ρ / (4 * r) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * r)).mpr
    linarith
  have hh := abs_add_le
    (pointChart r o x 1 - pencilChart r o l 0 * pointChart r o x 0)
    (-(pointChart r o x 1 - pencilChart r o l 0 * pointChart r o x 0 -
      pencilChart r o l 1))
  have hs := abs_sub (pointChart r o x 1) (pencilChart r o l 0 * pointChart r o x 0)
  rw [abs_neg] at hh
  have heq : (pointChart r o x 1 - pencilChart r o l 0 * pointChart r o x 0) +
      -(pointChart r o x 1 - pencilChart r o l 0 * pointChart r o x 0 -
        pencilChart r o l 1) = pencilChart r o l 1 := by ring
  rw [heq] at hh
  linarith

/-- For two lines in one attached pencil the intercept difference is paid
by the slope difference and the two original incidence errors. -/
theorem pencil_intercept_difference {ρ : ℝ} (x l l' : Plane)
    (hl : |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hl' : |x 1 - l' 0 * x 0 - l' 1| ≤ ρ) :
    |l 1 - l' 1| ≤ |x 0| * |l 0 - l' 0| + 2 * ρ := by
  have heq : l 1 - l' 1 =
      -(x 1 - l 0 * x 0 - l 1) +
        (x 1 - l' 0 * x 0 - l' 1) - (l 0 - l' 0) * x 0 := by ring
  rw [heq]
  calc
    _ ≤ |-(x 1 - l 0 * x 0 - l 1) + (x 1 - l' 0 * x 0 - l' 1)| +
        |(l 0 - l' 0) * x 0| := abs_sub _ _
    _ ≤ |-(x 1 - l 0 * x 0 - l 1)| + |x 1 - l' 0 * x 0 - l' 1| +
        |(l 0 - l' 0) * x 0| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by rw [abs_neg, abs_mul]; nlinarith

/-- A chart ball in one attached pencil lifts into an original ball with
fixed dilation, independently of the point-cell size. -/
theorem pencil_ball_preimage {r ρ t : ℝ} (o x l l' z : Plane)
    (hx : |x 0| ≤ 1) (hρt : ρ ≤ t)
    (hl : |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hl' : |x 1 - l' 0 * x 0 - l' 1| ≤ ρ)
    (hz : dist (pencilChart r o l) z ≤ t)
    (hz' : dist (pencilChart r o l') z ≤ t) :
    dist l l' ≤ 6 * t := by
  have hs : |l 0 - l' 0| ≤ 2 * t := by
    have hh : dist (pencilChart r o l) (pencilChart r o l') ≤ 2 * t := by
      calc
        _ ≤ dist (pencilChart r o l) z + dist z (pencilChart r o l') := dist_triangle _ _ _
        _ ≤ t + t := add_le_add hz (by simpa only [dist_comm] using hz')
        _ = 2 * t := by ring
    have hc : |l 0 - l' 0| ≤ dist (pencilChart r o l) (pencilChart r o l') := by
      simpa only [pencilChart_zero, Real.dist_eq] using
        PiLp.dist_apply_le (pencilChart r o l) (pencilChart r o l') 0
    exact hc.trans hh
  have hb := pencil_intercept_difference x l l' hl hl'
  have hmul : |x 0| * |l 0 - l' 0| ≤ 2 * t := by
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans (by simpa using hs)
  have hd := Submission.Lib.BR3Incidence.plane_dist_le l l'
  linarith

/-- Nonconcentration of an actual attached pencil survives the point-cell
chart with a fixed constant. No global separation or common support is used. -/
theorem pencilChart_nonconcentrated {r ρ δ s C : ℝ} (hr : 0 < r)
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hC : 1 ≤ C) (hs : 0 ≤ s)
    (o x : Plane) (L : Finset Plane) (hx : |x 0| ≤ 1)
    (hi : ∀ l ∈ L, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hL : Nonconcentrated ρ s C L) :
    Nonconcentrated δ s (C * (6 : ℝ) ^ s) (L.image (pencilChart r o)) := by
  classical
  intro z t hδt _
  let V := L.filter (fun l => dist (pencilChart r o l) z ≤ t)
  have himage : (L.image (pencilChart r o)).filter (fun l => dist l z ≤ t) =
      V.image (pencilChart r o) := by
    ext l
    simp only [V, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨l', hl', rfl⟩, hz⟩
      exact ⟨l', ⟨hl', hz⟩, rfl⟩
    · rintro ⟨l', ⟨hl', hz⟩, rfl⟩
      exact ⟨⟨l', hl', rfl⟩, hz⟩
  have hcard : (L.image (pencilChart r o)).card = L.card :=
    card_image_of_injective _ (pencilChart_injective hr o)
  rw [himage, hcard]
  by_cases hV : V.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hV
    have hsub : V ⊆ L.filter (fun l => dist l l₀ ≤ 6 * t) := by
      intro l hl
      refine mem_filter.mpr ⟨(mem_filter.mp hl).1, ?_⟩
      exact pencil_ball_preimage o x l l₀ z hx (hρδ.trans hδt)
        (hi l (mem_filter.mp hl).1) (hi l₀ (mem_filter.mp hl₀).1)
        (mem_filter.mp hl).2 (mem_filter.mp hl₀).2
    have ht : 0 < t := hρ.trans_le (hρδ.trans hδt)
    calc
      ((V.image (pencilChart r o)).card : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr card_image_le
      _ ≤ ((L.filter (fun l => dist l l₀ ≤ 6 * t)).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ C * (6 * t) ^ s * L.card :=
        hL.count_le hC hs l₀ (6 * t) (by linarith)
      _ = (C * (6 : ℝ) ^ s) * t ^ s * L.card := by
        rw [Real.mul_rpow (by norm_num) ht.le]
        ring
  · rw [not_nonempty_iff_eq_empty.mp hV]
    simp only [image_empty, card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (by linarith) (by positivity)) (Real.rpow_nonneg (by linarith [hρδ.trans hδt]) _))
      (Nat.cast_nonneg _)

/-- A coordinate diameter in mesh units bounds the number of occupied cells.
The integer counting step is the accepted `o064` counting lemma. -/
theorem grid_image_card_of_coordinate_diameter (N k : ℕ) (L : Finset Plane)
    {A : ℝ} (hA : 0 ≤ A)
    (hdiam : ∀ l ∈ L, ∀ l' ∈ L, ∀ i : Fin 2,
      |l i - l' i| ≤ A / (2 : ℝ) ^ (N * k)) :
    ((L.image (blockGrid N k)).card : ℝ) ≤ (2 * A + 5) ^ 2 := by
  classical
  have hh := Submission.Obl.br3_isotropic_grid_projections.integer_diameter_card
    (L.image (blockGrid N k)) (show 0 ≤ A + 1 by linarith) (by
      intro c hc c' hc' i
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hc
      obtain ⟨l', hl', rfl⟩ := mem_image.mp hc'
      apply Submission.Obl.br3_isotropic_grid_projections.floor_sub_abs_le
      have hB : 0 < (2 : ℝ) ^ (N * k) := by positivity
      rw [← mul_sub, abs_mul, abs_of_pos hB]
      calc
        _ ≤ (2 : ℝ) ^ (N * k) * (A / (2 : ℝ) ^ (N * k)) :=
          mul_le_mul_of_nonneg_left (hdiam l hl l' hl' i) hB.le
        _ = A := by field_simp)
  convert hh using 1 <;> ring

/-- A point-cell zoom does not enlarge the pencil prefix counts by more
than a fixed factor, as long as its original incidence width is below the
rescaled prefix mesh. -/
theorem pencilChart_prefix_le (N k : ℕ) {r ρ : ℝ} (hr : 0 < r)
    (o x : Plane) (L : Finset Plane)
    (hx : |pointChart r o x 0| ≤ 1 / 4)
    (hi : ∀ l ∈ L, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hρmesh : ρ ≤ r / (2 : ℝ) ^ (N * k)) :
    (((L.image (pencilChart r o)).image (blockGrid N k)).card : ℝ) ≤
      49 * (L.image (blockGrid N k)).card := by
  classical
  rw [image_image]
  apply Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers
  intro c
  let V := L.filter (fun l => blockGrid N k l = c)
  have hh := grid_image_card_of_coordinate_diameter N k
    (V.image (pencilChart r o)) (A := 1) (by norm_num) (by
      intro v hv v' hv' i
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
      obtain ⟨l', hl', rfl⟩ := mem_image.mp hv'
      have hq : blockGrid N k l = blockGrid N k l' :=
        (mem_filter.mp hl).2.trans (mem_filter.mp hl').2.symm
      have hclose := (Submission.Obl.br3_rw_regularize.blockGrid_coordinate_close
        N k l l' hq 0).le
      fin_cases i
      · change |pencilChart r o l 0 - pencilChart r o l' 0| ≤ 1 / (2 : ℝ) ^ (N * k)
        simpa only [pencilChart_zero] using hclose
      · change |pencilChart r o l 1 - pencilChart r o l' 1| ≤ 1 / (2 : ℝ) ^ (N * k)
        have hh := pencil_intercept_difference (pointChart r o x)
          (pencilChart r o l) (pencilChart r o l')
          (incident hr o x l (hi l (mem_filter.mp hl).1))
          (incident hr o x l' (hi l' (mem_filter.mp hl').1))
        simp only [pencilChart_zero] at hh
        have hp : |pointChart r o x 0| * |l 0 - l' 0| ≤
            (1 / 4) * (1 / (2 : ℝ) ^ (N * k)) :=
          mul_le_mul hx hclose (abs_nonneg _) (by norm_num)
        have hbudget : ρ / (4 * r) ≤ (1 / (2 : ℝ) ^ (N * k)) / 4 := by
          apply (div_le_iff₀ (by positivity : 0 < 4 * r)).mpr
          convert hρmesh using 1 <;> ring
        linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (N * k) by positivity])
  simpa only [V, image_image, Function.comp_def,
    show ((2 : ℝ) * 1 + 5) ^ 2 = 49 by norm_num] using hh

/-- The converse prefix comparison also holds inside a single attached
pencil. It uses only the bounded original point coordinate and incidence. -/
theorem prefix_le_pencilChart (N k : ℕ) {r ρ : ℝ}
    (o x : Plane) (L : Finset Plane) (hx : |x 0| ≤ 1)
    (hi : ∀ l ∈ L, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hρmesh : ρ ≤ 1 / (2 : ℝ) ^ (N * k)) :
    ((L.image (blockGrid N k)).card : ℝ) ≤
      121 * ((L.image (pencilChart r o)).image (blockGrid N k)).card := by
  classical
  rw [image_image]
  apply Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers
  intro c
  let V := L.filter (fun l => blockGrid N k (pencilChart r o l) = c)
  have hh := grid_image_card_of_coordinate_diameter N k V
    (A := 3) (by norm_num) (by
      intro l hl l' hl' i
      have hq : blockGrid N k (pencilChart r o l) = blockGrid N k (pencilChart r o l') :=
        (mem_filter.mp hl).2.trans (mem_filter.mp hl').2.symm
      have hclose : |l 0 - l' 0| ≤ 1 / (2 : ℝ) ^ (N * k) := by
        simpa only [pencilChart_zero] using
          (Submission.Obl.br3_rw_regularize.blockGrid_coordinate_close
            N k (pencilChart r o l) (pencilChart r o l') hq 0).le
      fin_cases i
      · change |l 0 - l' 0| ≤ 3 / (2 : ℝ) ^ (N * k)
        exact hclose.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      · change |l 1 - l' 1| ≤ 3 / (2 : ℝ) ^ (N * k)
        have hh := pencil_intercept_difference x l l'
          (hi l (mem_filter.mp hl).1) (hi l' (mem_filter.mp hl').1)
        have hp : |x 0| * |l 0 - l' 0| ≤ 1 / (2 : ℝ) ^ (N * k) := by
          simpa only [one_mul] using mul_le_mul hx hclose (abs_nonneg _) (by norm_num)
        calc
          _ ≤ _ := hh
          _ ≤ 1 / (2 : ℝ) ^ (N * k) + 2 * (1 / (2 : ℝ) ^ (N * k)) :=
            add_le_add hp (mul_le_mul_of_nonneg_left hρmesh (by norm_num))
          _ = _ := by ring)
  simpa only [V, Function.comp_def,
    show ((2 : ℝ) * 3 + 5) ^ 2 = 121 by norm_num] using hh

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
