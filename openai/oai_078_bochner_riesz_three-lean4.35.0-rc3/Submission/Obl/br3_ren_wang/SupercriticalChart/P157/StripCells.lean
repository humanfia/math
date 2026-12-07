-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/StripCells.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.PencilPrefix
import Submission.Obl.br3_discrete_high_low.Packing

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/StripCells.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open Submission.Lib.BR3Incidence (Plane)

/-- A sloping rectangle of horizontal length `2L` and transverse width `2w`
meets only linearly many grid cells in its long direction. The transverse
width in grid units remains explicit in `B`. -/
theorem strip_grid_cells_le {M L w B a : ℝ} (hM : 0 < M) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hwidth : M * w ≤ B) (ha : |a| ≤ 1)
    (P : Finset Plane) (z : Plane) :
    (((P.filter (fun x => |x 0 - z 0| ≤ L ∧
      |x 1 - z 1 - a * (x 0 - z 0)| ≤ w)).image
        (fun x i => (⌊M * x i⌋ : ℤ))).card : ℝ) ≤
      (4 * B + 7) ^ 2 * (2 * M * L + 2) := by
  classical
  let S := P.filter (fun x => |x 0 - z 0| ≤ L ∧
    |x 1 - z 1 - a * (x 0 - z 0)| ≤ w)
  let pin : Plane := WithLp.toLp 2 ![-a, z 1 - a * z 0]
  have hpin : |pin 0| ≤ 1 := by simpa only [pin, Matrix.cons_val_zero, abs_neg] using ha
  have hinc : ∀ x ∈ S, |pin 1 - x 0 * pin 0 - x 1| ≤ w := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2.2
    have heq : pin 1 - x 0 * pin 0 - x 1 =
        -(x 1 - z 1 - a * (x 0 - z 0)) := by dsimp [pin]; ring
    rwa [heq, abs_neg]
  have hc := Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers S
    (fun x i => (⌊M * x i⌋ : ℤ)) (fun x => (⌊M * x 0⌋ : ℤ))
    (pencil_prefix_cells_over_slope_of_bound hM hB hwidth S pin hpin hinc)
  have hslopes : ((S.image (fun x => (⌊M * x 0⌋ : ℤ))).card : ℝ) ≤ 2 * M * L + 2 := by
    have hsub : S.image (fun x => (⌊M * x 0⌋ : ℤ)) ⊆
        Finset.Icc ⌊M * (z 0 - L)⌋ ⌊M * (z 0 + L)⌋ := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      have hxL := abs_le.mp (Finset.mem_filter.mp hx).2.1
      apply Finset.mem_Icc.mpr
      constructor
      · exact Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hM.le)
      · exact Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hM.le)
    have hcard : ((S.image (fun x => (⌊M * x 0⌋ : ℤ))).card : ℝ) ≤
        ((Finset.Icc ⌊M * (z 0 - L)⌋ ⌊M * (z 0 + L)⌋).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hinterval := Submission.Obl.br3_discrete_high_low.cast_card_Icc_floor_le
      (a := M * (z 0 - L)) (b := M * (z 0 + L))
      (mul_le_mul_of_nonneg_left (by linarith) hM.le)
    refine hcard.trans (hinterval.trans ?_)
    linarith
  exact hc.trans (mul_le_mul_of_nonneg_left hslopes (sq_nonneg _))

/-- A uniform upper population per grid cell converts the rectangle cell
count into a bound on the full original point population. -/
theorem strip_population_le {M L w B a : ℝ} (hM : 0 < M) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hwidth : M * w ≤ B) (ha : |a| ≤ 1)
    (P : Finset Plane) (z : Plane) (p : ℕ)
    (hpop : ∀ c ∈ P.image (fun x i => (⌊M * x i⌋ : ℤ)),
      (P.filter (fun x => (fun i => (⌊M * x i⌋ : ℤ)) = c)).card ≤ p) :
    ((P.filter (fun x => |x 0 - z 0| ≤ L ∧
      |x 1 - z 1 - a * (x 0 - z 0)| ≤ w)).card : ℝ) ≤
      (4 * B + 7) ^ 2 * (2 * M * L + 2) * p := by
  classical
  have h := Submission.Obl.br3_critical_sparse_of_kt.card_filter_le_image_mul P
    (fun x i => (⌊M * x i⌋ : ℤ))
    (fun x => |x 0 - z 0| ≤ L ∧ |x 1 - z 1 - a * (x 0 - z 0)| ≤ w) p hpop
  calc
    _ ≤ (((P.filter (fun x => |x 0 - z 0| ≤ L ∧
        |x 1 - z 1 - a * (x 0 - z 0)| ≤ w)).image
          (fun x i => (⌊M * x i⌋ : ℤ))).card : ℝ) * p := by exact_mod_cast h
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (strip_grid_cells_le hM hL hB hwidth ha P z) (Nat.cast_nonneg _)

/-- Replacing a rounded coarse slope by an actual bounded line slope costs
only a factor two in transverse width, while retaining all points. -/
theorem rounded_strip_population_le {M ρ h B a c : ℝ} (hM : 0 < M)
    (hρ : 0 ≤ ρ) (hh : 0 < h) (hB : 0 ≤ B) (hwidth : M * (2 * ρ) ≤ B)
    (ha : |a| ≤ 1) (hclose : |c - a| ≤ h) (P : Finset Plane) (z : Plane) (p : ℕ)
    (hpop : ∀ d ∈ P.image (fun x i => (⌊M * x i⌋ : ℤ)),
      (P.filter (fun x => (fun i => (⌊M * x i⌋ : ℤ)) = d)).card ≤ p) :
    ((P.filter (fun x => |x 0 - z 0| ≤ ρ / h ∧
      |x 1 - z 1 - c * (x 0 - z 0)| ≤ ρ)).card : ℝ) ≤
      (4 * B + 7) ^ 2 * (2 * M * (ρ / h) + 2) * p := by
  classical
  refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans
    (strip_population_le hM (div_nonneg hρ hh.le) hB hwidth ha P z p hpop)
  intro x hx
  obtain ⟨hxP, hxL, hxw⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxP, hxL, ?_⟩
  have hprod : |(c - a) * (x 0 - z 0)| ≤ ρ := by
    rw [abs_mul]
    have hprodBound := mul_le_mul hclose hxL (abs_nonneg _) hh.le
    have heq : h * (ρ / h) = ρ := by field_simp
    rwa [heq] at hprodBound
  calc
    |x 1 - z 1 - a * (x 0 - z 0)| =
        |(x 1 - z 1 - c * (x 0 - z 0)) + (c - a) * (x 0 - z 0)| := by
      congr 1; ring
    _ ≤ |x 1 - z 1 - c * (x 0 - z 0)| + |(c - a) * (x 0 - z 0)| := abs_add_le _ _
    _ ≤ 2 * ρ := by linarith

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
