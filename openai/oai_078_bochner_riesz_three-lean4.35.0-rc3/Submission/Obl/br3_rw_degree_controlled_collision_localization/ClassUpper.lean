import Submission.Obl.br3_rw_degree_controlled_collision_localization.ClassRepresentatives

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open Submission.Lib.BR3TwoSided (Upper cells)

/-- Heavy ORIGINAL row fibers give upper ball counts for the canonical
representatives, including representatives witnessed by a different point. -/
theorem pencil_rep_ball_count {ρ η s a M : ℝ} {i : Fin 2 → ℤ} {x : Plane}
    {T L : Finset Plane} {B : Finset (ℤ × ℤ)}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hx : |x 0| ≤ 1) (hU : Upper ρ η s T)
    (hinc : ∀ l ∈ T, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hTL : T ⊆ L) (hBT : B ⊆ T.image (klass a (ρ / (8 * a)) i))
    (hfloor : ∀ c ∈ B,
      M ≤ ((T.filter (fun l => klass a (ρ / (8 * a)) i l = c)).card : ℝ)) :
    ∀ (z : Plane) (r : ℝ), ρ / (2 * a) ≤ r → r ≤ 1 →
      M * (((B.image (zoomRep L a (ρ / (8 * a)) i)).filter
        (fun l => dist l z ≤ r)).card : ℝ) ≤
          32 * ρ ^ (-η) * r ^ s * T.card := by
  classical
  intro z r hδr hr1
  let w : ℝ := ρ / (8 * a)
  let tag := klass a w i
  let rep := zoomRep L a w i
  have hw : 0 < w := by dsimp [w]; positivity
  have hδ : 0 < ρ / (2 * a) := by positivity
  have hr : 0 < r := hδ.trans_le hδr
  have hρδ : ρ ≤ ρ / (2 * a) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * a)).mpr
    nlinarith
  have hρr : ρ ≤ r := hρδ.trans hδr
  have hwr : w ≤ r := by
    have he : w = ρ / (2 * a) / 4 := by dsimp [w]; field_simp; ring
    rw [he]
    linarith
  have hinj : Set.InjOn rep B := zoomRep_injective.mono
    (hBT.trans (Finset.image_subset_image hTL))
  have hb := representative_filter_budget T tag B rep (fun l => dist l z ≤ r)
    hM hinj hfloor
  have hsub : T.filter (fun l => dist (rep (tag l)) z ≤ r) ⊆
      T.filter (fun l => 2 * z 0 - 4 * r ≤ l 0 ∧ l 0 ≤ 2 * z 0 + 4 * r) := by
    intro l hl
    obtain ⟨hlT, hldist⟩ := Finset.mem_filter.mp hl
    have hc := Submission.Lib.BR3TwoSided.Cells.coord_close_of_cell_eq hw
      (zoomRep_cell (Finset.mem_image_of_mem tag (hTL hlT)))
    have hd := Submission.Lib.BR3TwoSided.Cells.abs_coord0_le_dist (rep (tag l)) z
    have ha0 : |rep (tag l) 0 - l 0 / 2| ≤ w := hc.1.le
    have hz0 : |rep (tag l) 0 - z 0| ≤ r := hd.trans hldist
    obtain ⟨haL, haU⟩ := abs_le.mp ha0
    obtain ⟨hzL, hzU⟩ := abs_le.mp hz0
    exact Finset.mem_filter.mpr ⟨hlT, by linarith, by linarith⟩
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have hi := Submission.Lib.BR3AffineGain.Affine.Sampling.slope_interval_count_le
    hρ hs hC hx hinc hU (2 * z 0 - 4 * r) (2 * z 0 + 4 * r)
  have hwidth : |(2 * z 0 + 4 * r) - (2 * z 0 - 4 * r)| = 8 * r := by
    rw [show (2 * z 0 + 4 * r) - (2 * z 0 - 4 * r) = 8 * r by ring,
      abs_of_pos (by positivity : 0 < 8 * r)]
  rw [hwidth, max_eq_right (by linarith : ρ ≤ 8 * r)] at hi
  have hp : (4 * (8 * r)) ^ s ≤ 32 * r ^ s := by
    rw [show (4 : ℝ) * (8 * r) = 32 * r by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) hr.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32) hs1)
      (Real.rpow_nonneg hr.le s)
  calc
    _ ≤ ((T.filter (fun l => dist (rep (tag l)) z ≤ r)).card : ℝ) := hb
    _ ≤ ((T.filter (fun l => 2 * z 0 - 4 * r ≤ l 0 ∧
        l 0 ≤ 2 * z 0 + 4 * r)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ρ ^ (-η) * (4 * (8 * r)) ^ s * T.card := hi
    _ ≤ ρ ^ (-η) * (32 * r ^ s) * T.card := by gcongr
    _ = _ := by ring

end Submission.Obl.br3_rw_degree_controlled_collision_localization
