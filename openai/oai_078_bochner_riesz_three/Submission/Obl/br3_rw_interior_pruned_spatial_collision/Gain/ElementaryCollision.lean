import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Predicates
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Conditioning
import Submission.Obl.br3_discrete_high_low.Packing
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/ElementaryCollision.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0618; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

theorem Configuration.slope_support_card_le {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hC : Configuration ρ η s d P m T)
    {h : ℝ} (hh : 0 < h) :
    (((P.biUnion T).image (slopeLabel h)).card : ℝ) ≤ 2 / h + 2 := by
  classical
  have hsub : (P.biUnion T).image (slopeLabel h) ⊆
      Finset.Icc ⌊(-1 : ℝ) / h⌋ ⌊(1 : ℝ) / h⌋ := by
    intro k hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    have hbox := (abs_le.mp ((hC.2.2.2.2.2 x hx).2.1 l hl).1)
    exact Finset.mem_Icc.mpr
      ⟨Int.floor_mono (div_le_div_of_nonneg_right hbox.1 hh.le),
        Int.floor_mono (div_le_div_of_nonneg_right hbox.2 hh.le)⟩
  have hcount := Submission.Obl.br3_discrete_high_low.cast_card_Icc_floor_le
    (div_le_div_of_nonneg_right (by norm_num : (-1 : ℝ) ≤ 1) hh.le)
  calc
    _ ≤ ((Finset.Icc ⌊(-1 : ℝ) / h⌋ ⌊(1 : ℝ) / h⌋).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ _ := hcount.trans_eq (by ring)

/-- Bounded slopes alone supply a weak collision lower bound at every scale. -/
theorem Configuration.collision_ge_mesh {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hC : Configuration ρ η s d P m T)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    h / 4 ≤ collision P m T (slopeLabel h) := by
  have hcount := hC.slope_support_card_le hh
  have hCS := one_le_support_card_mul_collision (slopeLabel h) hC.1 hC.2.2.2.2.1
    (fun x hx => (hC.2.2.2.2.2 x hx).1)
  have hcard : (((P.biUnion T).image (slopeLabel h)).card : ℝ) ≤ 4 / h := by
    apply hcount.trans
    apply (le_div_iff₀ hh).mpr
    field_simp
    linarith
  have hcoef := mul_le_mul_of_nonneg_right hcard (collision_nonneg P m T (slopeLabel h))
  have he : 1 ≤ (4 / h) * collision P m T (slopeLabel h) := hCS.trans hcoef
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  have he' := mul_le_mul_of_nonneg_left he hh.le
  have hid : h * ((4 / h) * collision P m T (slopeLabel h)) =
      4 * collision P m T (slopeLabel h) := by field_simp
  simpa only [mul_one, hid, mul_comm] using he'

theorem Configuration.conditionalCollision_ge_mesh {I : Type*} [DecidableEq I]
    {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hC : Configuration ρ η s d P m T) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (q : Plane → I) :
    h / 4 ≤ conditionalCollision P m T (slopeLabel h) q :=
  (hC.collision_ge_mesh hh hh1).trans
    (collision_le_conditionalCollision T (slopeLabel h) q hC.1 hC.2.2.2.2.1)

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
