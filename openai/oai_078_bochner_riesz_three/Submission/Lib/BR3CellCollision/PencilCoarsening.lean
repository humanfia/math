/- Adapted from: here:o161
Own x0586 PencilCoarsening.lean, checked commit155ab40. -/
import Submission.Lib.BR3CellCollision.Geometry
import Submission.Lib.BR3CellCollision.LabelCover

namespace Submission.Lib.BR3CellCollision

open Submission.Lib.BR3TwoSided
open scoped BigOperators

/-- A local coarse line count is paid for by ORIGINAL fine line populations.
Each coarse cell has an original pencil witness; different witnesses need not
belong to the same original pencil. -/
theorem Configuration.local_line_cell_count {ρ η s d a h : ℝ}
    {P Q : Finset Plane} {m : ℕ} {T : Plane → Finset Plane} {z : Plane}
    (hC : Configuration ρ η s d P m T)
    (hLT : ∀ x ∈ P, Lower ρ η s (T x))
    (hρ : 0 < ρ) (ha : 0 < a) (hh : 0 < h) (hρh : ρ ≤ h) (hh1 : h ≤ 1)
    (hρah : ρ ≤ a * h) (hQP : Q ⊆ P) (hQ : Q.Nonempty)
    (hQball : ∀ x ∈ Q, dist x z ≤ a) :
    (ρ ^ η * h ^ s * m) *
      (((Q.biUnion T).image (fun l => cells (6 * h) (localLine a z l))).card : ℝ) ≤
      9 * ((Q.biUnion T).card : ℝ) := by
  classical
  let J := Q.biUnion T
  let F := localLine a z
  let tag := fun l => cells (6 * h) (F l)
  let M : ℝ := ρ ^ η * h ^ s * m
  have hJ : J.Nonempty := by
    obtain ⟨x, hx⟩ := hQ
    have hc := hC.2.2.2.2.2 x (hQP hx)
    have hT : (T x).Nonempty := Finset.card_pos.mp (by simpa only [hc.1] using hC.2.2.2.2.1)
    obtain ⟨l, hl⟩ := hT
    exact ⟨l, Finset.mem_biUnion.mpr ⟨x, hx, hl⟩⟩
  have hc : 0 < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlower (l : Plane) (hl : l ∈ J) :
      M ≤ ((J.filter (fun y => dist (F y) (F l) ≤ (6 * h) / 3)).card : ℝ) := by
    obtain ⟨x, hxQ, hlT⟩ := Finset.mem_biUnion.mp hl
    have hxP := hQP hxQ
    have hrow := hC.2.2.2.2.2 x hxP
    have hsub : (T x).filter (fun y => dist y l ≤ h) ⊆
        J.filter (fun y => dist (F y) (F l) ≤ (6 * h) / 3) := by
      intro y hy
      obtain ⟨hyT, hyl⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxQ, hyT⟩, ?_⟩
      have hclose := localLine_close ha hh.le hρah
        ((Submission.Lib.BR3TwoSided.Packing.coordinate_dist_le x z 0).trans (hQball x hxQ))
        ((Submission.Lib.BR3TwoSided.Packing.coordinate_dist_le y l 0).trans hyl)
        (hrow.2.2.2.2 y hyT) (hrow.2.2.2.2 l hlT)
      change dist (localLine a z y) (localLine a z l) ≤ (6 * h) / 3
      linarith
    have hhL := (hLT x hxP l hlT h hρh hh1).trans
      (Nat.cast_le.mpr (Finset.card_le_card hsub))
    simpa only [M, hrow.1] using hhL
  have hcount := Submission.Lib.BR3CellCollision.Cover.weighted_image_count_of_centered_lower
    J F (fun _ => (1 : ℝ)) tag (r := 6 * h) (L := M / J.card) (K := 9)
    hJ (by positivity) (div_nonneg hM hc.le) (by norm_num) (fun _ => by norm_num)
    (by simpa using hc) (by
      intro l hl
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, div_mul_cancel₀ _ hc.ne'] using hlower l hl) (by
      intro w
      have ht := Submission.Lib.BR3TwoSided.Cells.cells_of_ball_card
        (by positivity : 0 < 6 * h) ((J.filter (fun l => dist (F l) w ≤ 6 * h)).image F) w (by
          intro v hv
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
          exact (Finset.mem_filter.mp hl).2)
      have ht' : ((J.filter (fun l => dist (F l) w ≤ 6 * h)).image tag).card ≤ 9 := by
        simpa only [Finset.image_image, Function.comp_def] using ht
      exact_mod_cast ht')
  apply (div_le_iff₀ hc).mp
  calc
    (ρ ^ η * h ^ s * m * (((Q.biUnion T).image (fun l => cells (6 * h) (localLine a z l))).card : ℝ)) /
        J.card = (M / J.card) * ((J.image tag).card : ℝ) := by ring
    _ ≤ 9 := hcount

end Submission.Lib.BR3CellCollision
