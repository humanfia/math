import Submission.Obl.br3_weighted_graph_separation.Grid

/-! Adapted from: here:o005, session x0114, branch x0114-sampling_lib, commit 537c091, Submission/Lib/BR3Sampling/Packing.lean -/

namespace Submission.Obl.br3_eps_global_normalization.Sampling

open Submission.Lib.BR3Incidence

/-- A separated population in the bounded planar chart has polynomial size. -/
theorem plane_card_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (P : Finset Plane) (hb : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) :
    (P.card : ℝ) ≤ 64 / ρ ^ 2 := by
  classical
  have hinj : Set.InjOn (Submission.Obl.br3_weighted_graph_separation.pointCell (ρ / 2))
      (P : Set Plane) := by
    intro x hx y hy hxy
    by_contra hne
    have h := Submission.Obl.br3_weighted_graph_separation.pointCell_close
      (by positivity : 0 < ρ / 2) hxy
    linarith [hsep x hx y hy hne]
  calc
    (P.card : ℝ) = (P.image (Submission.Obl.br3_weighted_graph_separation.pointCell (ρ / 2))).card := by
      rw [Finset.card_image_of_injOn hinj]
    _ ≤ 16 / (ρ / 2) ^ 2 :=
      Submission.Obl.br3_weighted_graph_separation.pointCell_card (by positivity)
        (by linarith) P hb
    _ = _ := by ring

/-- The whole line union has polynomial size, even before global separation. -/
theorem line_union_card_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {P : Finset Plane} {T : Plane → Finset Plane}
    (hPb : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hTb : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hTs : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') :
    ((P.biUnion T).card : ℝ) ≤ 4096 / ρ ^ 4 := by
  classical
  calc
    ((P.biUnion T).card : ℝ) ≤ ∑ x ∈ P, ((T x).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ x ∈ P, 64 / ρ ^ 2 := Finset.sum_le_sum fun x hx =>
      plane_card_le hρ hρ1 _ (hTb x hx) (hTs x hx)
    _ = (P.card : ℝ) * (64 / ρ ^ 2) := by simp
    _ ≤ (64 / ρ ^ 2) * (64 / ρ ^ 2) :=
      mul_le_mul_of_nonneg_right (plane_card_le hρ hρ1 P hPb hPs) (by positivity)
    _ = _ := by ring

end Submission.Obl.br3_eps_global_normalization.Sampling
