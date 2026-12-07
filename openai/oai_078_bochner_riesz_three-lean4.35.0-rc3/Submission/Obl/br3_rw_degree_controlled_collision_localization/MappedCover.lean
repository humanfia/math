import Submission.Obl.br3_rw_degree_controlled_collision_localization.Interfaces

/- Adapted from LOT o169/x0621, Witness/Repair.lean, occupied_mapped_cells.
The remaining repair declarations are imported from accepted BR3TwoSided. -/

set_option autoImplicit false
namespace Submission.Obl.br3_rw_degree_controlled_collision_localization
open Submission.Lib.BR3TwoSided (cells)

theorem occupied_mapped_cells {ρ η d h H : ℝ} {P Q : Finset Plane}
    (F G : Plane → Plane) (hh : 0 < h)
    (hρ : 0 < ρ) (hρh : ρ ≤ H) (hH1 : H ≤ 1)
    (hP : P.Nonempty) (hL : Submission.Lib.BR3TwoSided.Lower ρ η d P) (hQP : Q ⊆ P)
    (hF : ∀ x ∈ Q, ∀ y ∈ P, dist x y ≤ H → dist (F x) (G y) ≤ h) :
    ((Q.image (fun x => cells h (F x))).card : ℝ) * (ρ ^ η * H ^ d) ≤ 9 := by
  classical
  let tag : Plane → ℤ × ℤ := fun x => cells h (F x)
  let B := Q.image tag
  let rep : ℤ × ℤ → Plane := fun c =>
    if hc : ∃ x ∈ Q, tag x = c then hc.choose else 0
  let A := B.image rep
  have hrep (c : ℤ × ℤ) (hc : c ∈ B) : rep c ∈ Q ∧ tag (rep c) = c := by
    have he : ∃ x ∈ Q, tag x = c := Finset.mem_image.mp hc
    have hr : rep c = he.choose := by simp only [rep, dite_eq_left he]
    rw [hr]
    exact he.choose_spec
  have hAQ : A ⊆ Q := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact (hrep c hc).1
  have hrepinj : Set.InjOn rep B := by
    intro c hc c' hc' heq
    rw [← (hrep c hc).2, ← (hrep c' hc').2, heq]
  have hAcard : A.card = B.card := Finset.card_image_of_injOn hrepinj
  have hinj : Set.InjOn tag A := by
    intro x hx y hy heq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hy
    rw [(hrep c hc).2, (hrep c' hc').2] at heq
    exact congrArg rep heq
  have hcount := Finset.card_nsmul_le_card_nsmul
    (r := fun x y : Plane => dist y x ≤ H) (s := A) (t := P)
    (m := ρ ^ η * H ^ d * P.card) (n := (9 : ℝ))
    (fun x hx => hL x (hQP (hAQ hx)) H hρh hH1) (by
      intro y hy
      have hc := Submission.Lib.BR3TwoSided.Cells.cells_of_ball_card
        hh ((A.filter (fun x => dist y x ≤ H)).image F) (G y) (by
          intro w hw
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
          exact hF x (hAQ (Finset.mem_filter.mp hx).1) y hy (by
              simpa only [dist_comm] using (Finset.mem_filter.mp hx).2))
      rw [Finset.image_image] at hc
      change ((A.filter (fun x => dist y x ≤ H)).image tag).card ≤ 9 at hc
      have hf : Set.InjOn tag (A.filter (fun x => dist y x ≤ H)) :=
        hinj.mono (Finset.filter_subset _ _)
      rw [Finset.card_image_of_injOn hf] at hc
      exact_mod_cast hc)
  have hc : (B.card : ℝ) * (ρ ^ η * H ^ d * P.card) ≤ (P.card : ℝ) * 9 := by
    simpa only [nsmul_eq_mul, hAcard] using hcount
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  apply (mul_le_mul_iff_right₀ hPpos).mp
  calc
    (P.card : ℝ) * (((Q.image tag).card : ℝ) * (ρ ^ η * H ^ d)) =
        (B.card : ℝ) * (ρ ^ η * H ^ d * P.card) := by ring
    _ ≤ (P.card : ℝ) * 9 := hc

end Submission.Obl.br3_rw_degree_controlled_collision_localization
