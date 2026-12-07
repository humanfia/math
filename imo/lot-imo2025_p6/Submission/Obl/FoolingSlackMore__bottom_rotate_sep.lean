import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMore.bottom_rotate_sep`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackMore__bottom_rotate_sep`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackMore__bottom_rotate_sep/`
belong to this obligation.
-/

namespace Submission.Obl.FoolingSlackMore__bottom_rotate_sep

open Imo2025P6

/-- The 180 degree rotation of a cell, `(i, j) ↦ (Fin.rev i, Fin.rev j)`. -/
abbrev rot {n : ℕ} (p : Point n) : Point n := (Fin.rev p.1, Fin.rev p.2)

lemma rot_rot {n : ℕ} (p : Point n) : rot (rot p) = p := by
  simp [rot]

lemma rot_injective {n : ℕ} : Function.Injective (@rot n) := by
  intro p q h
  have := congrArg (@rot n) h
  simpa [rot_rot] using this

/-- If `z` lies in the rotation of `S`, then `z` rotated back lies in `S`. -/
lemma rot_mem_of_mem_image {n : ℕ} {S : Finset (Point n)} {z : Point n}
    (hz : z ∈ S.image (@rot n)) : rot z ∈ S := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  simpa [rot] using hp

/-- Reversal of both coordinates swaps the roles of `min` and `max` of the
coordinate values: a black cell in the closed bounding box of the rotated
points is a black cell in the closed bounding box of the original points
(after rotating the black cell too). -/
lemma rev_bounds {n : ℕ} (x y c : Fin n)
    (h1 : min (Fin.rev x).val (Fin.rev y).val ≤ c.val)
    (h2 : c.val ≤ max (Fin.rev x).val (Fin.rev y).val) :
    min x.val y.val ≤ (Fin.rev c).val ∧ (Fin.rev c).val ≤ max x.val y.val := by
  have hx := x.isLt
  have hy := y.isLt
  have hc := c.isLt
  simp only [Fin.val_rev] at *
  omega

end Submission.Obl.FoolingSlackMore__bottom_rotate_sep

theorem Submission.FoolingSlackMore.bottom_rotate_sep : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B B' : Finset (Imo2025P6.Point n)), (∀ (i j : Fin n), ((i, j) ∈ B' ↔ (Fin.rev i, Fin.rev j) ∈ B)) → ∀ (S : Finset (Imo2025P6.Point n)), (∀ z ∈ S, z ∉ B') → (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ B', min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) → ∃ (S' : Finset (Imo2025P6.Point n)), (∀ z ∈ S', z ∉ B) ∧ (∀ z ∈ S', ∀ z' ∈ S', z ≠ z' → ∃ b ∈ B, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S'.card = S.card := by
  intro n _ hn B B' hBB S hS hsep
  refine ⟨S.image Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact fun h => hS p hp ((hBB p.1 p.2).mpr (by simpa using h))
  · intro z hz z' hz' hne
    have hzS : Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot z ∈ S :=
      Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot_mem_of_mem_image hz
    have hzS' : Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot z' ∈ S :=
      Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot_mem_of_mem_image hz'
    have hrotne : Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot z ≠
        Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot z' := fun h =>
      hne (Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot_injective h)
    obtain ⟨b, hb, h1, h2, h3, h4⟩ :=
      hsep (Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot z) hzS
        (Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot z') hzS' hrotne
    refine ⟨Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot b, ?_, ?_, ?_⟩
    · exact (hBB b.1 b.2).mp (by simpa using hb)
    · exact (Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rev_bounds z.1 z'.1 b.1 h1 h2).1
    · exact ⟨(Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rev_bounds z.1 z'.1 b.1 h1 h2).2,
        (Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rev_bounds z.2 z'.2 b.2 h3 h4).1,
        (Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rev_bounds z.2 z'.2 b.2 h3 h4).2⟩
  · exact Finset.card_image_of_injective S Submission.Obl.FoolingSlackMore__bottom_rotate_sep.rot_injective
