import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RectangleMarked

open Set Metric Filter Function Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
noncomputable section
open AxialGerm (axialPoint)

theorem norm_axis (t : ℝ) : ‖axialPoint t‖ = |t| := by
  have h := EuclideanSpace.real_norm_sq_eq (axialPoint t)
  rw [Fin.sum_univ_three] at h
  change ‖axialPoint t‖ ^ 2 = 0^2 + t^2 + 0^2 at h
  nlinarith [sq_abs t,norm_nonneg (axialPoint t),abs_nonneg t]

/-- After comparison with the prescribed ambient homeomorphism the marked
rectangle has precisely the interior and exterior needed for ball-supported extraction. -/
theorem separate (h P : R3 ≃ₜ R3) {k : ℝ → R3} {b : ℝ} (one : 1 < b) {B : Set R3}
    (im : P '' model = k '' Icc (-b) b ∪ B) (axis : ∀ t ∈ Icc (-b) b, P (axialPoint t) = k t)
    (left : ⇑P =ᶠ[𝓝 (axialPoint (-1))] h) (right : ⇑P =ᶠ[𝓝 (axialPoint 1)] h)
    (inside : ∀ t : ℝ, |t| < 1 → ‖h.symm (k t)‖ < 1)
    (outside : ∀ y ∈ B, 1 < ‖h.symm y‖)
    (ends : ∀ t ∈ Icc (-b) b, 1 < |t| → k t = h (axialPoint t)) :
    ∃ g : R3 ≃ₜ R3, (⇑g =ᶠ[𝓝 (axialPoint (-1))] id) ∧ (⇑g =ᶠ[𝓝 (axialPoint 1)] id) ∧
      (∀ t : ℝ, |t| < 1 → ‖g (axialPoint t)‖ < 1) ∧
      (∀ x ∈ model, 1 < ‖x‖ → 1 < ‖g x‖) ∧
      (∀ t ∈ Icc (-1:ℝ) 1, h (g (axialPoint t)) = k t) := by
  let g := P.trans h.symm
  have fixed {z : R3} (eq : ⇑P =ᶠ[𝓝 z] h) : ⇑g =ᶠ[𝓝 z] id :=
    eq.mono fun x hx => h.symm_apply_eq.mpr hx
  have small : Icc (-1:ℝ) 1 ⊆ Icc (-b) b := Icc_subset_Icc (by linarith) one.le
  refine ⟨g,fixed left,fixed right,?_,?_,?_⟩
  · intro t ht
    change ‖h.symm (P (axialPoint t))‖ < 1
    rw [axis t (small (abs_le.mp ht.le))]; exact inside t ht
  · intro x hx non
    have y : P x ∈ k '' Icc (-b) b ∪ B := im ▸ mem_image_of_mem P hx
    rcases y with ⟨t,ht,eq⟩ | out
    · have line : axialPoint t = x := P.injective ((axis t ht).trans eq)
      have bound : 1 < |t| := by rwa [← line,norm_axis] at non
      have val := ends t ht bound
      change 1 < ‖h.symm (P x)‖
      rw [← eq,val,h.symm_apply_apply,norm_axis]; exact bound
    · exact outside _ out
  · intro t ht
    exact (h.apply_symm_apply _).trans (axis t (small ht))

/-- Push the support of a diameter adjustment through an axis-fixing ball
embedding. This allows a truncated ball to be used in the physical construction. -/
theorem transfer (e h w : R3 ≃ₜ R3) (into : MapsTo e (ball 0 1) (ball 0 1))
    (axis : ∀ t, e (axialPoint t) = axialPoint t) (supp : AxialGerm.SupportedIn w (ball 0 1))
    {k : ℝ → R3} (val : ∀ t ∈ Icc (-1:ℝ) 1, (e.trans h) (w (axialPoint t)) = k t) :
    ∃ W : R3 ≃ₜ R3, AxialGerm.SupportedIn W (ball 0 1) ∧ ∀ t ∈ Icc (-1:ℝ) 1, h (W (axialPoint t)) = k t := by
  obtain ⟨K,compact,inc,off⟩ := supp
  let W := (e.symm.trans w).trans e
  refine ⟨W,⟨e '' K,compact.image e.continuous,?_,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact into (inc hx)
  · intro x hx
    have avoid : e.symm x ∉ K := fun a => hx ⟨_,a,e.apply_symm_apply x⟩
    change e (w (e.symm x)) = x; rw [off avoid,id_eq,e.apply_symm_apply]
  · intro t ht
    have fix : e.symm (axialPoint t) = axialPoint t := e.symm_apply_eq.mpr (axis t).symm
    change h (e (w (e.symm (axialPoint t)))) = k t
    rw [fix]; exact val t ht

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
