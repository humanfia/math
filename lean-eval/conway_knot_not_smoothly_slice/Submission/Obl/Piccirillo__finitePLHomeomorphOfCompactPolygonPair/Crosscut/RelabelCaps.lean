import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.MarkedCapPolygon

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set
open Schoenflies (Plane)

/-- Use actual spatial coordinates in place of the normalized section
coordinates. The carriers and all four marked endpoints are retained. -/
def CapPolygon.relabel {A : Set Plane} {H K : Plane → ℝ} {σ τ : A → ℝ} {l r : ℝ}
    (P : CapPolygon A H σ l r) (a b s t : ℝ) (bp : 0 < b) (tp : 0 < t)
    (height : ∀ z ∈ A, K z = a + b * H z) (width : ∀ z, τ z = s + t * σ z) :
    CapPolygon A K τ (a+b*l) (a+b*r) := by
  let cross (C : CapCrossing A H l r) : CapCrossing A K (a+b*l) (a+b*r) :=
    { carrier := C.carrier
      left := C.left
      right := C.right
      inside := C.inside
      polygonal := C.polygonal
      arc := C.arc
      left_height := (height _ (C.inside C.arc.left_mem)).trans (congrArg (fun u => a+b*u) C.left_height)
      right_height := (height _ (C.inside C.arc.right_mem)).trans (congrArg (fun u => a+b*u) C.right_height)
      between := fun z hz hl hr => by
        rw [height z (C.inside hz)]
        exact ⟨add_lt_add_right (mul_lt_mul_of_pos_left (C.between z hz hl hr).1 bp) _,
          add_lt_add_right (mul_lt_mul_of_pos_left (C.between z hz hl hr).2 bp) _⟩ }
  exact { first := cross P.first
          second := cross P.second
          separator := s + t * P.separator
          below := fun x hx => (width x).trans_lt (add_lt_add_right (mul_lt_mul_of_pos_left (P.below x hx) tp) _)
          above := fun x hx => (add_lt_add_right (mul_lt_mul_of_pos_left (P.above x hx) tp) _).trans_eq (width x).symm
          bottom := P.bottom
          top := P.top
          bottom_arc := P.bottom_arc
          top_arc := P.top_arc
          bottom_poly := P.bottom_poly
          top_poly := P.top_poly
          bottom_height := fun z hz => (height z (interior_subset (P.inside (Or.inr (Or.inr hz))))).trans
            (congrArg (fun u => a+b*u) (P.bottom_height z hz))
          top_height := fun z hz => (height z (interior_subset (P.inside (Or.inl (Or.inr hz))))).trans
            (congrArg (fun u => a+b*u) (P.top_height z hz))
          jordan := P.jordan
          polygonal := P.polygonal
          inside := P.inside }

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
