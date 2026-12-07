import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.InvariantGenerators
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard Picard FrameSections
universe u
noncomputable section
variable {X Y : Scheme.{u}}
namespace FrameSections
theorem regularAt_of_regular {U : X.Opens} {d : Families X} {x : U}
    (h : Regular (unitValues U d) x) : d ∈ regularAt X x.val := by
  obtain ⟨V, hx, i, t, ht⟩ := h
  have hunit := X.toLocallyRingedSpace.toRingedSpace.isUnit_of_isUnit_germ V t fun y hy => by
    change IsUnit (germs V t ⟨y,hy⟩)
    rw [← ht]
    exact (d y).isUnit
  exact ⟨V,hx,hunit.unit,fun y hy => Units.ext ((ht ⟨y,hy⟩).trans
    (congrArg (X.presheaf.germ V y hy) hunit.unit_spec).symm)⟩
/-- The nonvanishing locus of a line-bundle section on an open. -/
def unitOpen {e : Frames X} {U : X.Opens} (s : sections e U) : X.Opens where
  carrier := {x | ∃ h : x ∈ U, IsUnit (s.val ⟨x,h⟩)}
  is_open' := isOpen_iff_forall_mem_open.mpr <| by
    rintro x ⟨hx, hu⟩
    obtain ⟨V,hv,i,t,ht⟩ := s.prop ⟨x,hx⟩
    have atPoint (y : V) : s.val ⟨y.val,i y.prop⟩ * ((e.val x y.val)⁻¹).val = germs V t y := ht y
    have hgen (y : V) : IsUnit (s.val ⟨y.val,i y.prop⟩) ↔ IsUnit (germs V t y) := by
      rw [← atPoint]
      exact ⟨fun h => h.mul (e.val x y.val)⁻¹.isUnit, isUnit_of_mul_isUnit_left⟩
    refine ⟨X.basicOpen t, fun y hy => ?_, (X.basicOpen t).isOpen, ?_⟩
    · have hV := X.basicOpen_le t hy
      exact ⟨i hV, (hgen ⟨y,hV⟩).mpr ((X.mem_basicOpen t y hV).mp hy)⟩
    · exact (X.mem_basicOpen t x hv).mpr ((hgen ⟨x,hv⟩).mp hu)
end FrameSections
namespace DeckAction
variable {q : Y ⟶ X} {G : Type*} [Group G] (A : DeckAction q G)
    (D : FrameDescent.ActionFrames A.hom)
/-- A trivialization compatible with the action on an entire open
inverse image. Outside this inverse image the frame values are arbitrary. -/
structure InvariantFrame (U : X.Opens) where
  frame : Families Y
  regular (y) (hy : y ∈ q ⁻¹ᵁ U) : D.equations.val y / frame ∈ regularAt Y y
  fixed (g : G) (y) (hy : y ∈ q ⁻¹ᵁ U) : frame y = D.change g y * pullFamilies (A.hom g) frame y
variable [Fintype G] {ι : Type*} [Fintype ι] {a b : ι → Γ(Y,⊤)} (split : A.SplitsDiagonal a b)
    (orbit : ∀ y z : Y, q y = q z → ∃ g, A.hom g y = z) [Surjective q] [IsAffineHom q]
    (hopen : IsOpenMap q)
include split orbit hopen in
theorem exists_invariantFrame (x : X) : ∃ U : X.Opens, x ∈ U ∧ Nonempty (A.InvariantFrame D U) := by
  classical
  obtain ⟨U,hU,hx,-⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ (⊤ : X.Opens) by trivial)
  obtain ⟨y, rfl⟩ := q.surjective x
  let V := q ⁻¹ᵁ U
  obtain ⟨s, hs, hinv⟩ := A.exists_invariant_unit D split U ⟨y,hx⟩
    (exists_section_unit_affine D.equations (hU.preimage q) _)
  let O := unitOpen s
  let W : X.Opens := ⟨q '' (O : Set Y), hopen _ O.isOpen⟩
  have allUnits : q ⁻¹ᵁ W ≤ O := by
    rintro z ⟨w, ⟨hw, hu⟩, hq⟩
    obtain ⟨g, hg⟩ := orbit w z hq
    subst z
    exact ⟨A.stays g U hw, A.isUnit_orbit D U s.val hinv hu g⟩
  have inside (z : Y) (h : z ∈ q ⁻¹ᵁ W) : z ∈ V := (allUnits h).choose
  let d : Families Y := fun z => if h : z ∈ q ⁻¹ᵁ W then ((allUnits h).choose_spec).unit else 1
  have hd (z : Y) (hz : z ∈ q ⁻¹ᵁ W) : (d z).val = s.val ⟨z,inside z hz⟩ := by
    simp only [d, dite_eq_left hz, IsUnit.unit_spec]
  refine ⟨W, ⟨y, ⟨hx,hs⟩, rfl⟩, ⟨d, ?_, ?_⟩⟩
  · intro z hz
    apply (regularAt Y z).inv_mem_iff.mp
    refine regularAt_of_regular (U := q ⁻¹ᵁ W) (x := ⟨z,hz⟩) ?_
    let i : q ⁻¹ᵁ W ≤ V := fun w h => inside w h
    have h := regular_res i (x := ⟨z,hz⟩) (s.prop ⟨z,inside z hz⟩)
    convert h using 1
    funext w
    change (((D.equations.val z w.val / d w.val)⁻¹)).val =
      s.val ⟨w.val,i w.prop⟩ * ((D.equations.val z w.val)⁻¹).val
    rw [inv_div, div_eq_mul_inv, Units.val_mul, hd _ w.prop]
  · intro g z hz
    apply Units.ext
    change (d z).val = _ * (A.hom g).stalkMap z ((d (A.hom g z)).val)
    rw [hd z hz, hd _ (A.stays g W hz)]
    exact (congrFun (hinv g) ⟨z,inside z hz⟩).symm
end DeckAction
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
