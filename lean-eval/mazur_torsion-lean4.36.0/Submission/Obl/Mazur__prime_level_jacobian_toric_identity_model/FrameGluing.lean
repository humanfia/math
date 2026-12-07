import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.FrameReduction
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.InvariantFrames
import Submission.Lib.ClosedFiberImmersion
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.FrameGluing
open AlgebraicGeometry CategoryTheory Limits IsLocalRing TopologicalSpace
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open Submission.Lib.FiniteProjectiveLineFiber
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}}
/-- A global section that generates in each stalk specifies a global frame. -/
theorem trivial_of_generator {e : Frames X} (s : sections e ⊤)
    (hs : ∀ x : X, IsUnit (s.val ⟨x,trivial⟩)) : (QuotientGroup.mk e : Picard.Group X) = 1 := by
  let c : Picard.Families X := fun x ↦ (hs x).unit
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨c,fun x ↦ (Picard.regularAt X x).inv_mem_iff.mp ?_⟩
  apply regularAt_of_regular (U := ⊤) (x := ⟨x,trivial⟩)
  have he : unitValues ⊤ (e.val x / c)⁻¹ = s.val * unitValues ⊤ (e.val x)⁻¹ := by
    funext y
    change (((e.val x y.val / c y.val)⁻¹)).val = s.val y * ((e.val x y.val)⁻¹).val
    rw [inv_div,div_eq_mul_inv,Units.val_mul,(hs y.val).unit_spec]
  rw [he]
  exact s.prop ⟨x,trivial⟩
def nonvanishing (f : Y ⟶ X) {e : Frames X} {U : X.Opens} (a : sections e U) : Prop :=
  ∀ x : f ⁻¹ᵁ U, IsUnit ((pullSections f e U a).val x)
variable (p : X ⟶ Spec (.of R)) (v : Y ⟶ Spec (.of (ResidueField R))) (f : Y ⟶ X)
    (H : IsPullback f v p (baseMap R (ResidueField R)))
include H
/-- For a proper family it suffices for a global section to generate on the closed fiber. -/
theorem trivial_of_closed_generator [UniversallyClosed p] {e : Frames X} (s : sections e ⊤)
    (hs : nonvanishing f s) : (QuotientGroup.mk e : Picard.Group X) = 1 := by
  apply trivial_of_generator s
  have ht := Submission.Lib.ClosedFiberImmersion.opens_eq_top_of_closed_fiber p (unitOpen s) (by
    intro x hx
    let a := closedPoint (ResidueField R)
    obtain ⟨y,hy,_⟩ := Scheme.exists_preimage_of_isPullback H x a
      (hx.trans (PrimeSpectrum.comap_residue R a).symm)
    subst x
    exact ⟨trivial,(isUnit_map_iff (f.stalkMap y).hom _).mp (hs ⟨y,trivial⟩)⟩)
  intro x
  obtain ⟨_,hx⟩ := (show x ∈ unitOpen s from ht.symm ▸ Opens.mem_top x)
  exact hx
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.FrameGluing
