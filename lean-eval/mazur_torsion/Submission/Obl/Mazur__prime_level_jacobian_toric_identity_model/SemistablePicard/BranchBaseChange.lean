import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ExcisionGluing
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicard Picard
noncomputable section
universe u
variable {X X' : Scheme.{u}} {U : X.Opens} {ι : Type*} {B B' : ι → Scheme.{u}}
    {b : ∀ i, B i ⟶ X} {b' : ∀ i, B' i ⟶ X'} (N : Neighborhoods U b)
    (u : X' ⟶ X) (q : ∀ i, B' i ⟶ B i) (H : ∀ i, IsPullback (q i) (b' i) (b i) u)
/-- The opens which split the boundary and their lifts are stable under
arbitrary change of coefficients. -/
def Neighborhoods.baseChange : Neighborhoods (u ⁻¹ᵁ U) b' where
  V i := u ⁻¹ᵁ N.V i
  lift i := (H i).lift ((u ∣_ N.V i) ≫ N.lift i) (u ⁻¹ᵁ N.V i).ι (by
    rw [Category.assoc,N.fac,morphismRestrict_ι])
  fac i := (H i).lift_snd _ _ _
  cover := fun x hx ↦ N.cover (u x) hx
  unique := fun i j x hx hi hj ↦ N.unique i j hx hi hj
include H in
theorem outside_baseChange (outside : ∀ i (z : B i), b i z ∉ U → b i z ∈ N.V i) :
    ∀ i (z : B' i), b' i z ∉ u ⁻¹ᵁ U → b' i z ∈ (N.baseChange u q H).V i := by
  intro i z hz
  change u (b' i z) ∈ N.V i
  change u (b' i z) ∉ U at hz
  have e : b i (q i z) = u (b' i z) := congrArg (fun f : B' i ⟶ X ↦ f z) (H i).w
  rw [← e] at hz ⊢
  exact outside i _ hz
def relativePull : relative b →* relative b' :=
  ((pull u).comp (relative b).subtype).codRestrict _ fun L ↦ by
    apply (mem_relative b' _).mpr
    intro i
    change pull (b' i) (pull u L.val) = 1
    rw [← pull_comp_apply,← (H i).w,pull_comp_apply,(mem_relative b _).mp L.prop i,map_one]
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
