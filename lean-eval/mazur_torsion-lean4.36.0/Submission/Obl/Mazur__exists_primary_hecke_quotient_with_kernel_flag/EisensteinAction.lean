import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.EisensteinFibers
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.EisensteinAction
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.AbelianImageQuotient
open EisensteinFibers HeckeProjection
noncomputable section
namespace IdealAction
variable {p : ℕ} (M : Model p) {L : Ideal M.T} {E : AbelianScheme baseQ}
  {q : M.J.group ⟶ E.group} (hq : IsIdealQuotient M L E q)
include hq
/-- Each Hecke operator descends as a homomorphism over the rational base. -/
theorem exists_descended_hom (t : M.T) :
    ∃ v : E.group ⟶ E.group, ∀ x : geometricGroup M.J,
      onPoints v (onPoints q x) = onPoints q (M.action t x) := by
  obtain ⟨s, hs⟩ := exists_hecke_endomorphism M t
  have hk : L ≤ projectionIdeal M (s ≫ q) := by
    intro u hu x
    have hc : M.action t (M.action u x) = M.action u (M.action t x) := by
      change (M.action t * M.action u) x = (M.action u * M.action t) x
      rw [← map_mul, ← map_mul, mul_comm]
    change (show Points M.J.group.X from M.action u x) ≫ s.hom.hom ≫ q.hom.hom = 1
    rw [← Category.assoc]
    change onPoints q (onPoints s (M.action u x)) = 0
    rw [← hs]
    exact (congrArg (onPoints q) hc).trans (hq.2.1 hu _)
  obtain ⟨v, hv, _⟩ := hq.2.2 E (s ≫ q) hk
  refine ⟨v, fun x ↦ ?_⟩
  rw [hs]
  exact (Category.assoc (show Points M.J.group.X from x) q.hom.hom v.hom.hom).trans
    ((congrArg (fun a : M.J.group ⟶ E.group ↦ (show Points M.J.group.X from x) ≫ a.hom.hom) hv).trans
      (Category.assoc (show Points M.J.group.X from x) s.hom.hom q.hom.hom).symm)
def descendedHom (t : M.T) : E.group ⟶ E.group := (exists_descended_hom M hq t).choose
theorem descendedHom_spec (t : M.T) (x : geometricGroup M.J) :
    onPoints (descendedHom M hq t) (onPoints q x) = onPoints q (M.action t x) :=
  (exists_descended_hom M hq t).choose_spec x
/-- The integral Hecke ring acts on the quotient, compatibly with the action on the Jacobian. -/
def action : M.T →+* AddMonoid.End (geometricGroup E) := by
  have := hq.1
  let a : M.T → AddMonoid.End (geometricGroup E) := fun t ↦ onPoints (descendedHom M hq t)
  have h (t : M.T) (x : geometricGroup M.J) : a t (onPoints q x) = onPoints q (M.action t x) :=
    descendedHom_spec M hq t x
  refine { toFun := a, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }
  · ext x
    obtain ⟨z, rfl⟩ := onPoints_surjective q x
    exact (h 1 z).trans (by rw [map_one]; rfl)
  · intro s t
    ext x
    obtain ⟨z, rfl⟩ := onPoints_surjective q x
    change a (s * t) (onPoints q z) = a s (a t (onPoints q z))
    rw [h, h, h, map_mul]
    rfl
  · ext x
    obtain ⟨z, rfl⟩ := onPoints_surjective q x
    exact (h 0 z).trans (by rw [map_zero]; exact (onPoints q).map_zero)
  · intro s t
    ext x
    obtain ⟨z, rfl⟩ := onPoints_surjective q x
    change a (s + t) (onPoints q z) = a s (onPoints q z) + a t (onPoints q z)
    rw [h, h, h, map_add]
    exact (onPoints q).map_add _ _
end IdealAction
variable {p : ℕ} (M : Model p) {E : AbelianScheme baseQ}
  {q : M.J.group ⟶ E.group} (hq : IsEisensteinQuotient M E q)
include hq
theorem exists_descended_hom (t : M.T) :
    ∃ v : E.group ⟶ E.group, ∀ x : geometricGroup M.J,
      onPoints v (onPoints q x) = onPoints q (M.action t x) :=
  IdealAction.exists_descended_hom M ((isIdealQuotient_eisenstein M E q).mpr hq) t
abbrev descendedHom (t : M.T) : E.group ⟶ E.group :=
  IdealAction.descendedHom M ((isIdealQuotient_eisenstein M E q).mpr hq) t
theorem descendedHom_spec (t : M.T) (x : geometricGroup M.J) :
    onPoints (descendedHom M hq t) (onPoints q x) = onPoints q (M.action t x) :=
  IdealAction.descendedHom_spec M _ t x
abbrev action : M.T →+* AddMonoid.End (geometricGroup E) :=
  IdealAction.action M ((isIdealQuotient_eisenstein M E q).mpr hq)
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.EisensteinAction
