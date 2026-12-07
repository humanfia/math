import Submission.Lib.ModularCuspChart
namespace Submission.Obl.Mazur__prime_level_chart_compactification
open AlgebraicGeometry CategoryTheory
open Submission.Lib.ModularCuspChart
/-- In an integral extension of domains, a retraction is injective because
its kernel contracts to zero. -/
private theorem bijective_of_integral_retraction {A B : Type*} [CommRing A] [Nontrivial A]
    [CommRing B] [IsDomain B] (f : A →+* B) (r : B →+* A) (hf : f.IsIntegral)
    (hr : r.comp f = RingHom.id A) : Function.Bijective f := by
  let := f.toAlgebra
  have : Algebra.IsIntegral A B := algebraMap_isIntegral_iff.mp hf
  have h : Function.LeftInverse r f := DFunLike.congr_fun hr
  have hi : Function.Injective r := by
    apply (RingHom.injective_iff_ker_eq_bot r).mpr
    apply (RingHom.ker r).eq_bot_of_under_eq_bot (R := A)
    change (RingHom.ker r).comap f = ⊥
    rw [RingHom.comap_ker, hr]
    exact (RingHom.injective_iff_ker_eq_bot (RingHom.id A)).mp Function.injective_id
  exact ⟨h.injective, fun b ↦ ⟨r b, hi (h (r b))⟩⟩
/-- On a universally closed integral model with a section, the global functions
are precisely the functions pulled back from the base. -/
theorem isIso_appTop_of_section (C : Over base) [IsIntegral C.left] [UniversallyClosed C.hom]
    (s : Section C) : IsIso C.hom.appTop := by
  apply (ConcreteCategory.isIso_iff_bijective C.hom.appTop).mpr
  refine bijective_of_integral_retraction C.hom.appTop.hom s.left.appTop.hom
    (isIntegral_appTop_of_universallyClosed C.hom) ?_
  change (C.hom.appTop ≫ s.left.appTop).hom = _
  rw [← Scheme.Hom.comp_appTop, s.w]
  rfl
end Submission.Obl.Mazur__prime_level_chart_compactification
