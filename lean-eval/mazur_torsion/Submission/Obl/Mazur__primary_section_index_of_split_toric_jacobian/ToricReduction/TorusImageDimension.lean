import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.FiberTranscendence
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.TorusDimension
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SplitTorus
open AlgebraicGeometry CategoryTheory FiberTranscendence
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k : Type) [Field k] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
private theorem generic_degree [IsDomain (AddMonoidAlgebra k X)] :
    let z : Spec (.of (AddMonoidAlgebra k X)) := ⟨⊥,inferInstance⟩
    degree (scheme k X).X z = Module.finrank ℤ X := by
  let A := AddMonoidAlgebra k X
  let P : Ideal A := ⊥
  let z : Spec (.of A) := ⟨P,inferInstance⟩
  have := IsLocalization.isAlgebraic P.ResidueField (nonZeroDivisors A)
  have eq := trdeg_add_eq k A (A := P.ResidueField)
  rw [trdeg_eq_zero (R := A) (A := P.ResidueField),add_zero] at eq
  exact (degree_spec (k := k) (A := A) z).trans (eq.symm.trans (domain_and_trdeg k X).2)
/-- A point in the image of the torus endomorphism realizes the full rank of its image
on characters in all characteristics. -/
theorem point_of_image_rank (f : X →ₗ[ℤ] X) :
    ∃ x : (scheme k X).X.left,
      degree (scheme k X).X ((map k f.toAddMonoidHom).hom.hom.left x) = Module.finrank ℤ f.range := by
  let Y := f.range
  let h := Y.subtype.toAddMonoidHom
  let g := f.rangeRestrict.toAddMonoidHom
  let A := AddMonoidAlgebra k X
  let B := AddMonoidAlgebra k Y
  have : IsDomain A := (domain_and_trdeg k X).1
  have : IsDomain B := (domain_and_trdeg k Y).1
  let z : Spec (.of A) := ⟨⊥,inferInstance⟩
  let w : Spec (.of B) := ⟨⊥,inferInstance⟩
  have inj : Function.Injective (AddMonoidAlgebra.mapDomain (R := k) h) :=
    AddMonoidAlgebra.mapDomain_injective (show Function.Injective h from Subtype.val_injective)
  have eq : (map k h).hom.hom.left z = w := by
    apply PrimeSpectrum.ext
    ext a
    change AddMonoidAlgebra.mapDomain h a = 0 ↔ a = 0
    exact (inj.eq_iff' (AddMonoidAlgebra.mapDomain_zero h))
  have hg : Function.Surjective g := fun y ↦ by
    obtain ⟨x,hx⟩ := y.prop
    exact ⟨x,Subtype.ext hx⟩
  have onto : Function.Surjective (AddMonoidAlgebra.mapDomain (R := k) g) :=
    AddMonoidAlgebra.coeffEquiv.symm.surjective.comp
      ((Finsupp.mapDomain_surjective hg).comp AddMonoidAlgebra.coeffEquiv.surjective)
  have : IsClosedImmersion (map k g).hom.hom.left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k g).toAlgHom.toRingHom) onto
  refine ⟨z,?_⟩
  rw [show f.toAddMonoidHom = h.comp g from rfl,map_comp]
  change degree _ ((map k g).hom.hom.left ((map k h).hom.hom.left z)) = _
  rw [degree_image_eq (map k g).hom.hom,eq]
  exact generic_degree k Y
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SplitTorus
