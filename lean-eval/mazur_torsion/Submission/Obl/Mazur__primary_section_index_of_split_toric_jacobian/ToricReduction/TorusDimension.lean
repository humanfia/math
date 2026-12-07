import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SplitTorus
import Mathlib.RingTheory.Smooth.StandardSmooth
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SplitTorus
open AlgebraicGeometry CategoryTheory AddMonoidAlgebra MvPolynomial
open scoped BigOperators
noncomputable section
variable {k L : Type} [Field k] [AddCommGroup L] {d : ℕ} (b : Module.Basis (Fin d) ℤ L)
private abbrev monomialUnit (l : L) : (AddMonoidAlgebra k L)ˣ :=
  (AddMonoidAlgebra.of k L).toHomUnits (.ofAdd l)
private theorem basis_ext {A : Type} [CommRing A] [Algebra k A] (f g : AddMonoidAlgebra k L →ₐ[k] A)
    (h : ∀ i, f (monomialUnit (k := k) (b i)) = g (monomialUnit (k := k) (b i))) : f = g := by
  let C (v : AddMonoidAlgebra k L →ₐ[k] A) :=
    ((v.toMonoidHom.comp (AddMonoidAlgebra.of k L)).toHomUnits.toAdditiveRight).toIntLinearMap
  have eq : C f = C g := b.ext fun i ↦ congrArg Additive.ofMul (Units.ext (h i))
  apply AddMonoidAlgebra.algHom_ext
  · intro l
    exact congrArg (fun y : Additive Aˣ ↦ (y.toMul : A)) (LinearMap.congr_fun eq l)
  · exact Subsingleton.elim _ _
private abbrev coordProduct (k : Type) [Field k] (d : ℕ) : MvPolynomial (Fin d) k := ∏ i, X i
/-- The group algebra of a free lattice is the polynomial chart with the product of
the basis coordinates inverted. -/
private def laurentChart : Localization.Away (coordProduct k d) ≃ₐ[k] AddMonoidAlgebra k L := by
  let P := MvPolynomial (Fin d) k
  let m := coordProduct k d
  let A := Localization.Away m
  let B := AddMonoidAlgebra k L
  let v : P →ₐ[k] B := aeval fun i ↦ (monomialUnit (k := k) (b i) : B)
  have hr (i : Fin d) : v (X i) = (monomialUnit (k := k) (b i) : B) := aeval_X ..
  have hunit : IsUnit (v m) := by
    change IsUnit (v (∏ i, X i))
    rw [map_prod]
    exact IsUnit.prod_univ_iff.mpr fun i ↦ (hr i) ▸ (monomialUnit (k := k) (b i)).isUnit
  let f : A →ₐ[k] B := IsLocalization.Away.liftAlgHom m hunit
  have hf (t : P) : f (algebraMap P A t) = v t := IsLocalization.Away.lift_eq m hunit t
  have hx (i : Fin d) : IsUnit (algebraMap P A (X i)) :=
    IsLocalization.Away.isUnit_of_dvd m (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let u (i : Fin d) := (hx i).unit
  let c := ((b.constr ℤ (fun i ↦ Additive.ofMul (u i))).toAddMonoidHom).toMultiplicativeLeft
  let g : B →ₐ[k] A := AddMonoidAlgebra.lift k A L ((Units.coeHom A).comp c)
  have hg (i : Fin d) : g (monomialUnit (k := k) (b i)) = algebraMap P A (X i) := by
    change (AddMonoidAlgebra.lift k A L _) ((AddMonoidAlgebra.of k L) (.ofAdd (b i))) = _
    rw [AddMonoidAlgebra.lift_of]
    change (((b.constr ℤ (fun j ↦ Additive.ofMul (u j))) (b i)).toMul : A) = _
    rw [b.constr_basis]
    exact (hx i).unit_spec
  apply AlgEquiv.ofAlgHom f g
  · apply basis_ext b
    intro i
    change f (g _) = _
    rw [hg,hf,hr]
    rfl
  · apply IsLocalization.algHom_ext (Submonoid.powers m)
    apply MvPolynomial.algHom_ext
    intro i
    change g (f (algebraMap P A (X i))) = algebraMap P A (X i)
    rw [hf,hr,hg]
variable (k L) [Module.Free ℤ L] [Module.Finite ℤ L]
/-- The coordinate algebra of a split torus is integral of the expected transcendence degree. -/
theorem domain_and_trdeg : IsDomain (AddMonoidAlgebra k L) ∧
    Algebra.trdeg k (AddMonoidAlgebra k L) = Module.finrank ℤ L := by
  let d := Module.finrank ℤ L
  let P := MvPolynomial (Fin d) k
  let m := coordProduct k d
  let A := Localization.Away m
  have hn : Submonoid.powers m ≤ nonZeroDivisors P :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i))
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A hn
  let e := laurentChart (k := k) (Module.finBasis ℤ L)
  refine ⟨Function.Injective.isDomain e.symm e.symm.injective,?_⟩
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr (IsLocalization.injective A hn)
  have : Algebra.IsAlgebraic P A := IsLocalization.isAlgebraic A (Submonoid.powers m)
  have he := trdeg_add_eq k P (A := A)
  rw [trdeg_eq_zero (R := P) (A := A),add_zero] at he
  rw [← e.trdeg_eq,← he]
  simp [P,MvPolynomial.trdeg_of_isDomain,d]
/-- The split torus is smooth of relative dimension the rank of its character lattice. -/
theorem smooth_dimension : SmoothOfRelativeDimension (Module.finrank ℤ L) (scheme k L).X.hom := by
  let d := Module.finrank ℤ L
  let P := MvPolynomial (Fin d) k
  let m := coordProduct k d
  let A := Localization.Away m
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 P A :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away m
  have : Algebra.IsStandardSmoothOfRelativeDimension d k A := by
    simpa only [zero_add] using Algebra.IsStandardSmoothOfRelativeDimension.trans d 0 k P A
  have hB := Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv d (laurentChart (k := k) (Module.finBasis ℤ L))
  change SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k L))))
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).mpr
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom,RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact hB
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SplitTorus
