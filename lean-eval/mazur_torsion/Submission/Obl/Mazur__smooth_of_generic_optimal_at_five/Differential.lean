import Mathlib
import Submission.Lib.RelativeTangent
namespace Submission.Obl.Mazur__smooth_of_generic_optimal_at_five
open AlgebraicGeometry CategoryTheory KaehlerDifferential IsLocalRing TensorProduct
open Submission.Lib.RelativeTangent
universe u
/-- In a tower over a common base with formally smooth top algebra, the
Jacobi–Zariski sequence detects formal smoothness from a split injection on
differentials. -/
theorem formallySmooth_of_split_differential (R A B : Type*) [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Algebra.FormallySmooth R B]
    (h : ∃ l, l ∘ₗ mapBaseChange R A B = LinearMap.id) : Algebra.FormallySmooth A B := by
  have hs := (exact_mapBaseChange_map R A B).split_tfae'.out 2 1 rfl rfl |>.mp
    ⟨KaehlerDifferential.map_surjective R A B, h⟩
  refine ⟨(Module.Projective.iff_split_of_projective (map R A B B)
    (KaehlerDifferential.map_surjective R A B)).mpr hs.2, ?_⟩
  have hinj : Function.Injective (Algebra.H1Cotangent.δ R A B) := by
    rw [LinearMap.injective_iff_eq_zero_of_exact (Algebra.H1Cotangent.exact_map_δ R A B)]
    ext x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  have hzero := (LinearMap.injective_iff_eq_zero_of_exact
    (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B)).mp hs.1
  exact ⟨fun x y ↦ hinj (by rw [hzero]; rfl)⟩
/-- For local algebras essentially of finite type it suffices to check the
injection after tensoring with the residue field of the source scheme. -/
theorem formallySmooth_of_injective_fiber_differential (R A B : Type*) [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [IsLocalRing B]
    [Algebra.EssFiniteType R A] [Algebra.EssFiniteType R B] [Algebra.FormallySmooth R B]
    (h : Function.Injective ((mapBaseChange R A B).lTensor (ResidueField B))) :
    Algebra.FormallySmooth A B := by
  have : Module.Free B Ω[B⁄R] := Module.free_of_flat_of_isLocalRing
  exact formallySmooth_of_split_differential R A B <|
    (split_injective_iff_lTensor_residueField_injective _).mpr h
/-- Tangent vectors to the target at the image point may be taken with
coefficients in the residue field of the source point. If they all lift to
source tangent vectors, the map of local algebras is formally smooth. -/
theorem formallySmooth_of_surjective_tangent (R A B : Type*) [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [IsLocalRing B]
    [Algebra.EssFiniteType R A] [Algebra.EssFiniteType R B] [Algebra.FormallySmooth R B]
    (h : Function.Surjective (fun d : Derivation R B (ResidueField B) ↦ d.compAlgebraMap A)) :
    Algebra.FormallySmooth A B := by
  let k := ResidueField B
  let m := mapBaseChange R A B
  apply formallySmooth_of_injective_fiber_differential R A B
  change Function.Injective (m.baseChange k)
  apply LinearMap.dualMap_surjective_iff.mp
  intro v
  let w := (LinearMap.liftBaseChangeEquiv k).symm v
  let u := (LinearMap.liftBaseChangeEquiv B).symm w
  obtain ⟨d, hd⟩ := h (linearMapEquivDerivation R A u)
  refine ⟨d.liftKaehlerDifferential.liftBaseChange k, ?_⟩
  apply (LinearMap.liftBaseChangeEquiv k).symm.injective
  apply (LinearMap.liftBaseChangeEquiv B).symm.injective
  apply (linearMapEquivDerivation R A).injective
  ext a
  simpa [LinearMap.dualMap_apply, LinearMap.liftBaseChangeEquiv_symm_apply, m,
    mapBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, u, w]
    using Derivation.congr_fun hd a
theorem formallySmooth_stalk_of_surjectiveOnRelativeTangent {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) [Smooth (f ≫ g)] [LocallyOfFiniteType g]
    (x : X) (h : SurjectiveOnRelativeTangent f g x) :
    (f.stalkMap x).hom.FormallySmooth := by
  let R := S.presheaf.stalk (g (f x))
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let a := (g.stalkMap (f x)).hom
  let b := (f.stalkMap x).hom
  let : Algebra R A := a.toAlgebra
  let : Algebra A B := b.toAlgebra
  let : Algebra R B := (b.comp a).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType R A := LocallyOfFiniteType.stalkMap g (f x)
  have : Algebra.EssFiniteType R B := by
    have H := LocallyOfFiniteType.stalkMap (f ≫ g) x
    rw [Scheme.Hom.stalkMap_comp] at H
    exact H
  have : Algebra.FormallySmooth R B := by
    have H : x ∈ (f ≫ g).smoothLocus := (f ≫ g).smoothLocus_eq_top.ge (Set.mem_univ _)
    rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp] at H
    exact H
  exact formallySmooth_of_surjective_tangent R A B h
end Submission.Obl.Mazur__smooth_of_generic_optimal_at_five
