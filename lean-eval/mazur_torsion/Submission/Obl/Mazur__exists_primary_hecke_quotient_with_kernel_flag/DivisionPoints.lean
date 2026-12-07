import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.SmoothCurveExtension.CurveStalk
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DivisionFieldRelations
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.FiniteHeckeImage
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PointTransport
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.PointSplittingField
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DivisionPoints
open CategoryTheory AlgebraicGeometry MonObj NumberField
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PointedAlbanese
open Submission.Lib.PrimaryHeckeDescent Submission.Lib.GeometricDivisors
open DivisionFieldRelations PointTransport
noncomputable section
abbrev domain (E : Type) [Field E] [Algebra ℚ E] := Over.mk (sp (algebraMap ℚ E))
def toGeom (A : AbelianScheme baseQ) (E : DivisionField) :
    (domain E ⟶ A.group.X) →* Points A.group.X :=
  pre A.group.X (sp (algebraMap E closureQ)) (by
    rw [sp_comp]
    exact congrArg sp (IsScalarTower.algebraMap_eq ℚ E closureQ).symm)
def conjugate (A : AbelianScheme baseQ) {E : Type} [Field E] [Algebra ℚ E] (g : Gal(E/ℚ)) :
    (domain E ⟶ A.group.X) →* (domain E ⟶ A.group.X) :=
  pre _ (sp g.toRingHom) (by rw [sp_comp]; exact congrArg sp (RingHom.ext g.commutes))
theorem toGeom_conjugate (A : AbelianScheme baseQ) (E : DivisionField)
    (σ : Galois) (x : domain E ⟶ A.group.X) :
    toGeom A E (conjugate A (AlgEquiv.restrictNormalHom E σ) x) =
      (galois A σ (show geometricGroup A from toGeom A E x)).toMul := by
  apply Over.OverMorphism.ext
  change sp _ ≫ sp _ ≫ x.left = sp _ ≫ sp _ ≫ x.left
  rw [← Category.assoc, ← Category.assoc, sp_comp, sp_comp]
  exact congrArg (fun t ↦ sp t ≫ x.left) (RingHom.ext (σ.restrictNormal_commutes E))
/-- All geometric prime torsion points descend to a single finite Galois field. -/
structure Split (A : AbelianScheme baseQ) (ℓ : ℕ) where
  E : DivisionField
  z : E
  primitive : IsPrimitiveRoot z ℓ
  rational : ∀ x : geometricGroup A, ℓ • x = 0 →
    ∃ y : domain E ⟶ A.group.X, toGeom A E y = x.toMul
theorem exists_split (A : AbelianScheme baseQ) {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Split A ℓ) := by
  classical
  let H := boundedTorsion ℓ (geometricGroup A)
  have : Finite H := finite_boundedTorsion A hℓ.ne_zero
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot closureQ ℓ
  let C := FiniteGaloisIntermediateField.adjoin ℚ {ζ}
  have := A.smooth
  obtain ⟨E,hC,hE⟩ := ResidualFlag.geometric_points_field A.group.X (fun x : H ↦ x.val.toMul) C
  let z : E := ⟨ζ,hC (FiniteGaloisIntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ))⟩
  refine ⟨⟨E,z,IsPrimitiveRoot.of_map_of_injective (f := E.toIntermediateField.subtype)
    (by exact hζ) Subtype.val_injective,?_⟩⟩
  intro x hx
  obtain ⟨y,hy,hw⟩ := hE ⟨x,hx⟩
  exact ⟨Over.homMk y hw,Over.OverMorphism.ext hy⟩
theorem Split.fixed {A : AbelianScheme baseQ} {ℓ : ℕ} (s : Split A ℓ)
    (σ : Galois) (hσ : AlgEquiv.restrictNormalHom s.E σ = 1)
    (x : geometricGroup A) (hx : ℓ • x = 0) : galois A σ x = x := by
  obtain ⟨y,hy⟩ := s.rational x hx
  change Additive.ofMul (toGeom A s.E y) = x at hy
  rw [← hy]
  apply Over.OverMorphism.ext (f := (galois A σ _).toMul) (g := toGeom A s.E y)
  exact ResidualFlag.fixes_point_over_field y.left σ hσ
theorem toGeom_injective (A : AbelianScheme baseQ) (E : DivisionField) :
    Function.Injective (toGeom A E) := by
  let i : domain closureQ ⟶ domain E := Over.homMk (sp (algebraMap E closureQ)) (by
    change sp _ ≫ sp _ = sp _
    rw [sp_comp]
    exact congrArg sp (IsScalarTower.algebraMap_eq ℚ E closureQ).symm)
  have : IsDominant i.left := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    (((RingHom.injective_iff_ker_eq_bot _).mp (algebraMap E closureQ).injective).le.trans bot_le)⟩
  have := A.proper
  have : IsReduced (domain E).left := inferInstanceAs (IsReduced (Spec (.of E)))
  exact Submission.Lib.SmoothCurveExtension.restrict_injective i
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DivisionPoints
