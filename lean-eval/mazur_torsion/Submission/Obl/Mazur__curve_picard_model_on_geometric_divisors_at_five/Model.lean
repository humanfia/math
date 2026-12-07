import Submission.Lib.CurvePicard.Abel
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Reduced
import Submission.Lib.PrimeChartGenericFiber
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite MonObj
open Submission.Lib.CurvePicard
open Submission.Lib.GeometricDivisors Submission.Lib.PointedAlbanese
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber
noncomputable section
universe u
variable {S : Scheme.{u}} {C : Over S} [GeometricallyIntegral C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] (c : Over.mk (𝟙 S) ⟶ C)
theorem commutative_of_represents (G : Grp (Over S))
    (e : yonedaGrp.obj G ≅ RelativePicard.functor c) : IsCommMonObj G.X := by
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro T
  refine ⟨⟨fun a b => ?_⟩⟩
  let h : (T ⟶ G.X) →* RelativePicard.classes c T := (e.hom.app (op T)).hom
  have hi : Function.Injective h := (ConcreteCategory.bijective_of_isIso (e.hom.app (op T))).1
  apply hi
  rw [h.map_mul, h.map_mul]
  exact mul_comm (h a) (h b)
theorem abelian_of_cover (G : Grp (Over S)) (hs : Smooth G.X.hom) (hsep : IsSeparated G.X.hom)
    (he : yonedaGrp.obj G ≅ RelativePicard.functor c)
    {V : Over S} (v : V ⟶ G.X) (hv : Surjective v.left)
    (hp : IsProper V.hom) (hc : GeometricallyConnected V.hom) :
    ∃ P : AbelianScheme S, P.group = G := by
  have : UniversallyClosed (v.left ≫ G.X.hom) := by rw [v.w]; infer_instance
  have := UniversallyClosed.of_comp_surjective v.left G.X.hom
  have : GeometricallyConnected (v.left ≫ G.X.hom) := by rwa [v.w]
  exact ⟨⟨G, hs, {}, Mazur__abelian_hom_connected_finite_factor.geometricallyConnected_of_comp
    v.left G.X.hom, commutative_of_represents c G he⟩, rfl⟩
section RationalFiber
open Limits
local instance : (Over.pullback genericInclusion).Monoidal :=
  (fun {S T : Scheme} (i : S ⟶ T) => (inferInstance : (Over.pullback i).Monoidal)) genericInclusion
variable (X : Over base) [GeometricallyIntegral X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom]
local instance : GeometricallyIntegral ((Over.pullback genericInclusion).obj X).hom :=
  inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom genericInclusion))
local instance : SmoothOfRelativeDimension 1 ((Over.pullback genericInclusion).obj X).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd X.hom genericInclusion))
local instance : IsProper ((Over.pullback genericInclusion).obj X).hom :=
  inferInstanceAs (IsProper (pullback.snd X.hom genericInclusion))
theorem model_of_representation (p : Section X)
    (G : Grp (Over base)) (hs : Smooth G.X.hom) (hsep : IsSeparated G.X.hom)
    (e : yonedaGrp.obj G ≅ RelativePicard.functor p)
    (eq : yonedaGrp.obj ((Over.pullback genericInclusion).mapGrp.obj G) ≅
      RelativePicard.functor (pullSection genericInclusion p))
    {V : Over base} (v : V ⟶ G.X) (hv : Surjective v.left)
    (hp : IsProper V.hom) (hc : GeometricallyConnected V.hom)
    (L : RelativePicard.classes (pullSection genericInclusion p) ((Over.pullback genericInclusion).obj X))
    (hL : IsAbelClass (pullSection genericInclusion p) L) :
    ∃ (P : AbelianScheme base)
      (a : (Over.pullback genericInclusion).obj X ⟶ (baseChange genericInclusion P).group.X),
      pullSection genericInclusion p ≫ a = η[_] ∧
      Function.Surjective (value (baseChange genericInclusion P) a) ∧
      ∀ D ∈ relations (baseChange genericInclusion P) a, IsPrincipal D := by
  obtain ⟨P, hP⟩ := abelian_of_cover p G hs hsep e v hv hp hc
  subst G
  exact ⟨P, RelativePicard.exists_abel_map _ (baseChange genericInclusion P) eq L hL⟩
end RationalFiber
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
