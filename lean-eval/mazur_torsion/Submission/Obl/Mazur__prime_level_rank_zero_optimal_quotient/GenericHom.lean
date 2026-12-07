import Submission.Lib.PointedAlbanese
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
namespace Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
universe u
/-- The inclusion of the generic point of an integral affine base is schematically dense. -/
theorem generic_point_schematically_dense (R K : Type u) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    constructor
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap R K)).mpr
      (le_trans ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)).le bot_le)
  exact IsSchemeTheoreticallyDominant.of_isDominant _
variable {S T : Scheme.{u}} (i : T ⟶ S) [IsSchemeTheoreticallyDominant i] [QuasiCompact i]
/-- Base change to a schematically dense, quasi-compact base change detects equality of maps
from a flat scheme to a separated scheme. -/
theorem base_change_hom_injective {X Y : Over S} [Flat X.hom] [IsSeparated Y.hom] :
    Function.Injective (fun f : X ⟶ Y => (Over.pullback i).map f) := by
  intro f g h
  let j := pullback.fst X.hom i
  let incl : Over.mk (j ≫ X.hom) ⟶ X := Over.homMk j
  have eq : incl ≫ f = incl ≫ g := by
    apply Over.OverMorphism.ext
    simpa [j, incl] using congrArg
      (fun z => (Over.Hom.left z) ≫ pullback.fst Y.hom i) h
  have hker := (equalizer.lift incl eq).left.le_ker_comp (equalizer.ι f g).left
  rw [← Over.comp_left, equalizer.lift_ι] at hker
  have hj : incl.left.ker = ⊥ := j.ker_eq_bot
  have hiso := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (eq_bot_iff.mpr (hker.trans_eq hj))
  apply Over.OverMorphism.ext
  rw [← cancel_epi (equalizer.ι f g).left]
  exact congrArg Over.Hom.left (equalizer.condition f g)
open scoped CategoryTheory.Obj in
/-- The extension of a generic-fiber group homomorphism to a morphism of flat group schemes
is again a group homomorphism when the target is separated. -/
theorem isMonHom_of_base_change {X Y : Over S} [MonObj X] [MonObj Y] [Flat X.hom]
    [IsSeparated Y.hom] (f : X ⟶ Y) [IsMonHom ((Over.pullback i).map f)] : IsMonHom f where
  one_hom := by
    have : Flat (𝟙_ (Over S)).hom := inferInstanceAs (Flat (𝟙 S))
    apply base_change_hom_injective i
    simpa [← cancel_epi (Functor.LaxMonoidal.ε (Over.pullback i))]
      using IsMonHom.one_hom ((Over.pullback i).map f)
  mul_hom := by
    have : Flat (X ⊗ X).hom := by rw [Over.tensorObj_hom]; infer_instance
    apply base_change_hom_injective i
    simpa [← cancel_epi (Functor.LaxMonoidal.μ (Over.pullback i) X X)]
      using IsMonHom.mul_hom ((Over.pullback i).map f)
end Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient
