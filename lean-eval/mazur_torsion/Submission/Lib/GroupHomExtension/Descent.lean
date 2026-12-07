-- Adapted from: here:o035
import Submission.Lib.PointedAlbanese
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Sites.Fpqc
namespace Submission.Lib.GroupHomExtension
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
omit [IsSchemeTheoreticallyDominant i] [QuasiCompact i] in
theorem base_change_square {X W : Over S} (p : W ⟶ X) :
    IsPullback ((Over.pullback i).map p).left (pullback.fst W.hom i)
      (pullback.fst X.hom i) p.left := by
  apply IsPullback.of_right (t := (IsPullback.of_hasPullback X.hom i).flip)
  · simpa only [Over.pullback_map_left, pullback.lift_snd, Over.w] using
      (IsPullback.of_hasPullback W.hom i).flip
  · simp
/-- Existence of an extension is local for faithfully flat quasi-compact covers of the source.
The compatibility of two local extensions on the overlap follows from generic-fiber uniqueness. -/
theorem extend_of_cover {X W A : Over S} [Flat X.hom] [IsSeparated A.hom]
    (p : W ⟶ X) [Surjective p.left] [Flat p.left] [EffectiveEpi p.left]
    (q : (Over.pullback i).obj X ⟶ (Over.pullback i).obj A) (r : W ⟶ A)
    (hr : (Over.pullback i).map p ≫ q = (Over.pullback i).map r) :
    ∃ f : X ⟶ A, (Over.pullback i).map f = q := by
  let D : Over S := Over.mk (pullback.fst p.left p.left ≫ W.hom)
  let l : D ⟶ W := Over.homMk (pullback.fst p.left p.left)
  let t : D ⟶ W := Over.homMk (pullback.snd p.left p.left) (by
    dsimp [D]
    rw [← p.w, pullback.condition_assoc])
  have hc : l ≫ p = t ≫ p := Over.OverMorphism.ext pullback.condition
  have : Flat W.hom := by rw [← p.w]; infer_instance
  have : Flat D.hom := by dsimp [D]; infer_instance
  have hD : l ≫ r = t ≫ r := by
    apply base_change_hom_injective i
    change (Over.pullback i).map (l ≫ r) = (Over.pullback i).map (t ≫ r)
    rw [Functor.map_comp, Functor.map_comp, ← hr, ← Category.assoc, ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, hc]
  obtain ⟨f, hf⟩ := IsRegularEpi.exists_of_isKernelPair p.left (.of_hasPullback _) r.left
    (congrArg Over.Hom.left hD)
  let f' : X ⟶ A := Over.homMk f (by rw [← cancel_epi p.left, ← Category.assoc, hf, r.w, p.w])
  refine ⟨f', ?_⟩
  let F := Over.pullback i
  have : Surjective (F.map p).left := MorphismProperty.of_isPullback (base_change_square i p).flip
    (inferInstance : Surjective p.left)
  have : Flat (F.map p).left := MorphismProperty.of_isPullback (base_change_square i p).flip
    (inferInstance : Flat p.left)
  have := Flat.epi_of_flat_of_surjective (F.map p).left
  have := Over.epi_of_epi_left (F.map p)
  have hpf : p ≫ f' = r := Over.OverMorphism.ext hf
  exact (cancel_epi (F.map p)).mp ((F.map_comp p f').symm.trans ((congrArg F.map hpf).trans hr.symm))
end Submission.Lib.GroupHomExtension
