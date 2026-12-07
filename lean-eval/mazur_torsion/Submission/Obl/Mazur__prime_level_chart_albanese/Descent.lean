import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__prime_level_chart_albanese.CurveExtension
namespace Submission.Obl.Mazur__prime_level_chart_albanese
open AlgebraicGeometry CategoryTheory Limits Submission.Lib.PointedAlbanese
universe u
variable {S T : Scheme.{u}}
/-- Agreement after a schematically dominant map detects maps to separated
targets, including when the source has nilpotents. -/
theorem restrict_injective_of_ker_eq_bot {U X B : Over S}
    (i : U ⟶ X) [IsSchemeTheoreticallyDominant i.left] [IsSeparated B.hom] :
    Function.Injective (fun g : X ⟶ B ↦ i ≫ g) := by
  intro g h e
  let k := equalizer.ι g h
  have hk : (equalizer.lift i e).left ≫ k.left = i.left :=
    congrArg (fun l : U ⟶ X ↦ l.left) (equalizer.lift_ι i e)
  have : IsIso k.left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr <| bot_unique <| by
    simpa only [hk, Scheme.Hom.ker_eq_bot] using
      Scheme.Hom.le_ker_comp (equalizer.lift i e).left k.left
  apply Over.OverMorphism.ext
  exact (cancel_epi k.left).mp (congrArg (fun l : equalizer g h ⟶ B ↦ l.left)
    (equalizer.condition g h))
/-- Base change along a quasi-compact schematically dominant morphism
detects maps from flat schemes to separated schemes. -/
theorem baseChange_injective (j : T ⟶ S) [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {U B : Over S} [Flat U.hom] [IsSeparated B.hom] :
    Function.Injective (fun g : U ⟶ B ↦ (Over.pullback j).map g) := by
  intro g h e
  let i : Over.mk (pullback.fst U.hom j ≫ U.hom) ⟶ U := Over.homMk (pullback.fst U.hom j)
  have : IsSchemeTheoreticallyDominant i.left :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (pullback.fst U.hom j))
  apply restrict_injective_of_ker_eq_bot i
  apply Over.OverMorphism.ext
  exact (pullback.lift_fst ..).symm.trans <| (congrArg
    (fun l ↦ l.left ≫ pullback.fst B.hom j) e).trans (pullback.lift_fst ..)
/-- If every map to an abelian scheme extends uniquely across the open
immersion, the Abel map of the complete curve restricts to an Abel map. -/
theorem isAlbanese_of_restriction {U C : Over S} (c : Over.mk (𝟙 S) ⟶ U) (i : U ⟶ C)
    {J : AbelianScheme S} {a : C ⟶ J.group.X} (ha : IsAlbanese (c ≫ i) J a)
    (hr : ∀ B : AbelianScheme S, Function.Bijective (fun f : C ⟶ B.group.X ↦ i ≫ f)) :
    IsAlbanese c J (i ≫ a) := by
  refine ⟨(Category.assoc _ _ _).symm.trans ha.1, fun B f hf ↦ ?_⟩
  obtain ⟨g, hg⟩ := (hr B).surjective f
  change i ≫ g = f at hg
  obtain ⟨h, ⟨hh, he⟩, hu⟩ := ha.2 B g (by simpa only [Category.assoc, hg] using hf)
  refine ⟨h, ⟨hh, by rw [Category.assoc, he, hg]⟩, ?_⟩
  rintro h' ⟨hh', he'⟩
  apply hu h'
  refine ⟨hh', (hr B).injective ?_⟩
  simpa only [← Category.assoc, hg] using he'.trans hg.symm
/-- Extend a map from the generic chart over the generic curve by properness,
then lift the resulting map over the base using the Néron mapping property. -/
theorem restrict_bijective_of_generic_extension (j : T ⟶ S)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] [T.IsSeparated]
    {U C B : Over S} (i : U ⟶ C) [IsDominant i.left] [IsReduced C.left]
    [Flat U.hom] [IsProper B.hom]
    [IsIntegral ((Over.pullback j).obj C).left]
    [IsOpenImmersion ((Over.pullback j).map i).left]
    [IsDominant ((Over.pullback j).map i).left]
    (hv : ∀ x : ((Over.pullback j).obj C).left, x ∉ Set.range ((Over.pullback j).map i).left →
      ValuationRing (((Over.pullback j).obj C).left.presheaf.stalk x))
    (hN : Function.Surjective (fun g : C ⟶ B ↦ (Over.pullback j).map g)) :
    Function.Bijective (fun g : C ⟶ B ↦ i ≫ g) := by
  refine ⟨restrict_injective i, fun f ↦ ?_⟩
  have : IsProper ((Over.pullback j).obj B).hom :=
    inferInstanceAs (IsProper (pullback.snd B.hom j))
  obtain ⟨g, hg⟩ := (restrict_bijective_of_valuationRing ((Over.pullback j).map i) hv).surjective
    ((Over.pullback j).map f)
  obtain ⟨g', hg'⟩ := hN g
  refine ⟨g', baseChange_injective j ?_⟩
  simpa only [Functor.map_comp, hg'] using hg
end Submission.Obl.Mazur__prime_level_chart_albanese
