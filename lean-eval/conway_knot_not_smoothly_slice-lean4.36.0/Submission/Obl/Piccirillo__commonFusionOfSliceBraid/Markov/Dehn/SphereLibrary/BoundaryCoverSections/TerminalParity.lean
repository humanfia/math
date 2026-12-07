-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/TerminalParity.lean.
-- Adapted from: here:o022
module
public import Mathlib
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.TerminalHurewicz
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology

section
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace Coefficients

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_surface_mod_two_local_class.IntModule, obligation o264, Submission/Obl/hs_compact_surface_mod_two_local_class/Coefficients.lean:18-18, lib 73afa41051ce.
abbrev IntModule := ModuleCat.of ℤ ℤ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_surface_mod_two_local_class.ModTwo, obligation o264, Submission/Obl/hs_compact_surface_mod_two_local_class/Coefficients.lean:19-19, lib 73afa41051ce.
abbrev ModTwo := ModuleCat.of ℤ (ZMod 2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_surface_mod_two_local_class.coefficientChains, obligation o264, Submission/Obl/hs_compact_surface_mod_two_local_class/Coefficients.lean:21-24, lib 73afa41051ce.
/-- Simplicial chains, with the simplicial set fixed and coefficients varying. -/
abbrev coefficientChains (S : SSet.{0}) : ModuleCat.{0} ℤ ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  SSet.chainComplexFunctor.{0} (ModuleCat.{0} ℤ) ⋙
    (evaluation _ _).obj S

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_surface_mod_two_local_class.modTwoReduction, obligation o264, Submission/Obl/hs_compact_surface_mod_two_local_class/Coefficients.lean:26-28, lib 73afa41051ce.
/-- The coefficient reduction homomorphism. -/
def modTwoReduction : IntModule ⟶ ModTwo :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_surface_mod_two_local_class.coefficientSequence, obligation o264, Submission/Obl/hs_compact_surface_mod_two_local_class/Coefficients.lean:30-37, lib 73afa41051ce.
/-- The exact coefficient sequence `0 → ℤ → ℤ → ℤ/2 → 0`. -/
abbrev coefficientSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (2 • 𝟙 IntModule) modTwoReduction (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (((2 : ℤ) • x : ℤ) : ZMod 2) = 0
    simp [show (2 : ZMod 2) = 0 by decide])

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_surface_mod_two_local_class.coproductCoefficientIso, obligation o264, Submission/Obl/hs_compact_surface_mod_two_local_class/Coefficients.lean:39-48, lib 73afa41051ce.
private def coproductCoefficientIso (I : Type) :
    (Functor.const (Discrete I) : ModuleCat.{0} ℤ ⥤ Discrete I ⥤ ModuleCat.{0} ℤ) ⋙ colim ≅
      (sigmaConst.{0} (C := ModuleCat.{0} ℤ)).flip.obj I := by
  refine NatIso.ofComponents (fun A => ?_) ?_
  · exact HasColimit.isoOfNatIso (Discrete.natIso (fun _ => Iso.refl _))
  · intro A B f
    apply colimit.hom_ext
    intro i
    simp
    exact (Sigma.ι_map (fun _ : I => f) i.as).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_surface_mod_two_local_class.coefficientChains_shortExact, obligation o264, Submission/Obl/hs_compact_surface_mod_two_local_class/Coefficients.lean:50-63, lib 73afa41051ce.
/-- Coproducts of coefficient sequences are exact. -/
theorem coefficientChains_shortExact (S : SSet.{0})
    (E : ShortComplex (ModuleCat.{0} ℤ)) (hE : E.ShortExact) :
    (E.map (coefficientChains S)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let F := (sigmaConst.{0} (C := ModuleCat.{0} ℤ)).flip.obj (S _⦋n⦌)
  let : PreservesFiniteLimits F := preservesFiniteLimits_of_natIso
    (coproductCoefficientIso (S _⦋n⦌))
  let : PreservesFiniteColimits F := preservesFiniteColimits_of_natIso
    (coproductCoefficientIso (S _⦋n⦌))
  have := hE.mono_f
  have := hE.epi_g
  exact hE.map F

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_surface_mod_two_local_class.coefficientSequence_shortExact, obligation o264, Submission/Obl/hs_compact_surface_mod_two_local_class/Coefficients.lean:65-82, lib 73afa41051ce.
theorem coefficientSequence_shortExact : coefficientSequence.ShortExact where
  mono_f := by
    apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective (fun x : ℤ => 2 * x)
    intro a b h
    change (2 : ℤ) * a = 2 * b at h
    omega
  epi_g := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    change Function.Surjective (fun x : ℤ => (x : ZMod 2))
    exact ZMod.intCast_surjective
  exact := by
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    change ∀ x : ℤ, (x : ZMod 2) = 0 → ∃ y : ℤ, 2 * y = x
    intro x hx
    change (x : ZMod 2) = 0 at hx
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx
    exact ⟨y, hy.symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_surface_mod_two_local_class.coefficientHomology, obligation o264, Submission/Obl/hs_compact_surface_mod_two_local_class/Coefficients.lean:84-85, lib 73afa41051ce.
abbrev coefficientHomology (S : SSet.{0}) (n : ℕ) : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  coefficientChains S ⋙ HomologicalComplex.homologyFunctor _ _ n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_surface_mod_two_local_class.reductionHomology, obligation o264, Submission/Obl/hs_compact_surface_mod_two_local_class/Coefficients.lean:87-89, lib 73afa41051ce.
def reductionHomology (S : SSet.{0}) (n : ℕ) :
    S.homology IntModule n ⟶ S.homology ModTwo n :=
  (coefficientHomology S n).map modTwoReduction

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_surface_mod_two_local_class.reductionHomology_eq_zero_iff, obligation o264, Submission/Obl/hs_compact_surface_mod_two_local_class/Coefficients.lean:91-123, lib 73afa41051ce.
/-- An integral class reduces to zero precisely when it is divisible by two. -/
theorem reductionHomology_eq_zero_iff (S : SSet.{0}) (n : ℕ)
    (a : (S.homology IntModule n : ModuleCat.{0} ℤ)) :
    (reductionHomology S n).hom a = 0 ↔ Even a := by
  have h := (coefficientChains_shortExact S coefficientSequence coefficientSequence_shortExact).homology_exact₂ n
  have hm : HomologicalComplex.homologyMap
      ((coefficientChains S).map (2 • 𝟙 IntModule)) n =
      2 • 𝟙 (S.homology IntModule n : ModuleCat.{0} ℤ) := by
    change (coefficientHomology S n).map (2 • 𝟙 IntModule) = _
    rw [Functor.map_nsmul, (coefficientHomology S n).map_id]
    rfl
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp h a ha
    change (HomologicalComplex.homologyMap
      ((coefficientChains S).map (2 • 𝟙 IntModule)) n).hom b = a at hb
    rw [hm] at hb
    refine ⟨b, ?_⟩
    have hh := hb.symm
    simp only [two_smul, ModuleCat.hom_add, LinearMap.add_apply] at hh
    change a = b + b at hh
    exact hh
  · rintro ⟨b, rfl⟩
    have hz := congrArg (fun f => f.hom b)
      ((coefficientSequence.map (coefficientChains S)).map
        (HomologicalComplex.homologyFunctor _ _ n)).zero
    change (HomologicalComplex.homologyMap
      ((coefficientChains S).map (2 • 𝟙 IntModule)) n ≫ reductionHomology S n).hom b = 0 at hz
    rw [hm] at hz
    simp only [two_smul, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_add, LinearMap.add_apply] at hz
    change (reductionHomology S n).hom (b + b) = 0 at hz
    exact hz

end Coefficients
end

section
namespace CoverCriterion

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.even_of_no_modTwo_character, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/EvenHomologyAlgebra.lean:12-26, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, EvenHomologyAlgebra.lean.
/-- An abelian group with no character to `Z/2` is divisible by two. No finite
generation hypothesis is needed: its quotient by doubles is a vector space over `Z/2`. -/
theorem even_of_no_modTwo_character {A : Type*} [AddCommGroup A]
    (hA : ∀ f : A →+ ZMod 2, f = 0) (a : A) : Even a := by
  let H : AddSubgroup A := (nsmulAddMonoidHom (α := A) 2).range
  let : Module (ZMod 2) (A ⧸ H) :=
    QuotientAddGroup.zmodModule (fun b : A => ⟨b, rfl⟩)
  have hz : QuotientAddGroup.mk' H a = 0 := by
    by_contra ha
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) ha
    have he := congrArg (fun f : A →+ ZMod 2 => f a)
      (hA (φ.toAddMonoidHom.comp (QuotientAddGroup.mk' H)))
    exact hφ he
  obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff a).mp hz
  exact ⟨b, by simpa only [nsmulAddMonoidHom_apply, two_nsmul] using hb.symm⟩

end CoverCriterion
end

section
namespace IntegralHomology
open Mathoverflow1973
open scoped ContinuousMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_marked_surface_top_homology.integralHomology, obligation o048, Submission/Obl/hs_marked_surface_top_homology/FirstHomology.lean:27-28, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.HomologyTheory.FirstHurewicz3
--     `LeanPool.HopfProblem.HomologyTheory.FirstHurewicz3`.
abbrev integralHomology (X : Type) [TopologicalSpace X] (n : ℕ) :=
  SingularMayerVietoris.SingularHomology X n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_marked_surface_top_homology.hurewiczClass, obligation o048, Submission/Obl/hs_marked_surface_top_homology/FirstHomology.lean:34-36, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.HomologyTheory.FirstHurewicz3
--     `LeanPool.HopfProblem.HomologyTheory.FirstHurewicz3`.
/-- The homology class of an element of the fundamental group. -/
def hurewiczClass (x : X) (v : FundamentalGroup X x) : integralHomology X 1 :=
  TerminalHurewicz.hurewiczFunction x v

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_marked_surface_top_homology.hurewiczClass_surjective, obligation o048, Submission/Obl/hs_marked_surface_top_homology/FirstHomology.lean:65-69, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.HomologyTheory.FirstHurewicz3
--     `LeanPool.HopfProblem.HomologyTheory.FirstHurewicz3`.
theorem hurewiczClass_surjective [PathConnectedSpace X] (x : X) :
    Function.Surjective (hurewiczClass x) := by
  intro z
  obtain ⟨p, hp⟩ := TerminalHurewicz.loopHomologyClass_surjective x z
  exact ⟨FundamentalGroup.fromPath (.mk p), hp⟩

end IntegralHomology
end

section
namespace CoverCriterion
open IntegralHomology
open Mathoverflow1973

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.character_trivial_of_first_homology_even, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/HomologyCharacterEquivalence.lean:17-39, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, HomologyCharacterEquivalence.lean.
/-- Divisibility of integral first homology by two eliminates every mod-two
character, via the accepted first Hurewicz equivalence. -/
theorem character_trivial_of_first_homology_even
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (hX : ∀ a : integralHomology X 1, Even a)
    (φ : FundamentalGroup X x →* Multiplicative (ZMod 2)) : φ = 1 := by
  let E := TerminalHurewicz.firstHurewiczEquiv x
  let F : Additive (Group.Abelianization (FundamentalGroup X x)) →+ ZMod 2 :=
    (Group.Abelianization.lift φ).toAdditiveLeft
  apply MonoidHom.ext
  intro g
  have hE : hurewiczClass x g = E (Additive.ofMul (Group.Abelianization.of g)) := rfl
  have he := Even.map E.symm.toLinearMap (hX (hurewiczClass x g))
  change Even (E.symm (hurewiczClass x g)) at he
  rw [hE, LinearEquiv.symm_apply_apply] at he
  have hval : Even (Multiplicative.toAdd (φ g)) := by
    have hf := Even.map F he
    change Even (Multiplicative.toAdd (Group.Abelianization.lift φ (Group.Abelianization.of g))) at hf
    simpa only [Group.Abelianization.lift_apply_of] using hf
  obtain ⟨b, hb⟩ := hval
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd (φ g) = 0
  rw [hb, CharTwo.add_self_eq_zero]

end CoverCriterion
end

section
namespace CoverCriterion
open CategoryTheory
open Mathoverflow1973
open Coefficients
open IntegralHomology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.reductionHomology_surjective_of_two_injective, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/ModTwoHomology.lean:22-46, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, ModTwoHomology.lean.
/-- If the preceding integral homology has no two-torsion, coefficient
reduction onto mod-two homology is surjective. -/
theorem reductionHomology_surjective_of_two_injective
    (S : SSet.{0}) (n m : ℕ) (hn : m + 1 = n)
    (hm : Function.Injective (fun a : (S.homology IntModule m : ModuleCat.{0} ℤ) => a + a)) :
    Function.Surjective (reductionHomology S n).hom := by
  let hS := coefficientChains_shortExact S coefficientSequence coefficientSequence_shortExact
  have hrel : (ComplexShape.down ℕ).Rel n m := by simpa using hn
  have hf : HomologicalComplex.homologyMap
      ((coefficientChains S).map (2 • 𝟙 IntModule)) m =
      2 • 𝟙 (S.homology IntModule m : ModuleCat.{0} ℤ) := by
    change (coefficientHomology S m).map (2 • 𝟙 IntModule) = _
    rw [Functor.map_nsmul, (coefficientHomology S m).map_id]
    rfl
  intro a
  apply (ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₃ n m hrel) a
  apply hm
  have hz := congrArg (fun f => f.hom a) (hS.δ_comp n m hrel)
  change (HomologicalComplex.homologyMap
    ((coefficientChains S).map (2 • 𝟙 IntModule)) m).hom
      ((hS.δ n m hrel).hom a) = 0 at hz
  rw [hf] at hz
  simp only [two_smul, ModuleCat.hom_add, LinearMap.add_apply] at hz
  change (hS.δ n m hrel).hom a + (hS.δ n m hrel).hom a = 0 at hz
  simpa only [add_zero] using hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.first_homology_even_of_modTwo_subsingleton, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/ModTwoHomology.lean:77-83, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, ModTwoHomology.lean.
/-- Vanishing reduced-coefficient homology forces every integral class to be even. -/
theorem first_homology_even_of_modTwo_subsingleton
    (X : Type) [TopologicalSpace X]
    [Subsingleton ((TopCat.toSSet.obj (TopCat.of X)).homology ModTwo 1 : ModuleCat.{0} ℤ)]
    (a : integralHomology X 1) : Even a :=
  (reductionHomology_eq_zero_iff (TopCat.toSSet.obj (TopCat.of X)) 1 a).mp
    (Subsingleton.elim _ _)

end CoverCriterion
end

section
namespace LoopHomology
open IntegralHomology Mathoverflow1973
variable {X : Type} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.hurewiczClass_one, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/Hurewicz.lean:18-19, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, FirstHomologyTools.lean,
--     commit 0e0cf6b, shared by the 2026-10-14 23:45 post.
theorem hurewiczClass_one (x : X) : hurewiczClass x 1 = 0 := by
  exact congrArg Multiplicative.toAdd (TerminalHurewicz.hurewiczPi1 x).map_one

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.hurewiczClass_mul, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/Hurewicz.lean:21-23, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, FirstHomologyTools.lean,
--     commit 0e0cf6b, shared by the 2026-10-14 23:45 post.
theorem hurewiczClass_mul (x : X) (a b : FundamentalGroup X x) :
    hurewiczClass x (a * b) = hurewiczClass x a + hurewiczClass x b := by
  exact congrArg Multiplicative.toAdd ((TerminalHurewicz.hurewiczPi1 x).map_mul a b)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.hurewiczHom, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/Hurewicz.lean:25-30, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, FirstHomologyTools.lean,
--     commit 0e0cf6b, shared by the 2026-10-14 23:45 post.
/-- First Hurewicz as a homomorphism to the multiplicative copy of H1. -/
noncomputable def hurewiczHom (x : X) :
    FundamentalGroup X x →* Multiplicative (integralHomology X 1) where
  toFun a := Multiplicative.ofAdd (hurewiczClass x a)
  map_one' := congrArg Multiplicative.ofAdd (hurewiczClass_one x)
  map_mul' a b := congrArg Multiplicative.ofAdd (hurewiczClass_mul x a b)

end LoopHomology
end

section
namespace CoverCriterion
open IntegralHomology
open LoopHomology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.first_homology_even_of_characters, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/FirstHomologyParity.lean:16-27, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, FirstHomologyParity.lean.
/-- With no mod-two fundamental-group characters, every integral first-homology
class is even. This uses the accepted first Hurewicz surjectivity theorem. -/
theorem first_homology_even_of_characters
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (hX : ∀ φ : FundamentalGroup X x →* Multiplicative (ZMod 2), φ = 1)
    (a : integralHomology X 1) : Even a := by
  apply even_of_no_modTwo_character _ a
  intro ℓ
  ext b
  obtain ⟨g, rfl⟩ := hurewiczClass_surjective x b
  exact congrArg (fun φ : FundamentalGroup X x →* Multiplicative (ZMod 2) =>
    Multiplicative.toAdd (φ g)) (hX (ℓ.toMultiplicative.comp (hurewiczHom x)))

end CoverCriterion
end

namespace CoverCriterion
open Mathoverflow1973 IntegralHomology Coefficients

/-- For a path-connected space the integral zeroth homology is infinite
cyclic. Thus every class in mod-two first homology is an integral reduction. -/
theorem homology_zero_of_even (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (h : ∀ a : integralHomology X 1, Even a) :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of X)).homology ModTwo 1 : ModuleCat.{0} ℤ) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := PeriodTorusHigherHomology.connectedHomologyZeroEquiv X
  have inj : Function.Injective (fun x : (S.homology IntModule 0 : ModuleCat.{0} ℤ) => x + x) := by
    intro x y hxy
    apply e.injective
    have eq := congrArg e hxy
    simp only [map_add] at eq
    omega
  have surj := reductionHomology_surjective_of_two_injective S 1 0 rfl inj
  have vanish (a : (S.homology ModTwo 1 : ModuleCat.{0} ℤ)) : a = 0 := by
    obtain ⟨b, rfl⟩ := surj a
    exact (reductionHomology_eq_zero_iff S 1 b).mpr (h b)
  exact ⟨fun a b => (vanish a).trans (vanish b).symm⟩

end CoverCriterion

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology
end
