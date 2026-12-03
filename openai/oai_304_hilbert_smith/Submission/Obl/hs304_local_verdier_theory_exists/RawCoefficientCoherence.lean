import Submission.Obl.hs304_local_verdier_theory_exists.ActualCoefficientCoherence
import Submission.Obl.hs304_local_verdier_theory_exists.BidualityPresentation
import Submission.Obl.hs304_local_verdier_theory_exists.BidualityFunctorCalculus

/-! The original geometric laws for the exact raw sheafification presentation
used in the bounded derived weak duality. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite Topology
open Geometric
noncomputable section
variable {K : Type} [Field K]

/-- The identity needs no new comparison when changing the presentation. -/
theorem rawCoefficientIdentityPresentation (X : TopCat.{0}) [T2Space X]
    [LocallyCompactSpace X] (F : FlasqueSheaf K X) :
    (BidualityFunctor.id (rawFlasqueCompactBiduality (K := K) (X := X))).comparison.hom.app (op F) =
      (𝟭 (FlasqueSheaf K X)).map (rawFlasqueCompactDualIso.app (op F)).hom ≫
        ((BidualityFunctor.id (flasqueCompactBiduality (K := K) (X := X))).compare F).hom ≫
        (rawFlasqueCompactDualIso.app (op F)).inv := by
  simp [BidualityFunctor.id, BidualityFunctor.compare]
  change 𝟙 _ = (rawFlasqueCompactDualIso.app (op F)).hom ≫ 𝟙 _ ≫
    (rawFlasqueCompactDualIso.app (op F)).inv
  rw [Category.id_comp, Iso.hom_inv_id]

variable {X Y Z : TopCat.{0}} [T2Space X] [T2Space Y] [T2Space Z]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] [LocallyCompactSpace Z]

/-- Proper identity retains its literal ordinary identity natural isomorphism. -/
def rawCoefficientProperIdentity (h : IsProperMap (𝟙 X)) :
    BidualityFunctor.IdentityComparison (rawCoefficientProperBidualityFunctor (K := K) (𝟙 X) h) := by
  let a := (coefficientProperIdentity (K := K) h).compatible
  refine BidualityFunctor.IdentityComparison.ofCompatible { iso := a.iso, coherent := ?_ }
  exact a.coherent_of_presentation
    (D := (flasqueCompactBiduality (K := K) (X := X))) (E := (flasqueCompactBiduality (K := K) (X := X)))
    (D' := (rawFlasqueCompactBiduality (K := K) (X := X))) (E' := (rawFlasqueCompactBiduality (K := K) (X := X)))
    (rawFlasqueCompactDualIso (K := K) (X := X)) (coefficientRawEvaluationComparison (K := K) X)
    (rawFlasqueCompactDualIso (K := K) (X := X)) (coefficientRawEvaluationComparison (K := K) X)
    (rawCoefficientProperBidualityFunctor (K := K) (𝟙 X) h).comparison
    (BidualityFunctor.id (rawFlasqueCompactBiduality (K := K) (X := X))).comparison
    (rawCoefficientProper_compare_hom (𝟙 X) h) (rawCoefficientIdentityPresentation X)

/-- The prescribed sectionwise open identity is preserved as well. -/
def rawCoefficientOpenIdentity (h : IsOpenEmbedding (𝟙 X)) :
    BidualityFunctor.IdentityComparison (rawCoefficientOpenBidualityFunctor (K := K) (𝟙 X) h) := by
  let a := (coefficientOpenIdentity (K := K) h).compatible
  refine BidualityFunctor.IdentityComparison.ofCompatible { iso := a.iso, coherent := ?_ }
  exact a.coherent_of_presentation
    (D := (flasqueCompactBiduality (K := K) (X := X))) (E := (flasqueCompactBiduality (K := K) (X := X)))
    (D' := (rawFlasqueCompactBiduality (K := K) (X := X))) (E' := (rawFlasqueCompactBiduality (K := K) (X := X)))
    (rawFlasqueCompactDualIso (K := K) (X := X)) (coefficientRawEvaluationComparison (K := K) X)
    (rawFlasqueCompactDualIso (K := K) (X := X)) (coefficientRawEvaluationComparison (K := K) X)
    (rawCoefficientOpenBidualityFunctor (K := K) (𝟙 X) h).comparison
    (BidualityFunctor.id (rawFlasqueCompactBiduality (K := K) (X := X))).comparison
    (rawCoefficientOpen_compare_hom (𝟙 X) h) (rawCoefficientIdentityPresentation X)

/-- The literal ordinary proper composition iso remains compatible for raw duality. -/
def rawCoefficientProperComposition (q : X ⟶ Y) (r : Y ⟶ Z)
    (hq : IsProperMap q) (hr : IsProperMap r) (hqr : IsProperMap (q ≫ r)) :
    BidualityFunctor.CompatibleIso
      ((rawCoefficientProperBidualityFunctor (K := K) q hq).comp
        (rawCoefficientProperBidualityFunctor r hr))
      (rawCoefficientProperBidualityFunctor (q ≫ r) hqr) where
  iso := (coefficientProperComposition (K := K) q r hq hr hqr).iso
  coherent := (coefficientProperComposition (K := K) q r hq hr hqr).coherent_of_presentation
    (D := (flasqueCompactBiduality (K := K) (X := X))) (E := (flasqueCompactBiduality (K := K) (X := Z)))
    (D' := (rawFlasqueCompactBiduality (K := K) (X := X))) (E' := (rawFlasqueCompactBiduality (K := K) (X := Z)))
    (rawFlasqueCompactDualIso (K := K) (X := X)) (coefficientRawEvaluationComparison (K := K) X)
    (rawFlasqueCompactDualIso (K := K) (X := Z)) (coefficientRawEvaluationComparison (K := K) Z)
    ((rawCoefficientProperBidualityFunctor (K := K) q hq).comp (rawCoefficientProperBidualityFunctor r hr)).comparison
    (rawCoefficientProperBidualityFunctor (K := K) (q ≫ r) hqr).comparison
    (by
      intro F
      exact BidualityFunctor.reexpress_comp_compare_hom
        (D := (flasqueCompactBiduality (K := K) (X := X))) (E := (flasqueCompactBiduality (K := K) (X := Y))) (T := (flasqueCompactBiduality (K := K) (X := Z)))
        (D' := (rawFlasqueCompactBiduality (K := K) (X := X))) (E' := (rawFlasqueCompactBiduality (K := K) (X := Y))) (T' := (rawFlasqueCompactBiduality (K := K) (X := Z)))
        (rawFlasqueCompactDualIso (K := K) (X := X)) (coefficientRawEvaluationComparison (K := K) X)
        (rawFlasqueCompactDualIso (K := K) (X := Y)) (coefficientRawEvaluationComparison (K := K) Y)
        (rawFlasqueCompactDualIso (K := K) (X := Z)) (coefficientRawEvaluationComparison (K := K) Z)
        (coefficientProperBidualityFunctor q hq) (coefficientProperBidualityFunctor r hr) F)
    (rawCoefficientProper_compare_hom (q ≫ r) hqr)

/-- The prescribed open composition iso likewise remains compatible. -/
def rawCoefficientOpenComposition (i : X ⟶ Y) (k : Z ⟶ X)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hik : IsOpenEmbedding (k ≫ i)) :
    BidualityFunctor.CompatibleIso
      ((rawCoefficientOpenBidualityFunctor (K := K) i hi).comp
        (rawCoefficientOpenBidualityFunctor k hk))
      (rawCoefficientOpenBidualityFunctor (k ≫ i) hik) where
  iso := (coefficientOpenComposition (K := K) i k hi hk hik).iso
  coherent := (coefficientOpenComposition (K := K) i k hi hk hik).coherent_of_presentation
    (D := (flasqueCompactBiduality (K := K) (X := Y))) (E := (flasqueCompactBiduality (K := K) (X := Z)))
    (D' := (rawFlasqueCompactBiduality (K := K) (X := Y))) (E' := (rawFlasqueCompactBiduality (K := K) (X := Z)))
    (rawFlasqueCompactDualIso (K := K) (X := Y)) (coefficientRawEvaluationComparison (K := K) Y)
    (rawFlasqueCompactDualIso (K := K) (X := Z)) (coefficientRawEvaluationComparison (K := K) Z)
    ((rawCoefficientOpenBidualityFunctor (K := K) i hi).comp (rawCoefficientOpenBidualityFunctor k hk)).comparison
    (rawCoefficientOpenBidualityFunctor (K := K) (k ≫ i) hik).comparison
    (by
      intro F
      exact BidualityFunctor.reexpress_comp_compare_hom
        (D := (flasqueCompactBiduality (K := K) (X := Y))) (E := (flasqueCompactBiduality (K := K) (X := X))) (T := (flasqueCompactBiduality (K := K) (X := Z)))
        (D' := (rawFlasqueCompactBiduality (K := K) (X := Y))) (E' := (rawFlasqueCompactBiduality (K := K) (X := X))) (T' := (rawFlasqueCompactBiduality (K := K) (X := Z)))
        (rawFlasqueCompactDualIso (K := K) (X := Y)) (coefficientRawEvaluationComparison (K := K) Y)
        (rawFlasqueCompactDualIso (K := K) (X := X)) (coefficientRawEvaluationComparison (K := K) X)
        (rawFlasqueCompactDualIso (K := K) (X := Z)) (coefficientRawEvaluationComparison (K := K) Z)
        (coefficientOpenBidualityFunctor i hi) (coefficientOpenBidualityFunctor k hk) F)
    (rawCoefficientOpen_compare_hom (k ≫ i) hik)

/-- Base change uses the identical sectionwise ordinary natural isomorphism
and preserves the actual raw evaluation and comparison. -/
def rawCoefficientOpenProperBaseChange {X' Y' : TopCat.{0}}
    [T2Space X'] [T2Space Y'] [LocallyCompactSpace X'] [LocallyCompactSpace Y']
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k) :
    BidualityFunctor.CompatibleIso
      ((rawCoefficientProperBidualityFunctor (K := K) f hf).comp
        (rawCoefficientOpenBidualityFunctor k hk))
      ((rawCoefficientOpenBidualityFunctor i hi).comp
        (rawCoefficientProperBidualityFunctor g hg)) where
  iso := (coefficientOpenProperBaseChange (K := K) f g i k hf hg hi hk sq).iso
  coherent := (coefficientOpenProperBaseChange (K := K) f g i k hf hg hi hk sq).coherent_of_presentation
    (D := (flasqueCompactBiduality (K := K) (X := X))) (E := (flasqueCompactBiduality (K := K) (X := Y')))
    (D' := (rawFlasqueCompactBiduality (K := K) (X := X))) (E' := (rawFlasqueCompactBiduality (K := K) (X := Y')))
    (rawFlasqueCompactDualIso (K := K) (X := X)) (coefficientRawEvaluationComparison (K := K) X)
    (rawFlasqueCompactDualIso (K := K) (X := Y')) (coefficientRawEvaluationComparison (K := K) Y')
    ((rawCoefficientProperBidualityFunctor (K := K) f hf).comp (rawCoefficientOpenBidualityFunctor k hk)).comparison
    ((rawCoefficientOpenBidualityFunctor (K := K) i hi).comp (rawCoefficientProperBidualityFunctor g hg)).comparison
    (by
      intro F
      exact BidualityFunctor.reexpress_comp_compare_hom
        (D := (flasqueCompactBiduality (K := K) (X := X))) (E := (flasqueCompactBiduality (K := K) (X := Y))) (T := (flasqueCompactBiduality (K := K) (X := Y')))
        (D' := (rawFlasqueCompactBiduality (K := K) (X := X))) (E' := (rawFlasqueCompactBiduality (K := K) (X := Y))) (T' := (rawFlasqueCompactBiduality (K := K) (X := Y')))
        (rawFlasqueCompactDualIso (K := K) (X := X)) (coefficientRawEvaluationComparison (K := K) X)
        (rawFlasqueCompactDualIso (K := K) (X := Y)) (coefficientRawEvaluationComparison (K := K) Y)
        (rawFlasqueCompactDualIso (K := K) (X := Y')) (coefficientRawEvaluationComparison (K := K) Y')
        (coefficientProperBidualityFunctor f hf) (coefficientOpenBidualityFunctor k hk) F)
    (by
      intro F
      exact BidualityFunctor.reexpress_comp_compare_hom
        (D := (flasqueCompactBiduality (K := K) (X := X))) (E := (flasqueCompactBiduality (K := K) (X := X'))) (T := (flasqueCompactBiduality (K := K) (X := Y')))
        (D' := (rawFlasqueCompactBiduality (K := K) (X := X))) (E' := (rawFlasqueCompactBiduality (K := K) (X := X'))) (T' := (rawFlasqueCompactBiduality (K := K) (X := Y')))
        (rawFlasqueCompactDualIso (K := K) (X := X)) (coefficientRawEvaluationComparison (K := K) X)
        (rawFlasqueCompactDualIso (K := K) (X := X')) (coefficientRawEvaluationComparison (K := K) X')
        (rawFlasqueCompactDualIso (K := K) (X := Y')) (coefficientRawEvaluationComparison (K := K) Y')
        (coefficientOpenBidualityFunctor i hi) (coefficientProperBidualityFunctor g hg) F)

end
end Submission.Obl.hs304_local_verdier_theory_exists
