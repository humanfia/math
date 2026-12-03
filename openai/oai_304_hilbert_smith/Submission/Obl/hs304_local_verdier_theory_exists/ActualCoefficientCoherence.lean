import Submission.Obl.hs304_local_verdier_theory_exists.ActualProperOpenComparison
import Submission.Obl.hs304_local_verdier_theory_exists.ComparisonInverseSquare

/-! The specified sectionwise identity, composition and base-change isomorphisms
preserve the actual compact-cutoff pairings on flabby coefficients. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite Topology
open Geometric
attribute [local instance] Geometric.openProperDualFlasque
  Geometric.openProperRestrictionFlasque Geometric.openProperOpenPushFlasque
  Geometric.openProperPushOpenFlasque Geometric.openCompositeFlasque
noncomputable section

variable {K : Type} [Field K]
local instance coefficientCoherenceFlasque (Z : TopCat.{0}) (F : FlasqueSheaf K Z) :
    TopCat.Sheaf.IsFlasque F.obj := F.property

variable {X Y Z : TopCat.{0}} [T2Space X] [T2Space Y] [T2Space Z]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] [LocallyCompactSpace Z]

/-- Ordinary proper direct image has its literal identity identification. -/
def coefficientProperIdentity (h : IsProperMap (𝟙 X)) :
    BidualityFunctor.IdentityComparison (coefficientProperBidualityFunctor (K := K) (𝟙 X) h) := by
  apply BidualityFunctor.IdentityComparison.ofCompatible
  refine BidualityFunctor.CompatibleIso.ofInverseSquare (Iso.refl _) ?_
  intro F
  have hc : (coefficientProperComparison (K := K) (𝟙 X) h).inv.app (op F) = 𝟙 _ := by
    apply (flasqueSheaves K X).ι.map_injective
    rw [coefficientProperComparison_inv, CategoryTheory.Functor.map_id]
    exact compactDualSheafProperIso_id F.obj h
  simp [BidualityFunctor.id, BidualityFunctor.compare, coefficientProperBidualityFunctor,
    BidualityFunctor.ofEvaluationPullback,
    Submission.Lib.HS304CategoricalForms.Biduality.map,
    CategoryTheory.Functor.map_id]
  change (flasqueCompactBiduality (K := K) (X := X)).functor.map (𝟙 (op F)) ≫
    (coefficientProperComparison (𝟙 X) h).inv.app (op F) = 𝟙 _
  rw [(flasqueCompactBiduality (K := K) (X := X)).functor.map_id, Category.id_comp]
  exact hc

/-- The actual ordinary proper composition identification preserves pairings. -/
def coefficientProperComposition (q : X ⟶ Y) (r : Y ⟶ Z)
    (hq : IsProperMap q) (hr : IsProperMap r) (hqr : IsProperMap (q ≫ r)) :
    BidualityFunctor.CompatibleIso
      ((coefficientProperBidualityFunctor (K := K) q hq).comp
        (coefficientProperBidualityFunctor r hr))
      (coefficientProperBidualityFunctor (q ≫ r) hqr) := by
  refine BidualityFunctor.CompatibleIso.ofInverseSquare (Iso.refl _) ?_
  intro F
  have hc : (coefficientProperComparison r hr).inv.app (op ((flasquePushforward q).obj F)) ≫
      (flasquePushforward r).map ((coefficientProperComparison q hq).inv.app (op F)) =
        (coefficientProperComparison (q ≫ r) hqr).inv.app (op F) := by
    apply (flasqueSheaves K Z).ι.map_injective
    rw [Functor.map_comp, coefficientProperComparison_inv, coefficientProperComparison_inv]
    change (compactDualSheafProperIso _ r hr).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat K) r).map
        ((flasqueSheaves K Y).ι.map ((coefficientProperComparison q hq).inv.app (op F))) = _
    rw [coefficientProperComparison_inv]
    exact (compactDualSheafProperIso_comp F.obj q r hq hr hqr).symm
  simp [BidualityFunctor.comp, BidualityFunctor.compare,
    coefficientProperBidualityFunctor, BidualityFunctor.ofEvaluationPullback,
    Submission.Lib.HS304CategoricalForms.Biduality.map,
    CategoryTheory.Functor.map_id]
  change (flasqueCompactBiduality (K := K) (X := Z)).functor.map
      (𝟙 (op ((flasquePushforward (q ≫ r)).obj F))) ≫
    (coefficientProperComparison r hr).inv.app (op ((flasquePushforward q).obj F)) ≫
    (flasquePushforward r).map ((coefficientProperComparison q hq).inv.app (op F)) = _
  rw [(flasqueCompactBiduality (K := K) (X := Z)).functor.map_id, Category.id_comp]
  exact hc

/-- The same sectionwise open identity, lifted through the full flabby inclusion. -/
def flasqueOpenIdIso (h : IsOpenEmbedding (𝟙 X)) :
    flasqueOpenRestriction (K := K) (𝟙 X) h ≅ 𝟭 (FlasqueSheaf K X) :=
  NatIso.ofComponents (fun F => ObjectProperty.isoMk _
    ((openRestrictionSheafIdIso (R := K) h).app F.obj)) (by
      intro F G a
      apply ObjectProperty.hom_ext
      exact (openRestrictionSheafIdIso (R := K) h).hom.naturality a.hom)

/-- The prescribed ordinary open composition identification. -/
def flasqueOpenCompIso (i : X ⟶ Y) (k : Z ⟶ X)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hik : IsOpenEmbedding (k ≫ i)) :
    flasqueOpenRestriction (K := K) i hi ⋙ flasqueOpenRestriction k hk ≅
      flasqueOpenRestriction (k ≫ i) hik :=
  NatIso.ofComponents (fun F => ObjectProperty.isoMk _
    ((openRestrictionSheafCompIso (R := K) i k hi hk hik).app F.obj)) (by
      intro F G a
      apply ObjectProperty.hom_ext
      exact (openRestrictionSheafCompIso (R := K) i k hi hk hik).hom.naturality a.hom)

/-- The prescribed ordinary proper/open base-change isomorphism. -/
def flasqueOpenProperIso {X' Y' : TopCat.{0}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k) :
    flasquePushforward (K := K) f ⋙ flasqueOpenRestriction k hk ≅
      flasqueOpenRestriction i hi ⋙ flasquePushforward g :=
  NatIso.ofComponents (fun F => ObjectProperty.isoMk _
    ((Submission.Lib.HS304TestTopology.pushforwardOpenSquareIso K f g i k hi hk sq).app
      F.obj)) (by
        intro F G a
        apply ObjectProperty.hom_ext
        exact (Submission.Lib.HS304TestTopology.pushforwardOpenSquareIso K f g i k hi hk sq).hom.naturality a.hom)

/-- The actual open composition square, before any derived or reflexive restriction. -/
def coefficientOpenComposition (i : X ⟶ Y) (k : Z ⟶ X)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hik : IsOpenEmbedding (k ≫ i)) :
    BidualityFunctor.CompatibleIso
      ((coefficientOpenBidualityFunctor (K := K) i hi).comp
        (coefficientOpenBidualityFunctor k hk))
      (coefficientOpenBidualityFunctor (k ≫ i) hik) := by
  refine BidualityFunctor.CompatibleIso.ofInverseSquare
    (flasqueOpenCompIso i k hi hk hik) ?_
  intro F
  have hc : (flasqueCompactBiduality (K := K) (X := Z)).map
        ((flasqueOpenCompIso i k hi hk hik).hom.app F) ≫
      (coefficientOpenComparison k hk).inv.app (op ((flasqueOpenRestriction i hi).obj F)) ≫
      (flasqueOpenRestriction k hk).map ((coefficientOpenComparison i hi).inv.app (op F)) ≫
      (flasqueOpenCompIso i k hi hk hik).hom.app
        ((flasqueCompactBiduality (K := K) (X := Y)).obj F) =
      (coefficientOpenComparison (k ≫ i) hik).inv.app (op F) := by
    apply ObjectProperty.hom_ext
    change compactDualSheafMap ((openRestrictionSheafCompIso i k hi hk hik).hom.app F.obj) ≫
      (flasqueSheaves K Z).ι.map
        ((coefficientOpenComparison k hk).inv.app (op ((flasqueOpenRestriction i hi).obj F))) ≫
      (hk.sheafPullback (ModuleCat K)).map
        ((flasqueSheaves K X).ι.map ((coefficientOpenComparison i hi).inv.app (op F))) ≫
      (openRestrictionSheafCompIso i k hi hk hik).hom.app (compactDualSheaf F.obj) =
      (flasqueSheaves K Z).ι.map ((coefficientOpenComparison (k ≫ i) hik).inv.app (op F))
    rw [coefficientOpenComparison_inv, coefficientOpenComparison_inv,
      coefficientOpenComparison_inv]
    exact compactDualSheafOpenRestrictionIso_comp i k hi hk hik F.obj
  simpa [BidualityFunctor.comp, BidualityFunctor.compare, coefficientOpenBidualityFunctor,
    BidualityFunctor.ofEvaluationPullback, Category.assoc] using hc

/-- The prescribed open identity also preserves the same pairing. -/
def coefficientOpenIdentity (h : IsOpenEmbedding (𝟙 X)) :
    BidualityFunctor.IdentityComparison (coefficientOpenBidualityFunctor (K := K) (𝟙 X) h) := by
  apply BidualityFunctor.IdentityComparison.ofCompatible
  refine BidualityFunctor.CompatibleIso.ofInverseSquare (flasqueOpenIdIso h) ?_
  intro F
  let D := flasqueCompactBiduality (K := K) (X := X)
  let e := flasqueOpenIdIso (K := K) h
  have hd : (coefficientOpenComparison (𝟙 X) h).inv.app (op F) ≫
      e.hom.app (D.obj F) ≫ D.map (e.hom.app F) = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change (flasqueSheaves K X).ι.map
      ((coefficientOpenComparison (𝟙 X) h).inv.app (op F)) ≫
      (openRestrictionSheafIdIso h).hom.app (compactDualSheaf F.obj) ≫
      compactDualSheafMap ((openRestrictionSheafIdIso h).hom.app F.obj) = 𝟙 _
    rw [coefficientOpenComparison_inv]
    exact compactDualSheafOpenRestrictionIso_id h F.obj
  have hc : D.map (e.hom.app F) ≫
      (coefficientOpenComparison (𝟙 X) h).inv.app (op F) ≫
      e.hom.app (D.obj F) = 𝟙 _ := by
    apply (cancel_mono (D.map (e.hom.app F))).mp
    simp only [Category.assoc, hd, Category.comp_id, Category.id_comp]
    exact Category.comp_id _
  simpa [BidualityFunctor.id, BidualityFunctor.compare, coefficientOpenBidualityFunctor,
    BidualityFunctor.ofEvaluationPullback, D, e] using hc

/-- Actual proper/open base change preserves the specified cutoff pairings. -/
def coefficientOpenProperBaseChange {X' Y' : TopCat.{0}}
    [T2Space X'] [T2Space Y'] [LocallyCompactSpace X'] [LocallyCompactSpace Y']
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k) :
    BidualityFunctor.CompatibleIso
      ((coefficientProperBidualityFunctor (K := K) f hf).comp
        (coefficientOpenBidualityFunctor k hk))
      ((coefficientOpenBidualityFunctor i hi).comp
        (coefficientProperBidualityFunctor g hg)) := by
  refine BidualityFunctor.CompatibleIso.ofInverseSquare
    (flasqueOpenProperIso f g i k hi hk sq) ?_
  intro F
  have hc : (flasqueCompactBiduality (K := K) (X := Y')).map
      ((flasqueOpenProperIso f g i k hi hk sq).hom.app F) ≫
      (coefficientOpenComparison k hk).inv.app (op ((flasquePushforward f).obj F)) ≫
      (flasqueOpenRestriction k hk).map ((coefficientProperComparison f hf).inv.app (op F)) ≫
      (flasqueOpenProperIso f g i k hi hk sq).hom.app
        ((flasqueCompactBiduality (K := K) (X := X)).obj F) =
      (coefficientProperComparison g hg).inv.app (op ((flasqueOpenRestriction i hi).obj F)) ≫
      (flasquePushforward g).map ((coefficientOpenComparison i hi).inv.app (op F)) := by
    apply ObjectProperty.hom_ext
    change compactDualSheafMap
      ((Submission.Lib.HS304TestTopology.pushforwardOpenSquareIso K f g i k hi hk sq).hom.app F.obj) ≫
      (flasqueSheaves K Y').ι.map
        ((coefficientOpenComparison k hk).inv.app (op ((flasquePushforward f).obj F))) ≫
      (hk.sheafPullback (ModuleCat K)).map
        ((flasqueSheaves K Y).ι.map ((coefficientProperComparison f hf).inv.app (op F))) ≫
      (Submission.Lib.HS304TestTopology.pushforwardOpenSquareIso K f g i k hi hk sq).hom.app
        (compactDualSheaf F.obj) =
      (flasqueSheaves K Y').ι.map
        ((coefficientProperComparison g hg).inv.app (op ((flasqueOpenRestriction i hi).obj F))) ≫
      (TopCat.Sheaf.pushforward (ModuleCat K) g).map
        ((flasqueSheaves K X').ι.map ((coefficientOpenComparison i hi).inv.app (op F)))
    rw [coefficientOpenComparison_inv, coefficientProperComparison_inv,
      coefficientProperComparison_inv, coefficientOpenComparison_inv]
    exact compactDualSheaf_openProperBaseChange f g i k hf hg hi hk sq F.obj
  simpa [BidualityFunctor.comp, BidualityFunctor.compare,
    coefficientOpenBidualityFunctor, coefficientProperBidualityFunctor,
    BidualityFunctor.ofEvaluationPullback, Category.assoc] using hc

end
end Submission.Obl.hs304_local_verdier_theory_exists
