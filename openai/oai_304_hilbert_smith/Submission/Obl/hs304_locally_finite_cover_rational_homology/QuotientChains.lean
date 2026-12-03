import Submission.Obl.hs304_locally_finite_cover_rational_homology.Chains
import Submission.Obl.hs304_locally_finite_cover_rational_homology.CoveringCoinvariants
import Submission.Obl.hs304_locally_finite_cover_rational_homology.SimplexConditions

namespace Submission.Obl.hs304_locally_finite_cover_rational_homology

open CategoryTheory CategoryTheory.Limits Representation
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {C W : TopCat.{0}} (p : C(W, C))

def chainPermutationEquiv (n : ℕ) :
    (chainRepresentation p n).Equiv
      (PermutationCoinvariants.permutation ℚ (deck (p : W → C)) (simplex W n)) :=
  Representation.Equiv.mk (chainFreeEquiv W n) fun g =>
    chainFreeEquiv_natural (deckMap p g) n

abbrev quotientComplex : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ((Rep.coinvariantsFunctor ℚ (deck (p : W → C))).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (deckComplex p)

/-- The canonical quotient map from singular chains to deck coinvariants. -/
def quotientMap : chainFunctor.obj W ⟶ quotientComplex p where
  f n := (Rep.coinvariantsMk ℚ (deck (p : W → C))).app ((deckComplex p).X n)
  comm' i j hij := (Rep.coinvariantsMk ℚ (deck (p : W → C))).naturality
    ((deckComplex p).d i j)

variable [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
  (cov : IsCoveringMap p) (hs : Function.Surjective p)

/-- The coinvariant singular chains upstairs identify with singular chains downstairs. -/
def quotientDegreeIso (n : ℕ) : (quotientComplex p).X n ≅ (chainFunctor.obj C).X n := by
  letI := CoveringCoinvariants.simplex_contractible (Fin (n + 1))
  letI := CoveringCoinvariants.simplex_locallyPathConnected (Fin (n + 1))
  exact (Rep.coinvariantsFunctor ℚ (deck (p : W → C))).mapIso
      (Rep.mkIso (chainPermutationEquiv p n)) ≪≫
    (CoveringCoinvariants.mapsEquivalence p cov hs ℚ).toModuleIso ≪≫
    (chainFreeEquiv C n).toModuleIso.symm

@[simp] lemma quotientDegreeIso_generator (n : ℕ) (σ : simplex W n) (r : ℚ) :
    (quotientDegreeIso p cov hs n).hom
      (Coinvariants.mk (chainRepresentation p n) (generator W n σ r)) =
        generator C n (p.comp σ) r := by
  letI := CoveringCoinvariants.simplex_contractible (Fin (n + 1))
  letI := CoveringCoinvariants.simplex_locallyPathConnected (Fin (n + 1))
  change (chainFreeEquiv C n).symm
    (CoveringCoinvariants.mapsEquivalence p cov hs ℚ
      (Coinvariants.map _ _ (chainPermutationEquiv p n).toIntertwiningMap
        (Coinvariants.mk _ (generator W n σ r)))) = _
  rw [Coinvariants.map_mk]
  change (chainFreeEquiv C n).symm
    (CoveringCoinvariants.mapsEquivalence p cov hs ℚ
      (Coinvariants.mk _ (chainFreeEquiv W n (generator W n σ r)))) = _
  simp

@[reassoc (attr := simp)] lemma quotientDegreeIso_mk (n : ℕ) :
    (quotientMap p).f n ≫ (quotientDegreeIso p cov hs n).hom =
      (chainFunctor.map (TopCat.ofHom p)).f n := by
  apply ModuleCat.hom_ext
  apply generator_ext
  intro σ r
  change (quotientDegreeIso p cov hs n).hom
    (Coinvariants.mk (chainRepresentation p n) (generator W n σ r)) = _
  rw [quotientDegreeIso_generator, chainMap_generator]
  rfl

/-- The identification of quotient chains respects the differential. -/
def quotientToBase : quotientComplex p ⟶ chainFunctor.obj C where
  f n := (quotientDegreeIso p cov hs n).hom
  comm' i j hij := by
    haveI : Epi ((quotientMap p).f i) := by
      change Epi ((Rep.coinvariantsMk ℚ (deck (p : W → C))).app ((deckComplex p).X i))
      infer_instance
    apply (cancel_epi ((quotientMap p).f i)).mp
    simp only [← Category.assoc, quotientDegreeIso_mk]
    rw [(quotientMap p).comm i j, Category.assoc, quotientDegreeIso_mk]
    exact (chainFunctor.map (TopCat.ofHom p)).comm i j

lemma quotientToBase_isIso : IsIso (quotientToBase p cov hs) := by
  letI (n : ℕ) : IsIso ((quotientToBase p cov hs).f n) := by
    change IsIso (quotientDegreeIso p cov hs n).hom
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

lemma quotientMap_comp_quotientToBase :
    quotientMap p ≫ quotientToBase p cov hs = chainFunctor.map (TopCat.ofHom p) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact quotientDegreeIso_mk p cov hs n

end
end Submission.Obl.hs304_locally_finite_cover_rational_homology
