import Submission.Obl.hs304_locally_finite_cover_rational_homology.Topology
import Submission.Obl.hs304_locally_finite_cover_rational_homology.QuotientChains
import Submission.Obl.hs304_locally_finite_cover_rational_homology.RepHomology
import Submission.Obl.hs304_locally_finite_cover_rational_homology.CoinvariantExactness

namespace Submission.Obl.hs304_locally_finite_cover_rational_homology

open CategoryTheory
noncomputable section

variable {C W : TopCat.{0}} (p : C(W, C))

lemma deck_homology_action
    (hhom : ∀ g : deck (p : W → C),
      ((g : W ≃ₜ W) : C(W, W)).Homotopic (ContinuousMap.id W)) (q : ℕ)
    (g : deck (p : W → C)) :
    ShortComplex.homologyMap (((deckComplex p).sc q).mapNatTrans (forgetAction g)) = 𝟙 _ := by
  change HomologicalComplex.homologyMap (chainFunctor.map (deckMap p g)) q = 𝟙 _
  obtain ⟨H⟩ := hhom g
  have h : HomologicalComplex.homologyMap (chainFunctor.map (deckMap p g)) q =
      HomologicalComplex.homologyMap (chainFunctor.map (𝟙 W)) q :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (show TopCat.Homotopy (deckMap p g) (𝟙 W) from H) (ModuleCat.of ℚ ℚ) q
  rw [chainFunctor.map_id, HomologicalComplex.homologyMap_id] at h
  exact h

/-- Rational homology comparison for a locally finite covering with homotopically
trivial deck transformations. The CW hypothesis supplies local path connectedness. -/
theorem covering_homology (C W : TopCat.{0}) [PathConnectedSpace C] [T2Space C]
    [Topology.CWComplex (Set.univ : Set C)] [SimplyConnectedSpace W]
    (p : C(W, C)) (cov : IsCoveringMap p) (hs : Function.Surjective p)
    (hfinite : ∀ s : Finset (deck (p : W → C)),
      Finite (Subgroup.closure (↑s : Set (deck (p : W → C)))))
    (hhom : ∀ g : deck (p : W → C),
      ((g : W ≃ₜ W) : C(W, W)).Homotopic (ContinuousMap.id W)) (q : ℕ) :
    Function.Bijective ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom p)).hom) := by
  classical
  letI := cw_locallyPathConnected C
  letI := localHomeomorph_locallyPathConnected cov.isLocalHomeomorph
  have hfg : ∀ H : Subgroup (deck (p : W → C)), H.FG → Finite H := by
    intro H hH
    obtain ⟨s, hs, hsfin⟩ := H.fg_iff.mp hH
    simpa only [hsfin.coe_toFinset, hs] using hfinite hsfin.toFinset
  letI := CoinvariantExactness.preservesHomology.{0, 0} hfg
  haveI : IsIso (HomologicalComplex.homologyMap (quotientMap p) q) :=
    coinvariants_homology_isIso ((deckComplex p).sc q) (deck_homology_action p hhom q)
  haveI := quotientToBase_isIso p cov hs
  haveI : IsIso (HomologicalComplex.homologyMap (chainFunctor.map (TopCat.ofHom p)) q) := by
    rw [← quotientMap_comp_quotientToBase p cov hs, HomologicalComplex.homologyMap_comp]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective
    (HomologicalComplex.homologyMap (chainFunctor.map (TopCat.ofHom p)) q)).mp inferInstance

end
end Submission.Obl.hs304_locally_finite_cover_rational_homology
