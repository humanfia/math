import Submission.Obl.hs304_rational_additive_bar_natural_formality.TensorHomology
import Submission.Obl.hs304_rational_additive_bar_natural_formality.NerveProducts
import Submission.Obl.hs304_rational_additive_bar_natural_formality.ProductChains

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

namespace Submission.Obl.hs304_rational_additive_bar_natural_formality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

abbrev rationalChainsFunctor : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)

abbrev rationalChains (X : SSet.{0}) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  rationalChainsFunctor.obj X

abbrev rationalNerveChains (V : Type) [AddCommGroup V] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  rationalChains (nerve (SingleObj (Multiplicative V)))

/-- Rational linear coordinates do not change additive-nerve homology. -/
def rationalNerveHomologyCongr {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (e : V ≃ₗ[ℚ] W) (q : ℕ) :
    (rationalNerveChains V).homology q ≃ₗ[ℚ] (rationalNerveChains W).homology q :=
  ((HomologicalComplex.homologyFunctor _ _ q).mapIso
    (rationalChainsFunctor.mapIso (singleObjNerveIso e.toAddEquiv.toMultiplicative))).toLinearEquiv

/-- Replace the second chain factor by a quasi-isomorphic complex. -/
def productFormalFactorHomologyEquiv (X Y : SSet.{0})
    (L : ChainComplex (ModuleCat.{0} ℚ) ℕ) (f : rationalChains Y ⟶ L) [QuasiIso f]
    (q : ℕ) :
    (rationalChains (X ⊗ Y)).homology q ≃ₗ[ℚ]
      (rationalChains X ⊗ L).homology q := by
  haveI := tensor_quasiIso_right (rationalChains X) f
  exact (ProductChains.productHomologyEquiv X Y q).trans
    (asIso (HomologicalComplex.homologyMap (𝟙 (rationalChains X) ⊗ₘ f) q)).toLinearEquiv

/-- Product homology is finite when the formal factor and the first factor
are finite on the relevant diagonal. -/
lemma productFormalFactorHomology_finite (X Y : SSet.{0})
    (L : ChainComplex (ModuleCat.{0} ℚ) ℕ) (f : rationalChains Y ⟶ L) [QuasiIso f]
    (hL : ∀ i j, L.d i j = 0) (q : ℕ)
    [∀ p : Fin (q + 1), Module.Finite ℚ ((rationalChains X).homology (q - p.val))]
    [∀ p : Fin (q + 1), Module.Finite ℚ (L.X p.val)] :
    Module.Finite ℚ ((rationalChains (X ⊗ Y)).homology q) := by
  have := tensorZeroHomology_finite (rationalChains X) L hL q
  exact Module.Finite.equiv (productFormalFactorHomologyEquiv X Y L f q).symm

/-- The product of factors with binomial homology dimensions has the binomial
dimensions for the sum of their ranks. -/
lemma productFormalFactorHomology_choose (X Y : SSet.{0})
    (L : ChainComplex (ModuleCat.{0} ℚ) ℕ) (f : rationalChains Y ⟶ L) [QuasiIso f]
    (hL : ∀ i j, L.d i j = 0) (r s q : ℕ)
    [∀ p : Fin (q + 1), Module.Finite ℚ ((rationalChains X).homology (q - p.val))]
    [∀ p : Fin (q + 1), Module.Finite ℚ (L.X p.val)]
    (hX : ∀ n, Module.finrank ℚ ((rationalChains X).homology n) = r.choose n)
    (hLrank : ∀ n, Module.finrank ℚ (L.X n) = s.choose n) :
    Module.finrank ℚ ((rationalChains (X ⊗ Y)).homology q) = (r + s).choose q := by
  rw [(productFormalFactorHomologyEquiv X Y L f q).finrank_eq]
  exact tensorZeroHomology_choose (rationalChains X) L hL r s q hX hLrank

end Submission.Obl.hs304_rational_additive_bar_natural_formality
