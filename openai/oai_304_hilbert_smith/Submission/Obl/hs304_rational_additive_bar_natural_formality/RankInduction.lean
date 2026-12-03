import Submission.Obl.hs304_rational_additive_bar_natural_formality.FiniteRank

/-! The product and simplex comparisons are imported from gate-accepted o159. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Simplicial

noncomputable section

namespace Submission.Obl.hs304_rational_additive_bar_natural_formality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Rational chains of a standard simplex contract onto the coefficient field. -/
def rationalSimplexContraction (n : ℕ) :
    HomotopyEquiv (rationalChains Δ[n])
      ((ChainComplex.single₀ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)) :=
  Submission.Obl.hs304_rational_bisimplicial_diagonal_total.TensorModels.simplexContraction ℚ n

/-- The additive nerve of a zero vector space has the homology of a point. -/
def trivialRationalNerveHomologyIso (V : Type) [AddCommGroup V] [Subsingleton V]
    (q : ℕ) :
    (rationalNerveChains V).homology q ≅
      (((ChainComplex.single₀ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).homology q) :=
  (HomologicalComplex.homologyFunctor _ _ q).mapIso
    (rationalChainsFunctor.mapIso (trivialNerveIsoSimplex (Multiplicative V))) ≪≫
      (rationalSimplexContraction 0).toHomologyIso q

/-- Finiteness and binomial dimensions are invariant under a simplicial isomorphism. -/
def HasBinomialHomology (X : SSet.{0}) (d : ℕ) : Prop :=
  ∀ q, Module.Finite ℚ ((rationalChains X).homology q) ∧
    Module.finrank ℚ ((rationalChains X).homology q) = d.choose q

lemma hasBinomialHomology_of_iso {X Y : SSet.{0}} (e : X ≅ Y) (d : ℕ)
    (h : HasBinomialHomology X d) : HasBinomialHomology Y d := by
  intro q
  let E : (rationalChains X).homology q ≃ₗ[ℚ] (rationalChains Y).homology q :=
    ((HomologicalComplex.homologyFunctor _ _ q).mapIso
    (rationalChainsFunctor.mapIso e)).toLinearEquiv
  let : Module.Finite ℚ ((rationalChains X).homology q) := (h q).1
  exact ⟨Module.Finite.equiv E, E.finrank_eq.symm.trans (h q).2⟩

/-- The rank-zero base case. -/
lemma trivialRationalNerve_binomial (V : Type) [AddCommGroup V] [Subsingleton V] :
    HasBinomialHomology (nerve (SingleObj (Multiplicative V))) 0 := by
  intro q
  cases q with
  | zero =>
    let E := (trivialRationalNerveHomologyIso V 0 ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0
        (ModuleCat.of ℚ ℚ)).toLinearEquiv
    refine ⟨Module.Finite.equiv E.symm, ?_⟩
    rw [E.finrank_eq]
    simp
  | succ q =>
    have hz := HomologicalComplex.isZero_single_obj_homology
      (ComplexShape.down ℕ) 0 (ModuleCat.of ℚ ℚ) (q + 1) (by omega)
    let hs : Subsingleton ((rationalNerveChains V).homology (q + 1)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (hz.of_iso (trivialRationalNerveHomologyIso V (q + 1)))
    exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩

/-- A formal factor with binomial term dimensions adds its rank. -/
lemma hasBinomialHomology_product (X Y : SSet.{0})
    (L : ChainComplex (ModuleCat.{0} ℚ) ℕ) (f : rationalChains Y ⟶ L) [QuasiIso f]
    (hL : ∀ i j, L.d i j = 0) [∀ n, Module.Finite ℚ (L.X n)]
    (r s : ℕ) (hX : HasBinomialHomology X r)
    (hLrank : ∀ n, Module.finrank ℚ (L.X n) = s.choose n) :
    HasBinomialHomology (X ⊗ Y) (r + s) := by
  intro q
  have : ∀ p : Fin (q + 1), Module.Finite ℚ ((rationalChains X).homology (q - p.val)) :=
    fun p => (hX (q - p.val)).1
  exact ⟨productFormalFactorHomology_finite X Y L f hL q,
    productFormalFactorHomology_choose X Y L f hL r s q (fun n => (hX n).2) hLrank⟩

/-- Once rational line chains have a zero-differential model of rank one,
finite products of lines have the exterior binomial dimensions. -/
theorem finiteRankHomology_of_line_formality
    (L : ChainComplex (ModuleCat.{0} ℚ) ℕ) (f : rationalNerveChains ℚ ⟶ L) [QuasiIso f]
    (hL : ∀ i j, L.d i j = 0) [∀ n, Module.Finite ℚ (L.X n)]
    (hLrank : ∀ n, Module.finrank ℚ (L.X n) = (1 : ℕ).choose n) :
    ∀ d, HasBinomialHomology (nerve (SingleObj (Multiplicative (Fin d → ℚ)))) d := by
  intro d
  induction d with
  | zero => exact trivialRationalNerve_binomial (Fin 0 → ℚ)
  | succ d ih =>
    let V := Fin d → ℚ
    let e : (Fin (d + 1) → ℚ) ≃ₗ[ℚ] V × ℚ :=
      (Fin.consLinearEquiv ℚ (fun _ : Fin (d + 1) => ℚ)).symm.trans
        (LinearEquiv.prodComm ℚ ℚ V)
    let E := singleObjNerveIso e.toAddEquiv.toMultiplicative ≪≫
      additiveNerveProdIso V ℚ
    exact hasBinomialHomology_of_iso E.symm (d + 1)
      (hasBinomialHomology_product _ _ L f hL d 1 ih hLrank)

end Submission.Obl.hs304_rational_additive_bar_natural_formality
