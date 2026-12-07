import Mathlib

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace Submission.Obl.hs304_doldkan_bar_delooping_comparison

/-- The rational complex with one copy of the coefficient field in degree n. -/
abbrev rationalSingle (n : ℕ) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).obj
    (ModuleCat.of ℚ ℚ)

/-- The rational Dold--Kan model in degree n. -/
abbrev rationalModel (n : ℕ) : SimplicialObject (ModuleCat.{0} ℚ) :=
  CategoryTheory.Abelian.DoldKan.Γ.obj (rationalSingle n)

/-- The Dold--Kan counit computes normalized homology of the model. -/
def rationalModelHomologyIso (n q : ℕ) :
    ((normalizedMooreComplex (ModuleCat ℚ)).obj (rationalModel n)).homology q ≅
      (rationalSingle n).homology q :=
  (HomologicalComplex.homologyFunctor _ _ q).mapIso
    ((CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat ℚ)).counitIso.app
      (rationalSingle n))

/-- Shifting both the single complex and its homology degree preserves the
homology object. -/
def rationalSingleHomologySuccIso (n k : ℕ) :
    (rationalSingle n).homology k ≅ (rationalSingle (n + 1)).homology (k + 1) := by
  by_cases h : k = n
  · subst k
    exact HomologicalComplex.singleObjHomologySelfIso _ _ _ ≪≫
      (HomologicalComplex.singleObjHomologySelfIso _ _ _).symm
  · exact (HomologicalComplex.isZero_single_obj_homology _ _ _ _ h).iso
      (HomologicalComplex.isZero_single_obj_homology _ _ _ _ (by omega))

/-- The normalized homology of consecutive Dold--Kan models is shifted by one. -/
def rationalModelHomologySuccEquiv (n k : ℕ) :
    ((normalizedMooreComplex (ModuleCat ℚ)).obj (rationalModel n)).homology k ≃ₗ[ℚ]
      ((normalizedMooreComplex (ModuleCat ℚ)).obj (rationalModel (n + 1))).homology
        (k + 1) :=
  ((rationalModelHomologyIso n k) ≪≫ rationalSingleHomologySuccIso n k ≪≫
    (rationalModelHomologyIso (n + 1) (k + 1)).symm).toLinearEquiv

lemma rationalModelHomologyZero_subsingleton (n : ℕ) :
    Subsingleton (((normalizedMooreComplex (ModuleCat ℚ)).obj
      (rationalModel (n + 1))).homology 0) := by
  have h : IsZero ((rationalSingle (n + 1)).homology 0) :=
    HomologicalComplex.isZero_single_obj_homology _ _ _ _ (by omega)
  exact ModuleCat.subsingleton_of_isZero
    (h.of_iso (rationalModelHomologyIso (n + 1) 0))

/-- A rational simplicial delooping with the expected normalized homology has
the same graded normalized homology as the next Dold--Kan model. -/
def rationalModelDeloopingMooreEquiv (n : ℕ)
    (B : SimplicialObject (ModuleCat.{0} ℚ))
    (h₀ : Subsingleton (((normalizedMooreComplex (ModuleCat ℚ)).obj B).homology 0))
    (h : ∀ k : ℕ, Nonempty
      (((normalizedMooreComplex (ModuleCat ℚ)).obj B).homology (k + 1) ≃ₗ[ℚ]
        ((normalizedMooreComplex (ModuleCat ℚ)).obj (rationalModel n)).homology k))
    (q : ℕ) :
    ((normalizedMooreComplex (ModuleCat ℚ)).obj (rationalModel (n + 1))).homology q ≃ₗ[ℚ]
      ((normalizedMooreComplex (ModuleCat ℚ)).obj B).homology q := by
  cases q with
  | zero =>
    have := rationalModelHomologyZero_subsingleton n
    exact LinearEquiv.ofSubsingleton _ _
  | succ k =>
    exact (rationalModelHomologySuccEquiv n k).symm.trans (h k).some.symm

end Submission.Obl.hs304_doldkan_bar_delooping_comparison
