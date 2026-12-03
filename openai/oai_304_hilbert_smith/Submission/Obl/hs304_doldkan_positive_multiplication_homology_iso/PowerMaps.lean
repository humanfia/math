import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.ForwardDifferences
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.ReducedModel
import Mathlib.Algebra.Homology.Additive

open CategoryTheory
open scoped BigOperators

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso

noncomputable abbrev rationalHomology (q : ℕ) :
    SimplicialObject AddCommGrpCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{0} (Type 0)).obj
    (forget AddCommGrpCat.{0}) ⋙ SSet.homologyFunctor (ModuleCat.of ℚ ℚ) q

noncomputable abbrev homologyPower (A : SimplicialObject AddCommGrpCat.{0})
    (q k : ℕ) : Module.End ℚ ((rationalHomology q).obj A) :=
  ((rationalHomology q).map (k • 𝟙 A)).hom

lemma homologyPower_one (A : SimplicialObject AddCommGrpCat.{0}) (q : ℕ) :
    homologyPower A q 1 = 1 := by
  change ((rationalHomology q).map (1 • 𝟙 A)).hom = 1
  rw [one_smul, (rationalHomology q).map_id A]
  rfl

lemma homologyPower_mul (A : SimplicialObject AddCommGrpCat.{0}) (q a b : ℕ) :
    homologyPower A q (a * b) = homologyPower A q a * homologyPower A q b := by
  have h : (b • 𝟙 A) ≫ (a • 𝟙 A) = (a * b) • 𝟙 A := by
    simp [smul_smul]
  dsimp only [homologyPower]
  rw [← h, Functor.map_comp]
  rfl

/-- The only remaining homological input can be stated as vanishing alternating
finite differences of the multiplication operations. -/
theorem power_isIso_of_vanishing_differences
    (A : SimplicialObject AddCommGrpCat.{0}) (q d : ℕ)
    (hdiff : ∀ r, d < r →
      ∑ i ∈ Finset.range (r + 1),
        ((-1 : ℤ) ^ (r - i) * r.choose i) • homologyPower A q i = 0)
    {m : ℕ} (hm : 0 < m) :
    IsIso ((rationalHomology q).map (m • 𝟙 A)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact bijective_of_vanishing_power_differences (homologyPower A q)
    (homologyPower_one A q) (homologyPower_mul A q) d hdiff hm

/-- Additivity of the Dold-Kan model transports the power-map reduction directly
to the coefficient morphism appearing in the frozen obligation. -/
theorem integralPower_isIso_of_vanishing_differences
    (n q d : ℕ)
    (hdiff : ∀ r, d < r →
      ∑ i ∈ Finset.range (r + 1),
        ((-1 : ℤ) ^ (r - i) * r.choose i) • homologyPower (integralModel n) q i = 0)
    {m : ℕ} (hm : 0 < m) :
    IsIso (((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n ⋙
      CategoryTheory.Abelian.DoldKan.Γ) ⋙ rationalHomology q).map
        (m • 𝟙 (AddCommGrpCat.of ℤ))) := by
  change IsIso ((rationalHomology q).map
    ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n ⋙
      CategoryTheory.Abelian.DoldKan.Γ).map (m • 𝟙 (AddCommGrpCat.of ℤ))))
  letI : (CategoryTheory.Abelian.DoldKan.Γ :
      ChainComplex AddCommGrpCat.{0} ℕ ⥤ SimplicialObject AddCommGrpCat.{0}).Additive :=
    by
      change (CategoryTheory.Abelian.DoldKan.equivalence.inverse :
        ChainComplex AddCommGrpCat.{0} ℕ ⥤ SimplicialObject AddCommGrpCat.{0}).Additive
      exact Functor.additive_of_preserves_binary_products _
  rw [Functor.map_nsmul,
    (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n ⋙
      CategoryTheory.Abelian.DoldKan.Γ).map_id]
  exact power_isIso_of_vanishing_differences (integralModel n) q d hdiff hm

end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
