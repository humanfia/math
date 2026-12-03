import Mathlib
import ChallengeDeps

/-!
The exterior powers of order zero and one need no rational homology
calculation: their normalized complexes are a constant line and the
original Dold--Kan complex, respectively.
-/

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology

namespace Submission.Obl.hs304_odd_rational_doldkan_high_homology

lemma constant_normalized_X_zero (V : ModuleCat.{0} ℚ) (q : ℕ) :
    IsZero (((normalizedMooreComplex (ModuleCat.{0} ℚ)).obj
      ((Functor.const SimplexCategoryᵒᵖ).obj V)).X (q+1)) := by
  change IsZero (AlgebraicTopology.NormalizedMooreComplex.objX
    ((Functor.const SimplexCategoryᵒᵖ).obj V) (q+1) : ModuleCat.{0} ℚ)
  let S := AlgebraicTopology.NormalizedMooreComplex.objX
    ((Functor.const SimplexCategoryᵒᵖ).obj V) (q+1)
  have hS : S ≤ kernelSubobject (𝟙 V) := by
    dsimp [S, AlgebraicTopology.NormalizedMooreComplex.objX_add_one]
    exact Finset.inf_le (Finset.mem_univ (0 : Fin (q+1)))
  exact IsZero.of_mono (Subobject.ofLE _ _ hS)
    ((isZero_kernel_of_mono (𝟙 V)).of_iso (kernelSubobjectIso (𝟙 V)))


lemma exterior_zero_homology (A : SimplicialObject (ModuleCat.{0} ℚ))
    (q : ℕ) (hq : 0 < q) :
    Subsingleton (((normalizedMooreComplex (ModuleCat.{0} ℚ)).obj
      (A ⋙ ModuleCat.exteriorPower.functor ℚ 0)).homology q) := by
  let e := (normalizedMooreComplex (ModuleCat.{0} ℚ)).mapIso
    (Functor.isoWhiskerLeft A (ModuleCat.exteriorPower.natIso₀ ℚ))
  let h := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
    (ComplexShape.down ℕ) q).mapIso e
  have hz : IsZero (((normalizedMooreComplex (ModuleCat.{0} ℚ)).obj
      ((Functor.const SimplexCategoryᵒᵖ).obj (ModuleCat.of ℚ ℚ))).X q) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact constant_normalized_X_zero _ _
  have : Subsingleton (((normalizedMooreComplex (ModuleCat.{0} ℚ)).obj
      ((Functor.const SimplexCategoryᵒᵖ).obj (ModuleCat.of ℚ ℚ))).homology q) :=
    ModuleCat.subsingleton_of_isZero (HomologicalComplex.ExactAt.isZero_homology
      (HomologicalComplex.ExactAt.of_isZero hz))
  refine ⟨fun x y => h.toLinearEquiv.injective ?_⟩
  exact this.elim _ _

lemma exterior_one_homology (n q : ℕ) (hqn : q ≠ n) :
    Subsingleton (((normalizedMooreComplex (ModuleCat.{0} ℚ)).obj
      (CategoryTheory.Abelian.DoldKan.Γ.obj
        ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).obj
          (ModuleCat.of ℚ ℚ)) ⋙ ModuleCat.exteriorPower.functor ℚ 1)).homology q) := by
  let K := (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).obj
    (ModuleCat.of ℚ ℚ)
  let A := CategoryTheory.Abelian.DoldKan.Γ.obj K
  let e₁ : A ⋙ ModuleCat.exteriorPower.functor ℚ 1 ≅ A :=
    Functor.isoWhiskerLeft A (ModuleCat.exteriorPower.natIso₁ ℚ) ≪≫ Functor.rightUnitor A
  let e₂ : (normalizedMooreComplex (ModuleCat.{0} ℚ)).obj A ≅ K :=
    (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{0} ℚ)).counitIso.app K
  let e := (normalizedMooreComplex (ModuleCat.{0} ℚ)).mapIso e₁ ≪≫ e₂
  let h := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
    (ComplexShape.down ℕ) q).mapIso e
  have : Subsingleton (K.homology q) :=
    ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_homology
      (ComplexShape.down ℕ) n (ModuleCat.of ℚ ℚ) q hqn)
  refine ⟨fun x y => h.toLinearEquiv.injective ?_⟩
  exact this.elim _ _

end Submission.Obl.hs304_odd_rational_doldkan_high_homology
