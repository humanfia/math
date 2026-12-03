import Submission.Obl.hs304_localization_cone_pullback.GeometricMean
import Submission.Obl.hs304_localization_cone_pullback.NilpotentComparison
import Submission.Obl.hs304_localization_cone_pullback.UnimodularDiagram
import Submission.Obl.hs304_contractible_open_witt_surjectivity.NilpotentCorrection

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

universe v u

variable {K : Type u} [Category.{v} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K]
  [Linear ℚ K]

/-- A bilinear comparison with nilpotent transpose error identifies the
prescribed cone with an actual neutral completion on the outer cone object. -/
theorem unimodular_lagrangian_of_bilinear (D : Duality K) (hD : D.IsExact)
    (B : D.Form) {X L : K} (a : B.obj ⟶ L)
    (A : (neighborDuality D hD).Form) (s : X ⟶ D.obj X)
    (c : D.obj X ⟶ A.obj) (e : A.obj ⟶ X⟦(1 : ℤ)⟧)
    (hS : Triangle.mk s c e ∈ distTriang K)
    (hA : A.pairing.hom ≫ (neighborDuality D hD).map c =
      e ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧')
    (i : L ⟶ A.obj) (p : A.obj ⟶ (neighborDuality D hD).obj L)
    (hT : Triangle.mk i p ((D.map a ≫ B.pairing.inv ≫ a)⟦(1 : ℤ)⟧') ∈ distTriang K)
    (b : A.obj ≅ (neighborDuality D hD).obj A.obj)
    (hc : c ≫ b.hom = c ≫ A.pairing.hom)
    (hi : i ≫ b.hom = ((neighborDuality D hD).eta L).hom ≫
      (neighborDuality D hD).map p)
    (ht : IsNilpotent (End.of
      ((((neighborDuality D hD).eta A.obj).hom ≫
        (neighborDuality D hD).map b.hom - b.hom) ≫ b.inv))) :
    ∃ Λ : A.Lagrangian, Λ.obj = L := by
  let E := neighborDuality D hD
  let κ := (D.map a ≫ B.pairing.inv ≫ a)⟦(1 : ℤ)⟧'
  obtain ⟨bN, hN, hNi⟩ := exists_native_symmetric_completion E (neighborDuality_exact D hD)
    i p κ hT (unimodular_connecting_selfdual D hD B a i p)
  have hNw : Triangle.mk i (bN.hom ≫ E.map i) κ ∈ distTriang K := by
    rw [hNi]
    exact hT
  have hNleft : i ≫ bN.hom = (E.eta L).hom ≫ E.map p := by
    have h := (parentDuality E).transpose_left_square i p bN.hom hNi
    have hN' : bN.hom = (parentDuality E).transpose bN.hom := hN
    rw [← hN'] at h
    exact h
  have hAw : Triangle.mk c (A.pairing.hom ≫ E.map c)
      (-((coneLagrangianArrow D s)⟦(1 : ℤ)⟧')) ∈ distTriang K := by
    rw [hA]
    exact coneLagrangianTriangle_distinguished D s c e hS
  have hnA := nilpotent_symmetrized_comparison E A.pairing b A.symmetric
    c _ hAw hc ht
  have hnN := nilpotent_symmetrized_comparison E bN b hN i κ hNw
    (hi.trans hNleft.symm) ht
  letI : (parentDuality E).functor.Additive := E.additive
  haveI : IsIso ((parentDuality E).symmetrize b.hom) :=
    Submission.Obl.hs304_contractible_open_witt_surjectivity.isIso_symmetrize_of_nilpotent
      (parentDuality E) b ht
  let q : A.obj ≅ E.obj A.obj := asIso ((parentDuality E).symmetrize b.hom)
  have hq : q.hom = (E.eta A.obj).hom ≫ E.map q.hom :=
    (parentDuality E).symmetrize_symmetric b.hom
  have hnA' : IsNilpotent (End.of ((q.hom - A.pairing.hom) ≫ A.pairing.inv)) := by
    simpa [q, Submission.Lib.HS304CategoricalForms.Duality.symmetrize,
      Submission.Lib.HS304CategoricalForms.Duality.transpose, Preadditive.sub_comp,
      parentDuality, End.of] using hnA
  have hnN' : IsNilpotent (End.of ((q.hom - bN.hom) ≫ bN.inv)) := by
    simpa [q, Submission.Lib.HS304CategoricalForms.Duality.symmetrize,
      Submission.Lib.HS304CategoricalForms.Duality.transpose, Preadditive.sub_comp,
      parentDuality, End.of] using hnN
  let ΛN : (⟨A.obj, bN, hN⟩ : E.Form).Lagrangian := {
    obj := L
    inclusion := i
    connecting := κ
    distinguished := hNw
    selfdual := unimodular_connecting_selfdual D hD B a i _ }
  obtain ⟨ΛQ, hΛQ⟩ := exists_lagrangian_of_nilpotent_pairing_difference E bN q hN hq hnN' ΛN
  obtain ⟨eqA⟩ := isometry_of_nilpotent_pairing_difference E A.pairing q A.symmetric hq hnA'
  exact ⟨Submission.Lib.HS304SignatureAlgebra.lagrangianOfIsometry eqA ΛQ, hΛQ⟩

end Submission.Obl.hs304_localization_cone_pullback
