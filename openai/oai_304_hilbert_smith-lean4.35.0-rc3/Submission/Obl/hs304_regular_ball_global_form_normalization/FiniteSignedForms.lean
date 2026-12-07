import Submission.Obl.hs304_regular_ball_global_form_normalization.FiniteModels
import Submission.Obl.hs304_regular_ball_global_form_normalization.CoefficientFrames
import Submission.Lib.HS304FiniteCoefficientForms.FiniteReflection
import Submission.Lib.HS304FiniteCoefficientForms.FiniteLine
import Submission.Obl.hs304_regular_ball_middle_duality.ConstantFull
import Submission.Lib.HS304MiddleDuality.CoefficientStalks

/-! Actual signed normal forms of finite constant local pairings. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304FiniteConstantForms
open Submission.Lib.HS304FiniteCoefficientForms
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

local instance finiteSignedDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance finiteSignedLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))

local instance finiteSignedConstantsAdditive : (M.finiteConstants U).Additive :=
  finiteConstants_additive M U

/-- The coefficient comparison transports mixed Gram entries as well as
self-pairings, with no fullness hypothesis. -/
theorem finiteConstantForm_pairing_cross (V : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V))
    (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op)
    (f g : realLine ⟶ V) :
    (M.finiteConstants U).map f ≫ (finiteConstantForm M U V b hb).pairing.hom ≫
        (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map ((M.finiteConstants U).map g) =
      (M.finiteConstants U).map (f ≫ b.hom ≫ finiteVectorDual.map g.op) ≫
        ((M.finiteDualComparison U).app (op realLine)).hom := by
  let F := M.finiteConstants U
  let D := M.duality (TestSpace.euclideanOpen (2 * j + 3) U)
  let a := M.finiteDualComparison U
  have hn : F.map (finiteVectorDual.map g.op) ≫ (a.app (op realLine)).hom =
      (a.app (op V)).hom ≫ D.map (F.map g) := a.hom.naturality g.op
  change F.map f ≫ (F.map b.hom ≫ (a.app (op V)).hom) ≫ D.map (F.map g) = _
  simp only [Functor.map_comp, Category.assoc]
  rw [hn]

/-- Every explicit finite symmetric coefficient form has an actual signed
line-model isometry in the supplied local sheaf category. -/
theorem finiteConstantForm_isometry_signed_model (V : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V))
    (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op)
    (Z : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U))) (hZ : IsZero Z) :
    ∃ s : Fin (Module.finrank ℝ V) → Bool,
      Nonempty ((finiteConstantForm M U V b hb).Isometry
        ((signedSumModel Z (Module.finrank ℝ V) s).form _ (localPositiveLine M U).toForm)) := by
  classical
  obtain ⟨w, hw, e, he⟩ := coefficientPairing_diagonal_coordinates V b hb
  let s : Fin (Module.finrank ℝ V) → Bool := fun i => decide (w i = -1)
  have hs (i : Fin (Module.finrank ℝ V)) : w i = if s i then (-1 : ℝ) else 1 := by
    by_cases hi : w i = -1
    · simp [s, hi]
    · have hi' : w i = 1 := (hw i).resolve_left hi
      simpa [s, hi] using hi'
  have hcoord (x y : V) : b.hom.hom.hom x y =
      ∑ i, (if s i then (-1 : ℝ) else 1) * e x i * e y i := by
    rw [he x y]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs i]
  let P := (localPositiveLine M U).toForm
  let F := M.finiteConstants U
  let G := (coefficientFrame V e).map F
  refine ⟨s, ⟨isometryOfSignedLineFrame P (finiteConstantForm M U V b hb) Z hZ s G ?_⟩⟩
  intro i k
  change F.map ((coefficientFrame V e).inclusion i) ≫
      (finiteConstantForm M U V b hb).pairing.hom ≫
      (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
        (F.map ((coefficientFrame V e).inclusion k)) =
    if i = k then (signedLine P (s i)).pairing.hom else 0
  rw [finiteConstantForm_pairing_cross,
    coefficientFrame_gram V b e s hcoord i k]
  by_cases hik : i = k
  · subst k
    cases hsi : s i <;>
      simp [hsi, P, signedLine, F, localPositiveLine, finiteConstantForm,
        Functor.map_neg, Preadditive.neg_comp, LocalLineForm.toForm, Form.neg]
  · simp [hik, F]

/-- Reflection through fully faithful finite constants turns the signed
coefficient normal form into a normal form for any actual finite local form. -/
theorem form_on_finite_constant_isometry_signed_model
    [(M.finiteConstants U).Full] [(M.finiteConstants U).Faithful]
    (A : (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form)
    (V : FGModuleCat.{0} ℝ) (e : (M.finiteConstants U).obj V ≅ A.obj)
    (Z : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U))) (hZ : IsZero Z) :
    ∃ s : Fin (Module.finrank ℝ V) → Bool,
      Nonempty (A.Isometry
        ((signedSumModel Z (Module.finrank ℝ V) s).form _ (localPositiveLine M U).toForm)) := by
  obtain ⟨b, hb, ⟨eA⟩⟩ := finiteConstantForm_reflect M U A V e
  obtain ⟨s, ⟨eB⟩⟩ := finiteConstantForm_isometry_signed_model M U V b hb Z hZ
  exact ⟨s, ⟨Form.Isometry.trans (Form.Isometry.symm eA) eB⟩⟩

/-- On an actual nonempty connected chart, the required finite-constant
fullness and faithfulness follow from the accepted coefficient comparisons. -/
theorem form_on_finite_constant_signed_model_of_connected [PreconnectedSpace U] (x₀ : U)
    (A : (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form)
    (V : FGModuleCat.{0} ℝ) (e : (M.finiteConstants U).obj V ≅ A.obj)
    (Z : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U))) (hZ : IsZero Z) :
    ∃ s : Fin (Module.finrank ℝ V) → Bool,
      Nonempty (A.Isometry
        ((signedSumModel Z (Module.finrank ℝ V) s).form _ (localPositiveLine M U).toForm)) := by
  letI : (M.finiteConstants U).Full := by
    constructor
    intro V W f
    exact Submission.Obl.hs304_regular_ball_middle_duality.finiteConstants_map_surjective
      M U x₀ f
  letI : (M.finiteConstants U).Faithful :=
    Functor.Faithful.of_comp_iso (Submission.Lib.HS304MiddleDuality.finiteConstantsMiddleStalkIso
      M U x₀)
  exact form_on_finite_constant_isometry_signed_model M U A V e Z hZ

/-- Any actual symmetric form on the finite constant line can be used as
the reference line, with one possible sign reversal. -/
theorem positiveLine_isometry_signed_line
    [(M.finiteConstants U).Full] [(M.finiteConstants U).Faithful]
    (O : (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form)
    (e : (M.finiteConstants U).obj realLine ≅ O.obj) :
    ∃ t : Bool, Nonempty ((localPositiveLine M U).toForm.Isometry
      ((signedLineModel t).form _ O)) := by
  let P := (localPositiveLine M U).toForm
  obtain ⟨b, hb, ⟨eO⟩⟩ := finiteConstantForm_reflect M U O realLine e
  rcases finiteConstantLine_signed M U b hb with hpos | hneg
  · obtain ⟨f⟩ := hpos
    exact ⟨false, ⟨Form.Isometry.trans (Form.Isometry.symm f) eO⟩⟩
  · obtain ⟨φ, hφ⟩ := hneg
    let A := finiteConstantForm M U realLine b hb
    let g : A.Isometry (Form.neg P) :=
      { iso := φ
        preserves := by
          change φ.hom ≫ (-P.pairing.hom) ≫
            (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map φ.hom = A.pairing.hom
          rw [Preadditive.neg_comp, Preadditive.comp_neg, hφ, neg_neg] }
    let h := Form.Isometry.symm (Form.Isometry.trans (Form.Isometry.symm eO) g)
    refine ⟨true, ⟨{iso := h.iso, preserves := ?_}⟩⟩
    change h.iso.hom ≫ (-O.pairing.hom) ≫
      (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map h.iso.hom = P.pairing.hom
    rw [Preadditive.neg_comp, Preadditive.comp_neg, h.preserves]
    exact neg_neg _

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
