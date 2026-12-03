-- Adapted from: here:root
-- Pairing transport follows HS304SheafWitt/Forms.lean, DualityFunctor.mapForm
-- (this LOT tree o028, which credits o004/x0111 c55e966 for that calculation).
import Submission.Lib.HS304SheafWitt.Orientation

/-! Finite symmetric pairings and the unique positive constant-line form
transported through the specified local duality comparison. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304FiniteConstantForms

open CategoryTheory Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance {X : TestSpace} (A : LocalCategoryData X) : A.objects.IsTriangulated :=
  A.triangulated

/-- The positive pairing on the real line is nonsingular. -/
def positiveLineIso : realLine ≅ finiteVectorDual.obj (op realLine) :=
  (LinearEquiv.ofBijective (LinearMap.mul ℝ ℝ) (by
    constructor
    · intro x y h
      have := LinearMap.congr_fun h 1
      simpa using this
    · intro f
      refine ⟨f 1, ?_⟩
      apply LinearMap.ext
      intro x
      change f 1 * x = f x
      rw [mul_comm]
      simpa using (f.map_smul x (1 : ℝ)).symm)).toFGModuleCatIso

theorem positiveLine_symmetric :
    realLinePairing = (finiteVectorBidual.app realLine).hom ≫
      finiteVectorDual.map realLinePairing.op := by
  apply FGModuleCat.hom_ext
  ext
  exact mul_comm _ _

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- Additivity of finite constants follows from the specified actual underlying
functor and the fully faithful local inclusion. -/
theorem finiteConstants_additive
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) :
    (M.finiteConstants U).Additive := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  haveI : (constantComplexFunctor X.top).Additive := by
    constructor
    intro A B f g
    let C := constantSheaf (Opens.grothendieckTopology X.top) (ModuleCat.{0} ℝ)
    let Q := DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0
    have hC : C.map (f + g) = C.map f + C.map g := Functor.map_add C
    have hQ : Q.map (C.map f + C.map g) = Q.map (C.map f) + Q.map (C.map g) :=
      Functor.map_add Q
    exact (congrArg Q.map hC).trans hQ
  haveI : (M.finiteConstants U ⋙ localInclusion (L X)).Additive :=
    Functor.additive_of_iso (M.finiteConstantsUnderlying U).symm
  exact Functor.additive_of_comp_faithful (M.finiteConstants U) (localInclusion (L X))

/-- The specified finite-constant biduality transports every nonsingular
symmetric finite real pairing to an actual symmetric local sheaf form. -/
def finiteConstantForm (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (V : FGModuleCat.{0} ℝ) (b : V ≅ finiteVectorDual.obj (op V))
    (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op) :
    (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form where
  obj := (M.finiteConstants U).obj V
  pairing := (M.finiteConstants U).mapIso b ≪≫ (M.finiteDualComparison U).app (op V)
  symmetric := by
    let F := M.finiteConstants U
    let D := M.duality (TestSpace.euclideanOpen (2 * j + 3) U)
    let a := M.finiteDualComparison U
    change F.map b.hom ≫ (a.app (op V)).hom =
      (D.eta (F.obj V)).hom ≫ D.map (F.map b.hom ≫ (a.app (op V)).hom)
    calc
      _ = F.map ((finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op) ≫
          (a.app (op V)).hom := congrArg (fun f => F.map f ≫ (a.app (op V)).hom) hb
      _ = F.map (finiteVectorBidual.app V).hom ≫
          (F.map (finiteVectorDual.map b.hom.op) ≫ (a.app (op V)).hom) := by
            rw [F.map_comp, Category.assoc]
      _ = F.map (finiteVectorBidual.app V).hom ≫
          ((a.app (op (finiteVectorDual.obj (op V)))).hom ≫ D.map (F.map b.hom)) := by
            exact congrArg (fun f => F.map (finiteVectorBidual.app V).hom ≫ f)
              (a.hom.naturality b.hom.op)
      _ = (D.eta (F.obj V)).hom ≫ D.map (a.app (op V)).hom ≫
          D.map (F.map b.hom) := by
            simpa only [Category.assoc] using
              congrArg (fun f => f ≫ D.map (F.map b.hom)) (M.finiteBidualCoherence U V)
      _ = _ := by simp only [Duality.map_comp]

/-- The line field in `OrientationTransport` is already determined by the
finite-constant comparison and its biduality coherence. -/
def localPositiveLine (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) :
    LocalLineForm M U where
  pairing := (finiteConstantForm M U realLine positiveLineIso positiveLine_symmetric).pairing
  symmetric := (finiteConstantForm M U realLine positiveLineIso positiveLine_symmetric).symmetric
  positive := rfl

theorem localPositiveLine_unique (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (A : LocalLineForm M U) : A = localPositiveLine M U := by
  cases A with
  | mk pairing hs hp =>
    have h : pairing = (localPositiveLine M U).pairing := by
      apply Iso.ext
      exact hp
    cases h
    rfl


-- The biproduct transport uses the comparison calculation from this LOT tree,
-- HS304CategoricalForms/DualityFunctor.lean (x0111), mapOrthogonalIsometry.

open CategoryTheory.Limits

section PairingTransport

variable (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))

theorem finiteVectorDual_map_comp {A B C : FGModuleCat.{0} ℝ}
    (f : A ⟶ B) (g : B ⟶ C) :
    finiteVectorDual.map (f ≫ g).op =
      finiteVectorDual.map g.op ≫ finiteVectorDual.map f.op :=
  finiteVectorDual.map_comp g.op f.op

/-- Pulling back a transported pairing agrees with transporting its pullback. -/
theorem finiteConstantForm_pairing_transport
    (V W : FGModuleCat.{0} ℝ) (b : W ≅ finiteVectorDual.obj (op W))
    (hb : b.hom = (finiteVectorBidual.app W).hom ≫ finiteVectorDual.map b.hom.op)
    (f : V ⟶ W) :
    (M.finiteConstants U).map f ≫ (finiteConstantForm M U W b hb).pairing.hom ≫
        (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
          ((M.finiteConstants U).map f) =
      (M.finiteConstants U).map (f ≫ b.hom ≫ finiteVectorDual.map f.op) ≫
        ((M.finiteDualComparison U).app (op V)).hom := by
  let F := M.finiteConstants U
  let D := M.duality (TestSpace.euclideanOpen (2 * j + 3) U)
  let a := M.finiteDualComparison U
  change F.map f ≫ (F.map b.hom ≫ (a.app (op W)).hom) ≫ D.map (F.map f) = _
  calc
    _ = F.map f ≫ F.map b.hom ≫
        ((a.app (op W)).hom ≫ D.map (F.map f)) := by simp only [Category.assoc]
    _ = F.map f ≫ F.map b.hom ≫
        (F.map (finiteVectorDual.map f.op) ≫ (a.app (op V)).hom) :=
      congrArg (fun h => F.map f ≫ F.map b.hom ≫ h) (a.hom.naturality f.op).symm
    _ = _ := by simp only [F, a, Functor.map_comp, Category.assoc]

/-- Actual finite real isometries remain isometries on local constant forms. -/
def finiteConstantForm_isometry
    (V W : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V)) (c : W ≅ finiteVectorDual.obj (op W))
    (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op)
    (hc : c.hom = (finiteVectorBidual.app W).hom ≫ finiteVectorDual.map c.hom.op)
    (e : V ≅ W)
    (he : e.hom ≫ c.hom ≫ finiteVectorDual.map e.hom.op = b.hom) :
    (finiteConstantForm M U V b hb).Isometry (finiteConstantForm M U W c hc) where
  iso := (M.finiteConstants U).mapIso e
  preserves := by
    change (M.finiteConstants U).map e.hom ≫
        (finiteConstantForm M U W c hc).pairing.hom ≫
          (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
            ((M.finiteConstants U).map e.hom) = _
    rw [finiteConstantForm_pairing_transport, he]
    rfl

/-- An opposite finite pairing gives an opposite local sheaf form. -/
theorem finiteConstantForm_opposite
    (V W : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V)) (c : W ≅ finiteVectorDual.obj (op W))
    (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op)
    (hc : c.hom = (finiteVectorBidual.app W).hom ≫ finiteVectorDual.map c.hom.op)
    (e : V ≅ W)
    (he : e.hom ≫ c.hom ≫ finiteVectorDual.map e.hom.op = -b.hom) :
    (finiteConstantForm M U V b hb).IsOpposite (finiteConstantForm M U W c hc) := by
  haveI := finiteConstants_additive M U
  refine ⟨(M.finiteConstants U).mapIso e, ?_⟩
  change (M.finiteConstants U).map e.hom ≫
      (finiteConstantForm M U W c hc).pairing.hom ≫
        (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
          ((M.finiteConstants U).map e.hom) = _
  rw [finiteConstantForm_pairing_transport, he, Functor.map_neg, Preadditive.neg_comp]
  rfl

set_option maxHeartbeats 1000000 in
/-- Orthogonal sums of finite real pairings remain orthogonal local sheaf forms. -/
theorem finiteConstantForm_orthogonal
    (V W E : FGModuleCat.{0} ℝ)
    (b : V ≅ finiteVectorDual.obj (op V)) (c : W ≅ finiteVectorDual.obj (op W))
    (d : E ≅ finiteVectorDual.obj (op E))
    (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op)
    (hc : c.hom = (finiteVectorBidual.app W).hom ≫ finiteVectorDual.map c.hom.op)
    (hd : d.hom = (finiteVectorBidual.app E).hom ≫ finiteVectorDual.map d.hom.op)
    (e : E ≅ V ⊞ W)
    (he : e.hom ≫ ((biprod.fst ≫ b.hom ≫ finiteVectorDual.map biprod.fst.op) +
        (biprod.snd ≫ c.hom ≫ finiteVectorDual.map biprod.snd.op)) ≫
        finiteVectorDual.map e.hom.op = d.hom) :
    (finiteConstantForm M U V b hb).IsOrthogonalSum
      (finiteConstantForm M U W c hc) (finiteConstantForm M U E d hd) := by
  let F := M.finiteConstants U
  let D := M.duality (TestSpace.euclideanOpen (2 * j + 3) U)
  haveI : F.Additive := finiteConstants_additive M U
  haveI : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBiproducts F
  let a := M.finiteDualComparison U
  let e' := F.mapIso e ≪≫ F.mapBiprod V W
  have hp : e'.hom ≫ biprod.fst = F.map (e.hom ≫ biprod.fst) := by
    simp only [e', Iso.trans_hom, Functor.mapIso_hom, Functor.mapBiprod_hom,
      Category.assoc, biprod.lift_fst, Functor.map_comp]
  have hq : e'.hom ≫ biprod.snd = F.map (e.hom ≫ biprod.snd) := by
    simp only [e', Iso.trans_hom, Functor.mapIso_hom, Functor.mapBiprod_hom,
      Category.assoc, biprod.lift_snd, Functor.map_comp]
  have he' : ((e.hom ≫ biprod.fst) ≫ b.hom ≫
        finiteVectorDual.map (e.hom ≫ biprod.fst).op) +
      ((e.hom ≫ biprod.snd) ≫ c.hom ≫
        finiteVectorDual.map (e.hom ≫ biprod.snd).op) = d.hom := by
    rw [finiteVectorDual_map_comp e.hom (biprod.fst : V ⊞ W ⟶ V),
      finiteVectorDual_map_comp e.hom (biprod.snd : V ⊞ W ⟶ W)]
    simpa only [Preadditive.comp_add,
      Preadditive.add_comp, Category.assoc] using he
  refine ⟨e', ?_⟩
  change e'.hom ≫ ((biprod.fst ≫ (finiteConstantForm M U V b hb).pairing.hom ≫
        D.map biprod.fst) + (biprod.snd ≫ (finiteConstantForm M U W c hc).pairing.hom ≫
        D.map biprod.snd)) ≫ D.map e'.hom = _
  calc
    _ = (e'.hom ≫ biprod.fst) ≫ (finiteConstantForm M U V b hb).pairing.hom ≫
          D.map (e'.hom ≫ biprod.fst) +
        (e'.hom ≫ biprod.snd) ≫ (finiteConstantForm M U W c hc).pairing.hom ≫
          D.map (e'.hom ≫ biprod.snd) := by
      simp only [Preadditive.comp_add, Preadditive.add_comp, Duality.map_comp,
        Category.assoc] <;> rfl
    _ = F.map (e.hom ≫ biprod.fst) ≫ (finiteConstantForm M U V b hb).pairing.hom ≫
          D.map (F.map (e.hom ≫ biprod.fst)) +
        F.map (e.hom ≫ biprod.snd) ≫ (finiteConstantForm M U W c hc).pairing.hom ≫
          D.map (F.map (e.hom ≫ biprod.snd)) := by rw [hp, hq]
    _ = _ := by
      change (M.finiteConstants U).map (e.hom ≫ biprod.fst) ≫ _ ≫
          (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
            ((M.finiteConstants U).map (e.hom ≫ biprod.fst)) +
        (M.finiteConstants U).map (e.hom ≫ biprod.snd) ≫ _ ≫
          (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
            ((M.finiteConstants U).map (e.hom ≫ biprod.snd)) = _
      rw [finiteConstantForm_pairing_transport M U E V b hb (e.hom ≫ biprod.fst),
        finiteConstantForm_pairing_transport M U E W c hc (e.hom ≫ biprod.snd)]
      change F.map _ ≫ (a.app (op E)).hom + F.map _ ≫ (a.app (op E)).hom = _
      rw [← Preadditive.add_comp, ← F.map_add, he']
      rfl


end PairingTransport

end
end Submission.Lib.HS304FiniteConstantForms
