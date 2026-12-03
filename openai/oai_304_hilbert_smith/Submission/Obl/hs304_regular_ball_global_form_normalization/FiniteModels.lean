import Submission.Obl.hs304_regular_ball_global_form_normalization.ModelFunctor
import Submission.Obl.hs304_regular_ball_global_form_normalization.LineFrames
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Stabilization

/-! Signed finite line models with their actual finite biproduct coordinates. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe u v u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] {D : Duality C}

/-- The sign changes the pairing while retaining exactly the same line object. -/
def signedLine (O : D.Form) (s : Bool) : D.Form where
  obj := O.obj
  pairing := if s then (Form.neg O).pairing else O.pairing
  symmetric := by
    cases s
    · exact O.symmetric
    · exact (Form.neg O).symmetric

/-- A signed line as a global model expression. -/
def signedLineModel (s : Bool) : Model C := if s then .negative .line else .line

/-- A finite signed orthogonal sum, with a zero hyperbolic base. -/
def signedSumForm (D : Duality C) (O : D.Form) (Z : C) :
    (n : ℕ) → (Fin n → Bool) → D.Form
  | 0, _ => Form.hyperbolic D Z
  | n + 1, s => Form.orthSum (signedLine O (s 0))
      (signedSumForm D O Z n (fun i => s i.succ))

/-- The same signed sum as an actual global model expression. -/
def signedSumModel (Z : C) : (n : ℕ) → (Fin n → Bool) → Model C
  | 0, _ => .hyperbolic Z
  | n + 1, s => .sum (signedLineModel (s 0)) (signedSumModel Z n (fun i => s i.succ))

/-- Object maps retain the distinguished signed line expression. -/
theorem signedLineModel_map {B : Type u'} (f : C → B) (s : Bool) :
    (signedLineModel s : Model C).map f = (signedLineModel s : Model B) := by
  cases s <;> rfl

/-- Mapping a signed sum changes only its zero hyperbolic base object. -/
theorem signedSumModel_map {B : Type u'} (f : C → B) (Z : C)
    (n : ℕ) (s : Fin n → Bool) :
    (signedSumModel Z n s).map f = signedSumModel (f Z) n s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [signedSumModel, Model.map, signedLineModel_map, ih]

/-- Evaluation retains the literal signed line pairing. -/
def signedLineModelIsometry (O : D.Form) (s : Bool) :
    (signedLine O s).Isometry ((signedLineModel s).form D O) := by
  cases s <;> exact Form.Isometry.refl _

/-- The concrete finite sum evaluates to the model by an actual isometry. -/
def signedSumModelIsometry (O : D.Form) (Z : C) :
    (n : ℕ) → (s : Fin n → Bool) →
      (signedSumForm D O Z n s).Isometry ((signedSumModel Z n s).form D O)
  | 0, _ => Form.Isometry.refl _
  | n + 1, s => Form.Isometry.sum (signedLineModelIsometry O (s 0))
      (signedSumModelIsometry O Z n (fun i => s i.succ))

/-- Coordinate inclusions of the finite signed sum. -/
def signedSumInclusion (O : D.Form) (Z : C) :
    {n : ℕ} → (s : Fin n → Bool) → (i : Fin n) →
      (O.obj ⟶ (signedSumForm D O Z n s).obj)
  | 0, _, i => Fin.elim0 i
  | n + 1, s, i => Fin.cases biprod.inl
      (fun j => signedSumInclusion O Z (fun k => s k.succ) j ≫ biprod.inr) i

/-- Coordinate projections of the finite signed sum. -/
def signedSumProjection (O : D.Form) (Z : C) :
    {n : ℕ} → (s : Fin n → Bool) → (i : Fin n) →
      ((signedSumForm D O Z n s).obj ⟶ O.obj)
  | 0, _, i => Fin.elim0 i
  | n + 1, s, i => Fin.cases biprod.fst
      (fun j => biprod.snd ≫ signedSumProjection O Z (fun k => s k.succ) j) i

/-- A hyperbolic form on a zero object has zero underlying object. -/
theorem hyperbolicObj_isZero (Z : C) (hZ : IsZero Z) :
    IsZero (Form.hyperbolic D Z).obj := by
  letI := D.additive
  exact (biprod_isZero_iff _ _).mpr ⟨hZ, D.functor.map_isZero hZ.op⟩

/-- The coordinate maps recover the identity, including the empty signed sum. -/
theorem signedSum_resolution (O : D.Form) (Z : C) (hZ : IsZero Z)
    {n : ℕ} (s : Fin n → Bool) :
    ∑ i, signedSumProjection O Z s i ≫ signedSumInclusion O Z s i =
      𝟙 (signedSumForm D O Z n s).obj := by
  induction n with
  | zero =>
    simp only [Fin.sum_univ_zero]
    exact (hyperbolicObj_isZero (D := D) Z hZ).eq_of_src _ _
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change biprod.fst ≫ biprod.inl +
      ∑ i : Fin n, (biprod.snd ≫ signedSumProjection O Z (fun k => s k.succ) i) ≫
        (signedSumInclusion O Z (fun k => s k.succ) i ≫ biprod.inr) = _
    calc
      _ = biprod.fst ≫ biprod.inl + biprod.snd ≫
          (∑ i : Fin n, signedSumProjection O Z (fun k => s k.succ) i ≫
            signedSumInclusion O Z (fun k => s k.succ) i) ≫ biprod.inr := by
              simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = _ := by rw [ih]; simp only [Category.id_comp]; exact biprod.total

private theorem fin_zero_ne_succ {n : ℕ} (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ :=
  (Fin.succ_ne_zero i).symm

/-- The coordinate projections and inclusions satisfy the actual Kronecker identities. -/
theorem signedSum_inclusion_projection (O : D.Form) (Z : C)
    {n : ℕ} (s : Fin n → Bool) (i j : Fin n) :
    signedSumInclusion O Z s i ≫ signedSumProjection O Z s j =
      if i = j then 𝟙 O.obj else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    all_goals simp [signedSumInclusion, signedSumProjection, signedLine, Category.assoc, ih,
      biprod.inl_fst, biprod.inr_snd, biprod.inl_snd, biprod.inr_fst,
      biprod.inl_snd_assoc, biprod.inr_fst_assoc, fin_zero_ne_succ, Fin.succ_ne_zero]

/-- In the coordinate line maps the actual pairing has precisely its specified signs. -/
theorem signedSum_pairing (O : D.Form) (Z : C)
    {n : ℕ} (s : Fin n → Bool) (i j : Fin n) :
    signedSumInclusion O Z s i ≫ (signedSumForm D O Z n s).pairing.hom ≫
        D.map (signedSumInclusion O Z s j) =
      if i = j then (signedLine O (s i)).pairing.hom else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    all_goals simp [signedSumForm, signedSumInclusion, signedLine, Form.orthSum, blockIso,
      blockPairing_eval, Category.assoc, ← Duality.map_comp, Dual.map_zero', ih,
      biprod.inl_fst, biprod.inr_snd, biprod.inl_snd, biprod.inr_fst,
      biprod.inl_snd_assoc, biprod.inr_fst_assoc, fin_zero_ne_succ, Fin.succ_ne_zero]

/-- The finite model has its actual line-coordinate frame. -/
def signedSumFrame (O : D.Form) (Z : C) (hZ : IsZero Z)
    {n : ℕ} (s : Fin n → Bool) :
    LineFrame O.obj (signedSumForm D O Z n s).obj (Fin n) where
  inclusion := signedSumInclusion O Z s
  projection := signedSumProjection O Z s
  total := signedSum_resolution O Z hZ s
  component := signedSum_inclusion_projection O Z s

/-- Signed diagonal coordinates yield an actual model isometry, rather
than just an equality of classes or numerical signatures. -/
def isometryOfSignedLineFrame (O A : D.Form) (Z : C) (hZ : IsZero Z)
    {n : ℕ} (s : Fin n → Bool) (F : LineFrame O.obj A.obj (Fin n))
    (hGram : ∀ i j, F.inclusion i ≫ A.pairing.hom ≫ D.map (F.inclusion j) =
      if i = j then (signedLine O (s i)).pairing.hom else 0) :
    A.Isometry ((signedSumModel Z n s).form D O) :=
  Form.Isometry.trans
    (LineFrame.isometryOfGram A (signedSumForm D O Z n s) F (signedSumFrame O Z hZ s)
      (fun i j => (hGram i j).trans (signedSum_pairing O Z s i j).symm))
    (signedSumModelIsometry O Z n s)

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
