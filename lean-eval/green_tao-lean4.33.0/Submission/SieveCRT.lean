import Submission.SieveWrap

open scoped BigOperators

namespace Submission.SieveCRT

open Submission.FiniteAverage

def functionToProductEquiv (index first second : Type*) :
    (index → first × second) ≃ (index → first) × (index → second) where
  toFun function := (fun value => (function value).1, fun value => (function value).2)
  invFun functions value := (functions.1 value, functions.2 value)
  left_inv _function := rfl
  right_inv _functions := rfl

def configurationChineseRemainder {arity first second : ℕ}
    (hCoprime : first.Coprime second) :
    (Fin arity → ZMod (first * second)) ≃
      (Fin arity → ZMod first) × (Fin arity → ZMod second) :=
  (Equiv.piCongrRight fun _ => (ZMod.chineseRemainder hCoprime).toEquiv).trans
    (functionToProductEquiv (Fin arity) (ZMod first) (ZMod second))

@[simp] lemma configurationChineseRemainder_fst
    {arity first second : ℕ} (hCoprime : first.Coprime second)
    (point : Fin arity → ZMod (first * second)) (index : Fin arity) :
    (configurationChineseRemainder hCoprime point).1 index =
      (ZMod.chineseRemainder hCoprime (point index)).1 := rfl

@[simp] lemma configurationChineseRemainder_snd
    {arity first second : ℕ} (hCoprime : first.Coprime second)
    (point : Fin arity → ZMod (first * second)) (index : Fin arity) :
    (configurationChineseRemainder hCoprime point).2 index =
      (ZMod.chineseRemainder hCoprime (point index)).2 := rfl

lemma configurationChineseRemainder_fst_eq_castHom
    {arity first second : ℕ} (hCoprime : first.Coprime second)
    (point : Fin arity → ZMod (first * second)) (index : Fin arity) :
    (configurationChineseRemainder hCoprime point).1 index =
      ZMod.castHom (dvd_mul_right first second) (ZMod first) (point index) := by
  rw [configurationChineseRemainder_fst]
  simp [ZMod.chineseRemainder]

lemma configurationChineseRemainder_snd_eq_castHom
    {arity first second : ℕ} (hCoprime : first.Coprime second)
    (point : Fin arity → ZMod (first * second)) (index : Fin arity) :
    (configurationChineseRemainder hCoprime point).2 index =
      ZMod.castHom (dvd_mul_left second first) (ZMod second) (point index) := by
  rw [configurationChineseRemainder_snd]
  simp [ZMod.chineseRemainder]

lemma configurationAverage_crt_independentProduct
    {arity first second : ℕ} (hFirst : 0 < first) (hSecond : 0 < second)
    (hCoprime : first.Coprime second)
    (firstFunction : (Fin arity → ZMod first) → ℝ)
    (secondFunction : (Fin arity → ZMod second) → ℝ) :
    configurationAverage (Nat.mul_pos hFirst hSecond) (fun point =>
        firstFunction (configurationChineseRemainder hCoprime point).1 *
          secondFunction (configurationChineseRemainder hCoprime point).2) =
      configurationAverage hFirst firstFunction *
        configurationAverage hSecond secondFunction := by
  letI : NeZero first := ⟨hFirst.ne'⟩
  letI : NeZero second := ⟨hSecond.ne'⟩
  let hProduct : 0 < first * second := Nat.mul_pos hFirst hSecond
  rw [configurationAverage_fubini hProduct Fintype.card_pos Fintype.card_pos
    (configurationChineseRemainder hCoprime)
    (fun firstPoint secondPoint =>
      firstFunction firstPoint * secondFunction secondPoint)]
  change
    typeAverage Fintype.card_pos (fun firstPoint =>
        typeAverage Fintype.card_pos (fun secondPoint =>
          firstFunction firstPoint * secondFunction secondPoint)) =
      typeAverage Fintype.card_pos firstFunction *
        typeAverage Fintype.card_pos secondFunction
  calc
    typeAverage Fintype.card_pos (fun firstPoint =>
        typeAverage Fintype.card_pos (fun secondPoint =>
          firstFunction firstPoint * secondFunction secondPoint)) =
        typeAverage Fintype.card_pos (fun firstPoint =>
          firstFunction firstPoint * typeAverage Fintype.card_pos secondFunction) := by
      congr 1
      funext firstPoint
      rw [← typeAverage_smul]
    _ = typeAverage Fintype.card_pos firstFunction *
        typeAverage Fintype.card_pos secondFunction := by
      rw [show (fun firstPoint =>
          firstFunction firstPoint * typeAverage Fintype.card_pos secondFunction) =
          (fun firstPoint =>
            typeAverage Fintype.card_pos secondFunction * firstFunction firstPoint) by
        funext firstPoint
        ring, typeAverage_smul]
      ring

end Submission.SieveCRT
