import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace TupleSpace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
universe u
noncomputable section
variable {S : Scheme.{u}} (X : Over S)
def tuple : ℕ → Over S
  | 0 => 𝟙_ (Over S)
  | n+1 => X ⊗ tuple n
def coord : (n : ℕ) → Fin n → (tuple X n ⟶ X)
  | 0, i => i.elim0
  | n+1, i => Fin.cases (fst X (tuple X n)) (fun j => snd X (tuple X n) ≫ coord n j) i
variable {X} {T : Over S}
def assemble : {n : ℕ} → (Fin n → (T ⟶ X)) → (T ⟶ tuple X n)
  | 0, _ => toUnit T
  | n+1, a => lift (a 0) (assemble (fun j : Fin n => a j.succ))
@[reassoc (attr := simp)]
theorem assemble_coord {n : ℕ} (a : Fin n → (T ⟶ X)) (i : Fin n) :
    assemble a ≫ coord X n i = a i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact lift_fst .. 
    | succ j =>
      change lift _ (assemble _) ≫ snd _ _ ≫ coord X n j = _
      rw [← Category.assoc, lift_snd, ih]
theorem ext {n : ℕ} {f g : T ⟶ tuple X n} (h : ∀ i, f ≫ coord X n i = g ≫ coord X n i) : f = g := by
  induction n with
  | zero => exact isTerminalTensorUnit.hom_ext f g
  | succ n ih =>
    apply CartesianMonoidalCategory.hom_ext (X := X) (Y := tuple X n)
    · exact h 0
    · apply ih
      intro i
      exact (Category.assoc ..).trans ((h i.succ).trans (Category.assoc ..).symm)
variable (X)
theorem property (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    (h : P X.hom) (n : ℕ) : P (tuple X n).hom := by
  induction n with
  | zero => exact P.id_mem S
  | succ n ih => exact P.comp_mem _ _ (P.pullback_fst _ _ ih) h
end
end TupleSpace
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
