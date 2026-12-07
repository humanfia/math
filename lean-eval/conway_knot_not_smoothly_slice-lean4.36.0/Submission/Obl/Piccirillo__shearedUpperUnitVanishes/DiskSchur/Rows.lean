-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Rows.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.RowsData
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/Rows.lean. -/

/-! Sparse integer linear combinations of dotted matching morphisms. The
orientation row is treated as one additional destination. The product table
contains only the product of two individual dot masks. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

open Row (collect insertTerm)

/-- Evaluation with an arbitrary value assigned to each dotted arrow. -/
def sum {F : Type*} [CommRing F] (f : ℕ → ℕ → F) : Row → F
  | [] => 0
  | t :: r => t.coeff * f t.dest t.dots + sum f r

theorem sum_append {F : Type*} [CommRing F] (w : ℕ → ℕ → F) (a b : Row) :
    sum w (a ++ b) = sum w a + sum w b := by
  induction a with
  | nil => simp [sum]
  | cons t r ih => simp [sum,ih,add_assoc]

private theorem sum_collect {F : Type*} [CommRing F] (w : ℕ → ℕ → F) (a : Term) (r : Row) :
    sum w (collect a r) = a.coeff * w a.dest a.dots + sum w r := by
  rcases a with ⟨i,d,z⟩
  by_cases hz : z = 0
  · simp [collect,hz]
  cases r with
  | nil => simp [collect,hz,sum]
  | cons b s =>
    rcases b with ⟨j,e,v⟩
    by_cases hk : (i,d) = (j,e)
    · cases Prod.mk.inj hk with
      | intro hi hd =>
        subst j; subst e
        by_cases hsum : z+v=0
        · have hv : v = -z := by omega
          simp [collect,Term.key,hz,hv,sum]
        · simp [collect,Term.key,hz,hsum,sum,add_mul,add_assoc]
    · simp [collect,Term.key,hz,hk,sum]

private theorem sum_insert {F : Type*} [CommRing F] (w : ℕ → ℕ → F) (a : Term) (r : Row) :
    sum w (insertTerm a r) = a.coeff * w a.dest a.dots + sum w r := by
  induction r with
  | nil => exact sum_collect w a []
  | cons b r ih =>
    rw [insertTerm]
    split
    · exact sum_collect w a (b :: r)
    · simp only [sum,ih]; ring

theorem sum_normalize {F : Type*} [CommRing F] (w : ℕ → ℕ → F) (r : Row) :
    sum w (normalize r) = sum w r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change sum w (insertTerm a (normalize r)) = _
    rw [sum_insert,ih,sum]

/-- The interpretation of the supplied dotted product table at a coloring. -/
structure Interpretation (T : ProductTable) (F : Type*) [CommRing F] where
  value : ℕ → ℕ → ℕ → F
  product (a b c d e : ℕ) :
    ((T a b c d e).map (fun p => (p.2 : F) * value a c p.1)).sum = value a b d * value b c e

/-- Test a sparse column against an output vector at one fixed coloring. -/
def action {F : Type*} [CommRing F] {T : ProductTable} (A : Interpretation T F)
    (matching : ℕ → ℕ) (v : ℕ → F) (src : ℕ) : Row → F :=
  sum (fun j d => A.value src (matching j) d * v j)

theorem action_product {F : Type*} [CommRing F] {T : ProductTable} (A : Interpretation T F)
    (matching : ℕ → ℕ) (v : ℕ → F) (src mid : ℕ) (factor : ℤ) (a b : Term) :
    action A matching v src (productTerms T src mid matching factor a b) =
      (factor : F) * ((a.coeff : F) * A.value src mid a.dots) *
        ((b.coeff : F) * (A.value mid (matching b.dest) b.dots * v b.dest)) := by
  have expand (xs : List (ℕ × ℤ)) :
      action A matching v src (xs.map fun p => ⟨b.dest,p.1,factor*a.coeff*b.coeff*p.2⟩) =
        (factor : F) * a.coeff * b.coeff * v b.dest *
          (xs.map (fun p => (p.2 : F) * A.value src (matching b.dest) p.1)).sum := by
    induction xs with
    | nil => simp [action,sum]
    | cons p xs ih =>
      simp only [List.map_cons,List.sum_cons]
      change _ + action A matching v src _ = _
      rw [ih]
      push_cast
      ring
  rw [productTerms,expand,A.product]
  ring

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
