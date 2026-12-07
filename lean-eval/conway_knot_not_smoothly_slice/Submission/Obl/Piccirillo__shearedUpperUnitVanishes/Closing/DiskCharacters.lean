-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/DiskCharacters.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SemanticDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Queries

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open PortColors
open scoped Classical
noncomputable section

attribute [local instance] boundaryFintype

private theorem dotSign (c d : Bool) : (if d && c then (-1 : ℂ) else 1) = eigenSign c ^ d.toNat := by
  cases c <;> cases d <;> norm_num [eigenSign]

theorem evaluate_eq_character {n : ℕ} (φ : Fin n → Bool) (cs : List ℕ) (d : ℕ) :
    SemanticDisk.evaluate cs d φ = diskCharacter (circleColors φ cs) (fun i => d.testBit i) (diskExponent cs) := by
  unfold SemanticDisk.evaluate diskCharacter
  rw [← List.prod_ofFn]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_zipIdx,zero_add,List.getElem_ofFn,SemanticDisk.component]
    rw [dotSign]
    rfl

/-- The entry of a diagonal product of disk characters in the ordinary
bases of the source and target circles. -/
def Matchings.trace (m : Matchings) (n x y : ℕ) (f g : (Fin n → Bool) → ℂ) : ℂ :=
  ∑ c : Boundary (m.edges n),
    tensorCoeff (circleColors c.val (m.layout n).output) (fun i => y.testBit i) *
      (f c.val * g c.val) * dualTensorCoeff (circleColors c.val (m.layout n).input) (fun i => x.testBit i)

theorem Matchings.trace_dot (m : Matchings) (n x y l r : ℕ) :
    m.trace n x y (SemanticDisk.dotCharacter n m.leftSource m.leftTarget l)
      (SemanticDisk.dotCharacter n m.rightSource m.rightTarget r) =
      (m.layout n).colorEntry (m.edges n) l r x y := by
  unfold trace Layout.colorEntry
  apply Finset.sum_congr rfl
  intro c _
  simp only [SemanticDisk.dotCharacter,evaluate_eq_character]
  rw [show ∀ a b c d : ℂ, a*(b*c)*d = b*c*d*a from fun _ _ _ _ => by ring]
  rfl

private theorem interchange {I T : Type*} [Fintype I] (xs : List T) (f : I → T → ℂ) :
    (∑ i, (xs.map (f i)).sum) = (xs.map fun x => ∑ i, f i x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Finset.sum_add_distrib,ih]

private theorem distribute {T U : Type*} (xs : List T) (ys : List U) (a b : ℂ)
    (f : T → ℂ) (g : U → ℂ) :
    a * ((xs.map f).sum * (ys.map g).sum) * b =
      (xs.map fun x => (ys.map fun y => a*(f x*g y)*b).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, add_mul,mul_add,ih]
    congr 1
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons,List.sum_cons,mul_add,add_mul] at ihy ⊢
      rw [ihy]

/-- The scalar maps stored in the disk reader are sums of their incoming
terms. Their closed entry is the corresponding finite sum of dotted surfaces. -/
theorem Matchings.trace_terms (m : Matchings) (n x y : ℕ) (left right : List Term) :
    m.trace n x y (fun φ => SemanticDisk.terms (SemanticDisk.dotCharacter n) m.leftSource m.leftTarget φ left)
      (fun φ => SemanticDisk.terms (SemanticDisk.dotCharacter n) m.rightSource m.rightTarget φ right) =
      (left.map fun l => (right.map fun r => (l.coeff : ℂ)*r.coeff *
        (m.layout n).colorEntry (m.edges n) l.dots r.dots x y).sum).sum := by
  unfold trace SemanticDisk.terms
  simp_rw [distribute]
  rw [interchange]
  congr 1
  apply List.map_congr_left
  intro l _
  rw [interchange]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [← m.trace_dot,trace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
