import Mathlib
import ChallengeDeps
import Submission.Obl.paths_finite
import Submission.Obl.lower_bound
set_option linter.unusedVariables false

/-!
# `Submission.paths_decomp`

Last-step decomposition of uphill paths.  Every uphill path is either a
one-cell path, which is exactly a valley, or it has a last cell `b` and a
penultimate cell `a`; then `(a, b)` is an increment edge and deleting `b` gives
an uphill path ending at `a`.  Conversely, an increment edge `(a, b)` and an
uphill path ending at `a` combine by `snoc` into an uphill path.  These two
operations are mutually inverse, giving a bijection

`UphillPath ns ≃ {c // Valley ns c} ⊕ Σ (e : increment edge), {q // q ends at e.1.1}`

and hence the cardinality identity.
-/

open Imo2022P6

namespace Submission.Obl.paths_decomp

open Submission.Obl.lower_bound

variable {n : ℕ}

/-- The index type: increment edges, i.e. ordered adjacent pairs `(a, b)` with `ns a < ns b`. -/
abbrev IncEdge (ns : NordicSquare n) : Type :=
  {p : Cell n × Cell n // Adjacent p.1 p.2 ∧ (ns p.1 : ℕ) < (ns p.2 : ℕ)}

/-- The sigma type of uphill paths ending at the lower endpoint of an increment edge. -/
abbrev EdgePaths (ns : NordicSquare n) : Type :=
  Sigma fun e : IncEdge ns => {q : ns.UphillPath // q.cells.getLast? = some e.1.1}

/-! ### Elementary list facts -/

/-- If the last element (as an `Option`) of a nonempty list is `c`, so is its last element. -/
lemma list_getLast_eq_of_getLast?_eq_some {α : Type*} {l : List α} (hne : l ≠ []) {c : α}
    (h : l.getLast? = some c) : l.getLast hne = c := by
  rw [List.getLast?_eq_getLast_of_ne_nil hne] at h
  exact Option.some.inj h

/-- If the last element (as an `Option`) of a nonempty list is `c`, so is its last element. -/
lemma getLast_eq_of_getLast?_eq_some {ns : NordicSquare n} (p : ns.UphillPath) {c : Cell n}
    (h : p.cells.getLast? = some c) : p.cells.getLast p.nonempty = c :=
  list_getLast_eq_of_getLast?_eq_some p.nonempty h

/-- Two uphill paths with the same list of cells are equal. -/
lemma ext_cells {ns : NordicSquare n} {p q : ns.UphillPath} (h : p.cells = q.cells) : p = q := by
  obtain ⟨pc, pn, pv, pa, pi⟩ := p
  obtain ⟨qc, qn, qv, qa, qi⟩ := q
  simp only at h
  subst h
  rfl

/-- A path whose `dropLast` is empty consists of a single cell. -/
lemma eq_singleton_of_dropLast_eq_nil {ns : NordicSquare n} (p : ns.UphillPath)
    (h : p.cells.dropLast = []) : p.cells = [p.cells.head p.nonempty] := by
  obtain ⟨cells, nonempty, hv, ha, hi⟩ := p
  cases cells with
  | nil => exact absurd rfl nonempty
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys => simp at h

/-! ### The prefix of a path of length at least two -/

/-- Delete the last cell of an uphill path of length at least two. -/
def prefixPath (ns : NordicSquare n) (p : ns.UphillPath) (h : p.cells.dropLast ≠ []) :
    ns.UphillPath where
  cells := p.cells.dropLast
  nonempty := h
  first_valley := by
    rw [List.head_dropLast h]
    exact p.first_valley
  adjacent := p.adjacent.dropLast
  increasing := p.increasing.dropLast

lemma prefixPath_getLast? (ns : NordicSquare n) (p : ns.UphillPath)
    (h : p.cells.dropLast ≠ []) :
    (prefixPath ns p h).cells.getLast? = some (p.cells.dropLast.getLast h) := by
  simp [prefixPath, List.getLast?_eq_getLast_of_ne_nil h]

/-- A path built by `snoc` has the expected prefix. -/
lemma prefixPath_snoc (ns : NordicSquare n) (q : ns.UphillPath) (a b : Cell n)
    (hlast : q.cells.getLast q.nonempty = a)
    (hadj : Adjacent a b) (hlt : (ns a : ℕ) < (ns b : ℕ))
    (h : (snoc ns q a b hlast hadj hlt).cells.dropLast ≠ []) :
    prefixPath ns (snoc ns q a b hlast hadj hlt) h = q := by
  apply ext_cells
  simp [prefixPath, snoc]

/-- A path built by `snoc` has the expected last cell. -/
lemma snoc_getLast (ns : NordicSquare n) (q : ns.UphillPath) (a b : Cell n)
    (hlast : q.cells.getLast q.nonempty = a)
    (hadj : Adjacent a b) (hlt : (ns a : ℕ) < (ns b : ℕ)) :
    (snoc ns q a b hlast hadj hlt).cells.getLast (snoc ns q a b hlast hadj hlt).nonempty = b := by
  simp [snoc, List.getLast_append_of_ne_nil]

/-! ### The two directions of the decomposition -/

/-- The last-step data of a path with at least two cells. -/
noncomputable def longToSum (ns : NordicSquare n) (p : ns.UphillPath)
    (h : p.cells.dropLast ≠ []) : EdgePaths ns :=
  ⟨⟨(p.cells.dropLast.getLast h, p.cells.getLast p.nonempty),
     p.adjacent.rel_getLast_dropLast h,
     p.increasing.rel_getLast_dropLast h⟩,
   prefixPath ns p h,
   prefixPath_getLast? ns p h⟩

/-- The last-step decomposition map, forward direction: a one-cell path gives a valley,
a longer path gives its last increment edge together with its prefix. -/
noncomputable def toSum (ns : NordicSquare n) (p : ns.UphillPath) :
    ({c : Cell n // ns.Valley c}) ⊕ EdgePaths ns :=
  if h : p.cells.dropLast = [] then
    Sum.inl ⟨p.cells.head p.nonempty, p.first_valley⟩
  else
    Sum.inr (longToSum ns p h)

/-- The last-step decomposition map, inverse direction: a valley gives the one-cell path,
an increment edge together with a path ending at its lower endpoint gives a `snoc`. -/
noncomputable def ofSum (ns : NordicSquare n) :
    (({c : Cell n // ns.Valley c}) ⊕ EdgePaths ns) → ns.UphillPath
  | Sum.inl ⟨c, hv⟩ => valleyPath ns c hv
  | Sum.inr ⟨⟨(a, b), hadj, hlt⟩, ⟨q, hq⟩⟩ =>
      snoc ns q a b (getLast_eq_of_getLast?_eq_some q hq) hadj hlt

/-- `ofSum` sends a valley to the one-cell path at that valley. -/
lemma ofSum_inl (ns : NordicSquare n) (c : Cell n) (hv : ns.Valley c) :
    ofSum ns (Sum.inl ⟨c, hv⟩) = valleyPath ns c hv := rfl

/-- `ofSum` undoes the decomposition. -/
lemma ofSum_toSum (ns : NordicSquare n) (p : ns.UphillPath) : ofSum ns (toSum ns p) = p := by
  unfold toSum
  split
  · rename_i h
    show valleyPath ns (p.cells.head p.nonempty) p.first_valley = p
    apply ext_cells
    exact (eq_singleton_of_dropLast_eq_nil p h).symm
  · rename_i h
    simp only [ofSum, longToSum]
    apply ext_cells
    simp only [snoc, prefixPath]
    rw [List.dropLast_append_getLast p.nonempty]

/-- The decomposition of a one-cell path is the corresponding valley. -/
lemma toSum_valleyPath (ns : NordicSquare n) (c : Cell n) (hv : ns.Valley c) :
    toSum ns (valleyPath ns c hv) = Sum.inl ⟨c, hv⟩ := by
  unfold toSum
  rw [dite_eq_left (show (valleyPath ns c hv).cells.dropLast = [] by simp [valleyPath])]
  simp [valleyPath]

/-- The decomposition of a `snoc` recovers the last increment edge and the prefix. -/
lemma toSum_snoc (ns : NordicSquare n) (q : ns.UphillPath) (a b : Cell n)
    (hlast : q.cells.getLast q.nonempty = a)
    (hadj : Adjacent a b) (hlt : (ns a : ℕ) < (ns b : ℕ)) :
    toSum ns (snoc ns q a b hlast hadj hlt) =
      Sum.inr ⟨⟨(a, b), hadj, hlt⟩,
        ⟨q, by rw [List.getLast?_eq_getLast_of_ne_nil q.nonempty, hlast]⟩⟩ := by
  have hdrop : (snoc ns q a b hlast hadj hlt).cells.dropLast ≠ [] := by
    simp [snoc, q.nonempty]
  have ha : (snoc ns q a b hlast hadj hlt).cells.dropLast.getLast hdrop = a := by
    apply list_getLast_eq_of_getLast?_eq_some hdrop
    rw [show (snoc ns q a b hlast hadj hlt).cells.dropLast = q.cells by simp [snoc],
      List.getLast?_eq_getLast_of_ne_nil q.nonempty, hlast]
  have hb : (snoc ns q a b hlast hadj hlt).cells.getLast
      (snoc ns q a b hlast hadj hlt).nonempty = b :=
    snoc_getLast ns q a b hlast hadj hlt
  unfold toSum
  rw [dite_eq_right (show ¬ ((snoc ns q a b hlast hadj hlt).cells.dropLast = []) from hdrop)]
  simp only [longToSum]
  congr 1
  apply Sigma.subtype_ext
  · apply Subtype.ext
    simp only [ha, hb]
  · apply ext_cells
    simp [prefixPath_snoc]

/-- `toSum` undoes `ofSum`. -/
lemma toSum_ofSum (ns : NordicSquare n) (x : ({c : Cell n // ns.Valley c}) ⊕ EdgePaths ns) :
    toSum ns (ofSum ns x) = x := by
  rcases x with ⟨c, hv⟩ | ⟨e, ⟨q, hq⟩⟩
  · exact toSum_valleyPath ns c hv
  · obtain ⟨⟨a, b⟩, hadj, hlt⟩ := e
    exact toSum_snoc ns q a b (getLast_eq_of_getLast?_eq_some q hq) hadj hlt

/-- The last-step decomposition bijection. -/
noncomputable def decompEquiv (ns : NordicSquare n) :
    ns.UphillPath ≃ (({c : Cell n // ns.Valley c}) ⊕ EdgePaths ns) where
  toFun := toSum ns
  invFun := ofSum ns
  left_inv := ofSum_toSum ns
  right_inv := toSum_ofSum ns

end Submission.Obl.paths_decomp

theorem Submission.paths_decomp : ∀ (n : ℕ+) (ns : Imo2022P6.NordicSquare ↑n), Nat.card (Imo2022P6.NordicSquare.UphillPath ns) = Nat.card {c : Imo2022P6.Cell ↑n // Imo2022P6.NordicSquare.Valley ns c} + Nat.card (Sigma fun e : {p : Imo2022P6.Cell ↑n × Imo2022P6.Cell ↑n // Imo2022P6.Adjacent p.1 p.2 ∧ (ns p.1 : ℕ) < (ns p.2 : ℕ)} => {q : Imo2022P6.NordicSquare.UphillPath ns // q.cells.getLast? = some e.1.1}) := by
  intro n ns
  haveI hfin : Finite (ns.UphillPath) := Submission.paths_finite n ns
  have h := Nat.card_congr (Submission.Obl.paths_decomp.decompEquiv ns)
  rw [Nat.card_sum] at h
  exact h
