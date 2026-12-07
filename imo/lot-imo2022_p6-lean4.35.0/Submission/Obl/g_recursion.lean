import Mathlib
import ChallengeDeps
import Submission.Obl.lower_bound
set_option linter.unusedVariables false

/-!
# `Submission.g_recursion`

Lemma 2 of the proof of `Submission.good_card`: for a non-valley cell `c`, the
number of uphill paths ending at `c` equals the number of uphill paths ending at
one of the smaller neighbours of `c`.

The proof is a bijection.  A path ending at a non-valley `c` has at least two
cells: deleting its last cell leaves an uphill path ending at the penultimate
cell `d`, which is adjacent to `c` and carries a smaller number.  Conversely,
given a smaller neighbour `d` of `c` and a path ending at `d`, appending `c`
gives a path ending at `c` (`Submission.Obl.lower_bound.snoc`).  The two
constructions are mutually inverse (on cell lists they are `List.dropLast` and
`List.dropLast ++ [c]`), so they give an equivalence of the two types and
`Nat.card_congr` transfers the cardinalities.

Helper declarations are in `namespace Submission.Obl.g_recursion`.
-/

open Imo2022P6

namespace Submission.Obl.g_recursion

variable {n : ℕ} {ns : NordicSquare n} {c : Cell n}

/-! ### Extensionality -/

/-- Two uphill paths with the same cells are equal. -/
lemma UphillPath_ext {p q : ns.UphillPath} (h : p.cells = q.cells) : p = q := by
  obtain ⟨pc, pn, pv, pa, pi⟩ := p
  obtain ⟨qc, qn, qv, qa, qi⟩ := q
  simp only at h
  subst h
  rfl

/-! ### The last cell -/

lemma getLast_eq_of_getLast? {q : ns.UphillPath} (hq : q.cells.getLast? = some c)
    (h : q.cells ≠ []) : q.cells.getLast h = c := by
  have h' := List.getLast?_eq_getLast_of_ne_nil h
  rw [h'] at hq
  exact Option.some.inj hq

/-- A non-valley cell is not the last cell of a one-term uphill path, so a path
ending at it has at least two cells. -/
lemma two_le_length_of_getLast? {q : ns.UphillPath} (hq : q.cells.getLast? = some c)
    (hcv : ¬ ns.Valley c) : 2 ≤ q.cells.length := by
  rcases Nat.lt_or_ge q.cells.length 2 with h | h
  · have hpos := List.length_pos_of_ne_nil q.nonempty
    have h1 : q.cells.length = 1 := by omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
    have hac : a = c := by
      have hh := hq
      rw [ha] at hh
      simpa using hh
    have hva : ns.Valley a := by
      simpa [ha] using q.first_valley
    exact absurd (hac ▸ hva) hcv
  · omega

lemma dropLast_ne_nil_of_two_le {α : Type*} {l : List α} (h : 2 ≤ l.length) :
    l.dropLast ≠ [] := by
  match l with
  | [] => simp at h
  | [_] => simp at h
  | _ :: _ :: _ => simp [List.dropLast_cons_cons]

lemma dropLast_append_last_eq {α : Type*} {l : List α} {a : α} (h : l.getLast? = some a) :
    l.dropLast ++ [a] = l := by
  refine List.dropLast_append_getLast? a ?_
  rw [h]
  simp

lemma mem_getLast?_dropLast {α : Type*} {l : List α} (hne : l.dropLast ≠ []) :
    l.dropLast.getLast hne ∈ l.dropLast.getLast? := by
  rw [List.getLast?_eq_getLast_of_ne_nil hne]
  simp

lemma adjacent_last_dropLast {q : ns.UphillPath} (hq : q.cells.getLast? = some c)
    (hne : q.cells.dropLast ≠ []) :
    Adjacent (q.cells.dropLast.getLast hne) c := by
  have hdecomp : q.cells.dropLast ++ [c] = q.cells := dropLast_append_last_eq hq
  have h := (List.isChain_append.mp (by rw [hdecomp]; exact q.adjacent)).2.2
  exact h _ (mem_getLast?_dropLast hne) c (by simp)

lemma lt_last_dropLast {q : ns.UphillPath} (hq : q.cells.getLast? = some c)
    (hne : q.cells.dropLast ≠ []) :
    (ns (q.cells.dropLast.getLast hne) : ℕ) < (ns c : ℕ) := by
  have hdecomp : q.cells.dropLast ++ [c] = q.cells := dropLast_append_last_eq hq
  have h := (List.isChain_append.mp (by rw [hdecomp]; exact q.increasing)).2.2
  exact h _ (mem_getLast?_dropLast hne) c (by simp)

/-! ### The prefix path -/

/-- Delete the last cell of an uphill path with at least two cells. -/
def dropLastPath (ns : NordicSquare n) (q : ns.UphillPath) (hne : q.cells.dropLast ≠ []) :
    ns.UphillPath where
  cells := q.cells.dropLast
  nonempty := hne
  first_valley := by
    simpa [List.head_dropLast] using q.first_valley
  adjacent := by
    have h := List.dropLast_append_getLast (l := q.cells) q.nonempty
    have hadj := q.adjacent
    rw [← h] at hadj
    exact hadj.left_of_append
  increasing := by
    have h := List.dropLast_append_getLast (l := q.cells) q.nonempty
    have hinc := q.increasing
    rw [← h] at hinc
    exact hinc.left_of_append

lemma dropLastPath_cells (ns : NordicSquare n) (q : ns.UphillPath) (hne : q.cells.dropLast ≠ []) :
    (dropLastPath ns q hne).cells = q.cells.dropLast := rfl

lemma dropLastPath_getLast? (ns : NordicSquare n) (q : ns.UphillPath)
    (hne : q.cells.dropLast ≠ []) :
    (dropLastPath ns q hne).cells.getLast? = some (q.cells.dropLast.getLast hne) := by
  rw [dropLastPath_cells, List.getLast?_eq_getLast_of_ne_nil hne]

/-! ### The two directions -/

/-- Split a path ending at a non-valley `c` into its penultimate cell and the
prefix ending there. -/
noncomputable def toSigma (ns : NordicSquare n) (c : Cell n) (hcv : ¬ ns.Valley c)
    (x : {q : ns.UphillPath // q.cells.getLast? = some c}) :
    Sigma fun d : {d : Cell n // Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ)} =>
      {q : ns.UphillPath // q.cells.getLast? = some d.1} :=
  let hne := dropLast_ne_nil_of_two_le (two_le_length_of_getLast? x.2 hcv)
  ⟨⟨x.1.cells.dropLast.getLast hne,
    Submission.Obl.lower_bound.adjacent_symm (adjacent_last_dropLast x.2 hne),
    lt_last_dropLast x.2 hne⟩,
   ⟨dropLastPath ns x.1 hne, dropLastPath_getLast? ns x.1 hne⟩⟩

/-- Append a smaller neighbour `d`'s path to `c`. -/
noncomputable def ofSigma (ns : NordicSquare n) (c : Cell n) (hcv : ¬ ns.Valley c)
    (y : Sigma fun d : {d : Cell n // Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ)} =>
      {q : ns.UphillPath // q.cells.getLast? = some d.1}) :
    {q : ns.UphillPath // q.cells.getLast? = some c} :=
  ⟨Submission.Obl.lower_bound.snoc ns y.2.1 y.1.1 c
      (getLast_eq_of_getLast? y.2.2 y.2.1.nonempty)
      (Submission.Obl.lower_bound.adjacent_symm y.1.2.1) y.1.2.2,
   Submission.Obl.lower_bound.snoc_getLast? ns y.2.1 y.1.1 c
      (getLast_eq_of_getLast? y.2.2 y.2.1.nonempty)
      (Submission.Obl.lower_bound.adjacent_symm y.1.2.1) y.1.2.2⟩

lemma ofSigma_val (ns : NordicSquare n) (c : Cell n) (hcv : ¬ ns.Valley c)
    (y : Sigma fun d : {d : Cell n // Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ)} =>
      {q : ns.UphillPath // q.cells.getLast? = some d.1}) :
    (ofSigma ns c hcv y).1 = Submission.Obl.lower_bound.snoc ns y.2.1 y.1.1 c
      (getLast_eq_of_getLast? y.2.2 y.2.1.nonempty)
      (Submission.Obl.lower_bound.adjacent_symm y.1.2.1) y.1.2.2 := rfl

lemma toSigma_fst_val (ns : NordicSquare n) (c : Cell n) (hcv : ¬ ns.Valley c)
    (x : {q : ns.UphillPath // q.cells.getLast? = some c}) :
    (toSigma ns c hcv x).1.1 =
      x.1.cells.dropLast.getLast
        (dropLast_ne_nil_of_two_le (two_le_length_of_getLast? x.2 hcv)) := rfl

lemma toSigma_snd_val (ns : NordicSquare n) (c : Cell n) (hcv : ¬ ns.Valley c)
    (x : {q : ns.UphillPath // q.cells.getLast? = some c}) :
    (toSigma ns c hcv x).2.1 =
      dropLastPath ns x.1
        (dropLast_ne_nil_of_two_le (two_le_length_of_getLast? x.2 hcv)) := rfl

/-! ### The round trips -/

lemma ofSigma_toSigma (ns : NordicSquare n) (c : Cell n) (hcv : ¬ ns.Valley c)
    (x : {q : ns.UphillPath // q.cells.getLast? = some c}) :
    ofSigma ns c hcv (toSigma ns c hcv x) = x := by
  obtain ⟨q, hq⟩ := x
  apply Subtype.ext
  apply UphillPath_ext
  show q.cells.dropLast ++ [c] = q.cells
  rw [dropLast_append_last_eq hq]

lemma toSigma_ofSigma_fst (ns : NordicSquare n) (c : Cell n) (hcv : ¬ ns.Valley c)
    (y : Sigma fun d : {d : Cell n // Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ)} =>
      {q : ns.UphillPath // q.cells.getLast? = some d.1}) :
    (toSigma ns c hcv (ofSigma ns c hcv y)).1.1 = y.1.1 := by
  obtain ⟨⟨d, hadj, hlt⟩, ⟨q, hq⟩⟩ := y
  show (q.cells ++ [c]).dropLast.getLast _ = d
  exact (List.getLast_congr _ q.nonempty (by simp)).trans (getLast_eq_of_getLast? hq q.nonempty)

lemma toSigma_ofSigma_snd (ns : NordicSquare n) (c : Cell n) (hcv : ¬ ns.Valley c)
    (y : Sigma fun d : {d : Cell n // Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ)} =>
      {q : ns.UphillPath // q.cells.getLast? = some d.1}) :
    (toSigma ns c hcv (ofSigma ns c hcv y)).2.1 = y.2.1 := by
  obtain ⟨⟨d, hadj, hlt⟩, ⟨q, hq⟩⟩ := y
  apply UphillPath_ext
  show (q.cells ++ [c]).dropLast = q.cells
  simp

/-- Equality of dependent pairs from equality of both components. -/
lemma sigma_mk_eq_of {d₁ d₂ : {d : Cell n // Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ)}}
    {q₁ : {q : ns.UphillPath // q.cells.getLast? = some d₁.1}}
    {q₂ : {q : ns.UphillPath // q.cells.getLast? = some d₂.1}}
    (hd : d₁.1 = d₂.1) (hq : q₁.1 = q₂.1) :
    (⟨d₁, q₁⟩ : Sigma fun d : {d : Cell n // Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ)} =>
      {q : ns.UphillPath // q.cells.getLast? = some d.1}) = ⟨d₂, q₂⟩ := by
  have hd' : d₁ = d₂ := Subtype.ext hd
  subst hd'
  rw [Subtype.ext hq]

lemma toSigma_ofSigma (ns : NordicSquare n) (c : Cell n) (hcv : ¬ ns.Valley c)
    (y : Sigma fun d : {d : Cell n // Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ)} =>
      {q : ns.UphillPath // q.cells.getLast? = some d.1}) :
    toSigma ns c hcv (ofSigma ns c hcv y) = y := by
  obtain ⟨⟨d, hadj, hlt⟩, ⟨q, hq⟩⟩ := y
  show toSigma ns c hcv (ofSigma ns c hcv ⟨⟨d, hadj, hlt⟩, ⟨q, hq⟩⟩) =
    ⟨⟨d, hadj, hlt⟩, ⟨q, hq⟩⟩
  exact sigma_mk_eq_of
    (toSigma_ofSigma_fst ns c hcv ⟨⟨d, hadj, hlt⟩, ⟨q, hq⟩⟩)
    (toSigma_ofSigma_snd ns c hcv ⟨⟨d, hadj, hlt⟩, ⟨q, hq⟩⟩)

/-- The number of uphill paths ending at a non-valley cell is the number of
uphill paths ending at its smaller neighbours. -/
noncomputable def equivEnding (ns : NordicSquare n) (c : Cell n) (hcv : ¬ ns.Valley c) :
    {q : ns.UphillPath // q.cells.getLast? = some c} ≃
      (Sigma fun d : {d : Cell n // Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ)} =>
        {q : ns.UphillPath // q.cells.getLast? = some d.1}) where
  toFun := toSigma ns c hcv
  invFun := ofSigma ns c hcv
  left_inv := ofSigma_toSigma ns c hcv
  right_inv := toSigma_ofSigma ns c hcv

end Submission.Obl.g_recursion

theorem Submission.g_recursion : ∀ (n : ℕ+) (ns : Imo2022P6.NordicSquare ↑n) (c : Imo2022P6.Cell ↑n), ¬ Imo2022P6.NordicSquare.Valley ns c → Nat.card {q : Imo2022P6.NordicSquare.UphillPath ns // q.cells.getLast? = some c} = Nat.card (Sigma fun d : {d : Imo2022P6.Cell ↑n // Imo2022P6.Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ)} => {q : Imo2022P6.NordicSquare.UphillPath ns // q.cells.getLast? = some d.1}) := by
  intro n ns c hcv
  exact Nat.card_congr (Submission.Obl.g_recursion.equivEnding ns c hcv)
