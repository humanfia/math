import Mathlib
import ChallengeDeps
import Submission.Obl.lower_bound
set_option linter.unusedVariables false

/-!
# `Submission.g_one`

Under the second Good condition (a cell with both a larger and a smaller
neighbour has a unique smaller neighbour), and given the recursion for
non-valleys, every cell with a larger neighbour is the last cell of exactly one
uphill path.

The proof is Lemma 3 of the parent's proof, by strong induction on the value
`ns c` of the cell:

* if `c` is a valley, the only uphill path ending at `c` is the singleton
  `[c]` (a longer path would have a penultimate cell adjacent to `c` carrying a
  smaller value, contradicting the valley condition), so `g(c) = 1`;
* otherwise the recursion expresses `g(c)` as the cardinality of the sigma type
  over the smaller neighbours `d` of `c` of the paths ending at `d`; the second
  Good condition makes that index type a singleton `{d₀}`, so `g(c) = g(d₀)`,
  and `g(d₀) = 1` by the induction hypothesis applied at the smaller value
  `ns d₀ < ns c`.

Helper declarations live in `namespace Submission.Obl.g_one`; the last-step
machinery of `Submission.Obl.lower_bound` (accepted into lib as `o001`) is
imported rather than reproved.
-/

open Imo2022P6

namespace Submission.Obl.g_one

variable {n : ℕ}

/-- Two uphill paths with the same list of cells are equal (the remaining
fields are propositions). -/
lemma UphillPath_ext {ns : NordicSquare n} {p q : ns.UphillPath}
    (h : p.cells = q.cells) : p = q := by
  cases p with
  | mk cells nonempty fv adj inc =>
    cases q with
    | mk cells' nonempty' fv' adj' inc' =>
      simp only at h
      cases h
      rfl

/-- An uphill path ending at a valley consists of that valley alone. -/
lemma cells_eq_singleton_of_valley {ns : NordicSquare n} {c : Cell n}
    (hv : ns.Valley c) {p : ns.UphillPath} (hlast : p.cells.getLast? = some c) :
    p.cells = [c] := by
  have hsplit : p.cells.dropLast ++ [c] = p.cells :=
    List.dropLast_append_getLast? c (by rw [hlast]; simp)
  by_contra hne
  have hd : p.cells.dropLast ≠ [] := by
    intro h
    apply hne
    rw [← hsplit, h]
    rfl
  obtain ⟨a, ha⟩ : ∃ a, a = p.cells.dropLast.getLast hd := ⟨_, rfl⟩
  have hamem : a ∈ p.cells.dropLast.getLast? := by
    rw [List.getLast?_eq_getLast_of_ne_nil hd]
    simp [ha]
  have hchain : (p.cells.dropLast ++ [c]).IsChain Adjacent := by
    rw [hsplit]; exact p.adjacent
  rw [List.isChain_append] at hchain
  obtain ⟨-, -, hall⟩ := hchain
  have hadj : Adjacent a c := by
    have h := hall a hamem c (by simp)
    simpa using h
  have hinc : (p.cells.dropLast ++ [c]).IsChain
      (fun x y => (ns x : ℕ) < (ns y : ℕ)) := by
    rw [hsplit]; exact p.increasing
  rw [List.isChain_append] at hinc
  obtain ⟨-, -, hinall⟩ := hinc
  have hlt : (ns a : ℕ) < (ns c : ℕ) := by
    have h := hinall a hamem c (by simp)
    simpa using h
  have hgt : (ns c : ℕ) < (ns a : ℕ) :=
    hv a (by simpa [Adjacent, Nat.dist_comm, Nat.add_comm] using hadj)
  omega

/-- At a valley, exactly one uphill path ends there: the singleton. -/
lemma card_one_of_valley {ns : NordicSquare n} {c : Cell n} (hv : ns.Valley c) :
    Nat.card {q : ns.UphillPath // q.cells.getLast? = some c} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · refine ⟨fun p q => ?_⟩
    have hp : p.1.cells = [c] := cells_eq_singleton_of_valley hv p.2
    have hq : q.1.cells = [c] := cells_eq_singleton_of_valley hv q.2
    exact Subtype.ext (UphillPath_ext (by rw [hp, hq]))
  · exact ⟨⟨Submission.Obl.lower_bound.valleyPath ns c hv,
      by simp [Submission.Obl.lower_bound.valleyPath]⟩⟩

/-- A sigma type over a singleton index type has the cardinality of the single
fibre. -/
lemma card_sigma_unique {α : Type*} {P : α → Prop} {F : α → Type*}
    {a0 : α} (h0 : P a0) (hun : ∀ a, P a → a = a0) :
    Nat.card (Sigma fun a : {a // P a} => F a.1) = Nat.card (F a0) := by
  let e : (Sigma fun a : {a // P a} => F a.1) ≃ F a0 :=
    { toFun := fun x => (hun x.1.1 x.1.2) ▸ x.2
      invFun := fun x => ⟨⟨a0, h0⟩, x⟩
      left_inv := by
        rintro ⟨⟨a, ha⟩, y⟩
        have h : a = a0 := hun a ha
        subst h
        simp
      right_inv := by
        intro y
        have h : a0 = a0 := hun a0 h0
        simp }
  exact Nat.card_congr e

end Submission.Obl.g_one

theorem Submission.g_one : ∀ (n : ℕ+) (ns : Imo2022P6.NordicSquare ↑n), (∀ (c : Imo2022P6.Cell ↑n), ¬ Imo2022P6.NordicSquare.Valley ns c → Nat.card {q : Imo2022P6.NordicSquare.UphillPath ns // q.cells.getLast? = some c} = Nat.card (Sigma fun d : {d : Imo2022P6.Cell ↑n // Imo2022P6.Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ)} => {q : Imo2022P6.NordicSquare.UphillPath ns // q.cells.getLast? = some d.1})) → (∀ (c : Imo2022P6.Cell ↑n), (∃ c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c : ℕ) < (ns c' : ℕ)) → (∃ c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ)) → ∃! c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ)) → ∀ (c : Imo2022P6.Cell ↑n), (∃ c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c : ℕ) < (ns c' : ℕ)) → Nat.card {q : Imo2022P6.NordicSquare.UphillPath ns // q.cells.getLast? = some c} = 1 := by
  intro n ns hrec hG2 c hlarger
  -- Strong induction on the value `ns c`.
  suffices H : ∀ (m : ℕ) (c : Imo2022P6.Cell ↑n), (ns c : ℕ) = m →
      (∃ c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c : ℕ) < (ns c' : ℕ)) →
      Nat.card {q : Imo2022P6.NordicSquare.UphillPath ns // q.cells.getLast? = some c} = 1 from
    H (ns c : ℕ) c rfl hlarger
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hcm hlarger
    by_cases hv : ns.Valley c
    · exact Submission.Obl.g_one.card_one_of_valley hv
    · -- `c` is not a valley, so it has a smaller neighbour.
      have hv' : ∃ c' : Imo2022P6.Cell ↑n,
          Imo2022P6.Adjacent c c' ∧ ¬ (ns c : ℕ) < (ns c' : ℕ) := by
        simpa [Imo2022P6.NordicSquare.Valley] using hv
      obtain ⟨c', hadj, hle⟩ := hv'
      have hne : c' ≠ c := by
        intro h
        subst h
        simp [Imo2022P6.Adjacent] at hadj
      have hlt : (ns c' : ℕ) < (ns c : ℕ) := by
        have h1 : (ns c' : ℕ) ≤ (ns c : ℕ) := not_lt.1 hle
        have h2 : (ns c' : ℕ) ≠ (ns c : ℕ) := by
          intro h
          exact hne (ns.injective (Subtype.ext h))
        omega
      have hsmall : ∃ d : Imo2022P6.Cell ↑n,
          Imo2022P6.Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ) := ⟨c', hadj, hlt⟩
      -- The second Good condition gives the unique smaller neighbour `d₀`.
      obtain ⟨d0, hd0P, hd0uniq⟩ := hG2 c hlarger hsmall
      -- The recursion turns `g c` into the sigma over smaller neighbours, whose
      -- index type is the singleton `{d₀}`.
      rw [hrec c hv]
      rw [Submission.Obl.g_one.card_sigma_unique
        (P := fun d : Imo2022P6.Cell ↑n =>
          Imo2022P6.Adjacent c d ∧ (ns d : ℕ) < (ns c : ℕ))
        (F := fun d => {q : Imo2022P6.NordicSquare.UphillPath ns // q.cells.getLast? = some d})
        (a0 := d0) hd0P hd0uniq]
      -- Induction hypothesis at the smaller value `ns d₀`, whose larger
      -- neighbour is `c`.
      exact ih (ns d0 : ℕ) (by omega) d0 rfl
        ⟨c, by simpa [Imo2022P6.Adjacent, Nat.dist_comm, Nat.add_comm] using hd0P.1,
          hd0P.2⟩
