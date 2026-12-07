module

public import Mathlib
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Comparison

open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix

/-- Finiteness in the first possible nonzero degree, via the surjection from
integral singular homology onto the group of based cubical classes. -/
public theorem Submission.Hurewicz.finiteFirstGroupThroughSix :
    ∀ (n : ℕ) (X : TopCat.{0}) (x : X), 4 ≤ n → n ≤ 6 → SimplyConnectedSpace X →
      (∀ i : ℕ, 2 ≤ i → i < n → Subsingleton (HomotopyGroup.Pi i X x)) →
      Finite (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).homology n) →
      Finite (HomotopyGroup.Pi n X x) := by
  intro n X x h₄ h₆ hsc hπ hH
  have : Subsingleton (HomotopyGroup.Pi 2 X x) := hπ 2 (by decide) (by omega)
  have : Subsingleton (HomotopyGroup.Pi 3 X x) := hπ 3 (by decide) (by omega)
  interval_cases n
  · exact finitePiFour x
  · have := hπ 4 (by decide) (by decide)
    exact finitePiFive x
  · have := hπ 4 (by decide) (by decide)
    have := hπ 5 (by decide) (by decide)
    exact finitePiSix x
