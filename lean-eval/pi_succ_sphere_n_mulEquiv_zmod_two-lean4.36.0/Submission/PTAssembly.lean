import Mathlib
import Submission.Basepoint
import Submission.BridgeLevel
import Submission.ZModTwoGlue

/-!
# Final algebraic assembly for the Pontryagin--Thom calculation

The geometric development naturally constructs its invariant at the canonical
south-pole basepoint.  This file isolates the two purely algebraic final steps:

* a bijective two-valued invariant shows that the source group has cardinality two,
  and is therefore promoted to a `MulEquiv` without a separate additivity proof;
* the result is transported from the south pole to an arbitrary point of the unit
  sphere using `basepointMulEquiv`.

Thus the remaining geometric target is exactly a value of
`StableSphereClassification n`; no basepoint bookkeeping remains downstream.
-/

noncomputable section

namespace Submission

variable {n : ℕ}

/-- The homotopy group appearing in the theorem, at the canonical south pole. -/
abbrev StableSpherePi (n : ℕ) :=
  HomotopyGroup (Fin (n + 1))
    (UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) (southPole n)

/-- The final output expected from the geometric Pontryagin--Thom argument: a
`ZMod 2`-valued classification together with its injectivity and surjectivity.

It deliberately asks only for a function, not a homomorphism.  A bijection with a
two-element type forces the source group itself to have two elements, after which
the group isomorphism is automatic. -/
structure StableSphereClassification (n : ℕ) where
  invariant : StableSpherePi n → Multiplicative (ZMod 2)
  bijective : Function.Bijective invariant

namespace StableSphereClassification

/-- A bijective two-valued classification forces the source group to have cardinality
two, hence gives the desired group isomorphism.  The resulting equivalence need not
be definitionally the supplied invariant (and the final theorem does not require
that stronger statement). -/
theorem nonempty_mulEquiv (C : StableSphereClassification n) :
    Nonempty (StableSpherePi n ≃* Multiplicative (ZMod 2)) := by
  let e : StableSpherePi n ≃ Multiplicative (ZMod 2) :=
    Equiv.ofBijective C.invariant C.bijective
  have hcard : Nat.card (StableSpherePi n) = 2 := by
    rw [Nat.card_congr e]
    simp
  exact nonempty_mulEquiv_zmodTwo_of_card_eq_two _ hcard

end StableSphereClassification

/-- Once the south-pole Pontryagin--Thom invariant is classified, the theorem at an
arbitrary basepoint follows by the explicit basepoint reflection. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_classification
    (n : ℕ) (C : StableSphereClassification n)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (n + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) := by
  obtain ⟨e⟩ := C.nonempty_mulEquiv
  exact ⟨(basepointMulEquiv (southPole n) x).symm.trans e⟩

end Submission
