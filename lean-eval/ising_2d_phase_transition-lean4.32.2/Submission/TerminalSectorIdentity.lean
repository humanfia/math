import Submission.TerminalCoefficientSquare
import Submission.TerminalHomology
import Submission.TerminalPfaffianExpansion
import Submission.TerminalSectorBounds

open scoped BigOperators

namespace Submission.TerminalSectorIdentity

open LeanEval.Analysis.IsingPhaseTransition
open Submission.Helpers Submission.TerminalCanonicalExpansion
open Submission.TerminalCentralForm Submission.TerminalCentralPfaffian
open Submission.TerminalCoefficientSquare Submission.TerminalHomology
open Submission.TerminalDividedExpansion
open Submission.TerminalMatching Submission.TerminalMatchingExterior
open Submission.TerminalMatchingSquare Submission.TerminalMatrix
open Submission.TerminalPfaffianExpansion Submission.TerminalSectorBounds
open Submission.TorusChains Submission.TorusSectors

variable {L : ℕ} [NeZero L]

def sectorChain (a b : Fin 2) : FinChain L :=
  fun e =>
    sectorBit a * horizontalLoop e +
      sectorBit b * verticalLoop e

def sectorRepresentative
    (a b : Fin 2) : Finset (IsingBond L) :=
  bondSetOfChain (sectorChain a b)

noncomputable def sectorMatchingSign
    (L : ℕ) [NeZero L] (a b : Fin 2) : ℝ :=
  matchingCoefficient (sectorRepresentative (L := L) a b)

noncomputable def signedSectorWeight
    (L : ℕ) [NeZero L] (t : ℝ)
    (a b : Fin 2) : ℝ :=
  sectorMatchingSign L a b * sectorPolynomial L a b t

theorem isCycle_sectorChain
    (a b : Fin 2) :
    IsCycle (sectorChain (L := L) a b) := by
  intro p
  simp only [IsCycle, horizontalPart, verticalPart, sectorChain,
    horizontalLoop, verticalLoop]
  have hself (x : Bit) : x + x = 0 := by
    exact CharTwo.add_self_eq_zero x
  by_cases hx : p.2 = 0 <;>
    by_cases hy : p.1 = 0 <;>
      simp [hx, hy, hself]
  all_goals
    simpa [add_assoc] using
      CharTwo.add_self_eq_zero (sectorBit a + sectorBit b)

theorem horizontalWinding_sectorChain
    (a b : Fin 2) :
    horizontalWinding (sectorChain (L := L) a b) =
      sectorBit a := by
  simp [horizontalWinding, horizontalPart, sectorChain,
    horizontalLoop, verticalLoop]

theorem verticalWinding_sectorChain
    (a b : Fin 2) :
    verticalWinding (sectorChain (L := L) a b) =
      sectorBit b := by
  simp [verticalWinding, verticalPart, sectorChain,
    horizontalLoop, verticalLoop]

theorem sectorRepresentative_even
    (a b : Fin 2) :
    IsEvenSubgraph (sectorRepresentative (L := L) a b) := by
  rw [← isCycle_pulledChain_iff,
    sectorRepresentative, pulledChain_bondSetOfChain]
  exact isCycle_sectorChain a b

theorem horizontalParity_sectorRepresentative
    (a b : Fin 2) :
    horizontalParity (sectorRepresentative (L := L) a b) = a := by
  apply (ZMod.finEquiv 2).injective
  change
    sectorBit (horizontalParity (sectorRepresentative (L := L) a b)) =
      sectorBit a
  rw [← horizontalWinding_pulledChain,
    sectorRepresentative, pulledChain_bondSetOfChain,
    horizontalWinding_sectorChain]

theorem verticalParity_sectorRepresentative
    (a b : Fin 2) :
    verticalParity (sectorRepresentative (L := L) a b) = b := by
  apply (ZMod.finEquiv 2).injective
  change
    sectorBit (verticalParity (sectorRepresentative (L := L) a b)) =
      sectorBit b
  rw [← verticalWinding_pulledChain,
    sectorRepresentative, pulledChain_bondSetOfChain,
    verticalWinding_sectorChain]

theorem matchingCoefficient_eq_sectorMatchingSign
    {A : Finset (IsingBond L)} (hA : IsEvenSubgraph A)
    (hL : 3 ≤ L) :
    matchingCoefficient A =
      sectorMatchingSign L (horizontalParity A) (verticalParity A) := by
  rw [sectorMatchingSign]
  apply matchingCoefficient_eq_of_sector_eq
    hA (sectorRepresentative_even _ _)
  · exact (horizontalParity_sectorRepresentative _ _).symm
  · exact (verticalParity_sectorRepresentative _ _).symm
  · exact hL

@[simp]
theorem sectorMatchingSign_sq
    (a b : Fin 2) :
    sectorMatchingSign L a b ^ 2 = 1 := by
  exact matchingCoefficient_sq
    (sectorRepresentative (L := L) a b)
    (sectorRepresentative_even a b)

@[simp]
theorem abs_sectorMatchingSign
    (a b : Fin 2) :
    |sectorMatchingSign L a b| = 1 := by
  have hsq := sectorMatchingSign_sq (L := L) a b
  nlinarith [sq_abs (sectorMatchingSign L a b),
    abs_nonneg (sectorMatchingSign L a b)]

theorem neg_one_pow_eq_parityFin (n : ℕ) :
    (-1 : ℝ) ^ n =
      if parityFin n = 1 then -1 else 1 := by
  rw [neg_one_pow_eq_pow_mod_two]
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 2 <;>
    simp [parityFin, h]

theorem prod_terminalBondSign_eq_sectorCharacter
    (i : Fin 4) (A : Finset (IsingBond L)) :
    (∏ e ∈ A, terminalBondSign i e) =
      sectorCharacter i (horizontalParity A) (verticalParity A) := by
  rw [prod_terminalBondSign]
  fin_cases i <;>
    simp [twistHorizontal, twistVertical, sectorCharacter,
      horizontalParity, verticalParity, pow_add,
      neg_one_pow_eq_parityFin]

theorem sectorPolynomial_eq_sum_evenBondSet
    (a b : Fin 2) (t : ℝ) :
    sectorPolynomial L a b t =
      ∑ A : EvenBondSet L,
        if horizontalParity A.1 = a ∧ verticalParity A.1 = b then
          t ^ A.1.card
        else 0 := by
  classical
  rw [sectorPolynomial, Finset.powerset_univ]
  let g : Finset (IsingBond L) → ℝ := fun A =>
    if horizontalParity A = a ∧ verticalParity A = b then
      t ^ A.card
    else 0
  calc
    (∑ A : Finset (IsingBond L),
        if IsEvenSubgraph A ∧ horizontalParity A = a ∧
            verticalParity A = b then
          t ^ A.card
        else 0) =
        ∑ A : Finset (IsingBond L),
          if IsEvenSubgraph A then g A else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      by_cases hA : IsEvenSubgraph A <;> simp [g, hA]
    _ = ∑ A ∈
          (Finset.univ : Finset (Finset (IsingBond L))).filter
            IsEvenSubgraph,
          g A := by
      symm
      simpa using
        (Finset.sum_filter IsEvenSubgraph g)
    _ = ∑ A : EvenBondSet L, g A.1 := by
      apply Finset.sum_subtype
      intro A
      simp
    _ = ∑ A : EvenBondSet L,
          if horizontalParity A.1 = a ∧ verticalParity A.1 = b then
            t ^ A.1.card
          else 0 := by
      rfl

theorem centralTerminalCoefficient_eq_sectorTransform
    (i : Fin 4) (t : ℝ) (hL : 3 ≤ L) :
    centralTopCoefficient (L := L)
        (normalizedPower (2 * L ^ 2)
          (centralTerminalForm (L := L) i t)) =
      sectorTransform (signedSectorWeight L t) i := by
  classical
  rw [centralTerminalCoefficient_eq_sum_evenBondSet,
    sectorTransform]
  simp only [signedSectorWeight]
  simp_rw [sectorPolynomial_eq_sum_evenBondSet]
  simp only [Finset.mul_sum]
  let f : Fin 2 → Fin 2 → EvenBondSet L → ℝ :=
    fun a b A =>
      sectorCharacter i a b *
        (sectorMatchingSign L a b *
          if horizontalParity A.1 = a ∧
              verticalParity A.1 = b then
            t ^ A.1.card
          else 0)
  change
    (∑ A : EvenBondSet L,
      t ^ A.1.card *
        (∏ e ∈ A.1, terminalBondSign i e) *
        matchingCoefficient A.1) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ A : EvenBondSet L, f a b A
  have hreorder :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ A : EvenBondSet L, f a b A) =
        ∑ A : EvenBondSet L, ∑ a : Fin 2, ∑ b : Fin 2, f a b A := by
    calc
      _ = ∑ a : Fin 2, ∑ A : EvenBondSet L,
          ∑ b : Fin 2, f a b A := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hreorder]
  apply Finset.sum_congr rfl
  intro A _
  have hm :=
    matchingCoefficient_eq_sectorMatchingSign A.2 hL
  have hs :=
    prod_terminalBondSign_eq_sectorCharacter i A.1
  generalize ha : horizontalParity A.1 = a
  generalize hb : verticalParity A.1 = b
  fin_cases a <;> fin_cases b <;>
    simp [f, ha, hb, hm, hs] <;> ring

theorem abs_signedSectorWeight
    (a b : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    |signedSectorWeight L t a b| =
      sectorPolynomial L a b t := by
  rw [signedSectorWeight, abs_mul, abs_sectorMatchingSign,
    one_mul, abs_of_nonneg (sectorPolynomial_nonneg L a b ht)]

theorem sum_abs_signedSectorWeight
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ a : Fin 2, ∑ b : Fin 2,
        |signedSectorWeight L t a b|) =
      evenSubgraphPolynomial L t := by
  simp_rw [abs_signedSectorWeight _ _ ht]
  exact sum_sectorPolynomial L t

theorem maxTransformAbs_signedSectorWeight_eq
    (t : ℝ) (hL : 3 ≤ L) :
    maxTransformAbs (signedSectorWeight L t) =
      max
        |centralTopCoefficient (L := L)
          (normalizedPower (2 * L ^ 2)
            (centralTerminalForm (L := L) 0 t))|
        (max
          |centralTopCoefficient (L := L)
            (normalizedPower (2 * L ^ 2)
              (centralTerminalForm (L := L) 1 t))|
          (max
            |centralTopCoefficient (L := L)
              (normalizedPower (2 * L ^ 2)
                (centralTerminalForm (L := L) 2 t))|
            |centralTopCoefficient (L := L)
              (normalizedPower (2 * L ^ 2)
                (centralTerminalForm (L := L) 3 t))|)) := by
  rw [maxTransformAbs]
  simp_rw [← centralTerminalCoefficient_eq_sectorTransform
    (L := L) (t := t) (hL := hL)]

end Submission.TerminalSectorIdentity
