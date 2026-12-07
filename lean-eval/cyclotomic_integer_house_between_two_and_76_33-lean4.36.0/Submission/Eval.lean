import Submission.PeriodEnergy

namespace Eval

open Submission.PeriodEnergy

def positiveResidues (p k : ℕ) [NeZero p] : List (ZMod p) :=
  (List.range k).map fun r => r + 1

def symmetrize (p : ℕ) [NeZero p] (l : List (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter fun r => r ∈ l ∨ -r ∈ l

def candidates (p k : ℕ) [NeZero p] : List (Finset (ZMod p)) :=
  (positiveResidues p k).sublists.flatMap fun l =>
    [symmetrize p l, insert 0 (symmetrize p l)]

def thresholdBool (p : ℕ) [NeZero p] (S : Finset (ZMod p)) : Bool :=
  let k := S.card
  decide ((1089 : ℤ) * ((((p * additiveEnergy S : ℕ) : ℤ)) - (k ^ 4 : ℕ)) <
    5776 * ((k : ℤ) * ((p : ℤ) - k)))

def check (p : ℕ) [NeZero p] (cards : List ℕ) (S : Finset (ZMod p)) : Bool :=
  !(cards.any fun k => decide (S.card = k)) ||
    !thresholdBool p S || decide ((nonzeroDilationOrbit S).card ≤ 4)

def convolutionCounts (p : ℕ) [NeZero p] (S : Finset (ZMod p)) :
    ℕ → List ℕ
  | 0 => 1 :: List.replicate (p - 1) 0
  | k + 1 =>
      let previous := convolutionCounts p S k
      (List.range p).map fun r =>
        ∑ s ∈ S, previous.getD ((r : ZMod p) - s).val 0

def convolutionEnergy (p k : ℕ) [NeZero p] (S : Finset (ZMod p)) : ℕ :=
  (convolutionCounts p S k).foldl (fun total x => total + x ^ 2) 0

def higherThresholdBool (p k : ℕ) [NeZero p]
    (S : Finset (ZMod p)) : Bool :=
  let d := 2 * k - 2
  decide (((33 ^ d : ℕ) : ℤ) *
      ((((p * convolutionEnergy p k S : ℕ) : ℤ)) - (S.card ^ (2 * k) : ℕ)) <
    ((76 ^ d : ℕ) : ℤ) *
      ((((p * S.card : ℕ) : ℤ)) - (S.card ^ 2 : ℕ)))

def higherCheck (p k : ℕ) [NeZero p] (cards : List ℕ)
    (S : Finset (ZMod p)) : Bool :=
  !(cards.any fun d => decide (S.card = d)) ||
    !higherThresholdBool p k S || decide ((nonzeroDilationOrbit S).card ≤ 4)

def badFourthEleven : List (Finset (ZMod 11)) :=
  (candidates 11 5).filter fun S =>
    [4, 5, 6, 7].any fun k => decide (S.card = k) &&
      thresholdBool 11 S && decide (4 < (nonzeroDilationOrbit S).card)

#eval badFourthEleven.length
#eval badFourthEleven.map fun S =>
  ((List.range 11).map fun r => decide ((r : ZMod 11) ∈ S),
    S.card, additiveEnergy S,
    (nonzeroDilationOrbit S).card)

#eval (List.range 9).map fun j =>
  let k := j + 3
  (k, (candidates 11 5).all (higherCheck 11 k [4, 5, 6, 7]))

end Eval
