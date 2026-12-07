import Submission.Degree41OddProduct

set_option warningAsError false

namespace Degree41TaylorKernel

def multiplyOneAddMonomial (p : Degree41Finite.Trunc) (m : Nat) :
    Degree41Finite.Trunc :=
  Array.ofFn (fun n : Fin Degree41Finite.cutoff =>
    Degree41Finite.coeff p n +
      if m ≤ n then Degree41Finite.coeff p (n - m) else 0)

theorem coeff_multiplyOneAddMonomial (p : Degree41Finite.Trunc) (m n : Nat)
    (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff (multiplyOneAddMonomial p m) n =
      Degree41Finite.coeff p n +
        if m ≤ n then Degree41Finite.coeff p (n - m) else 0 := by
  simp [Degree41Finite.coeff, multiplyOneAddMonomial, Array.getD, hn]

def oddPrefixTruncAux : Nat → Degree41Finite.Trunc
  | 0 => #[1]
  | N + 1 => multiplyOneAddMonomial (oddPrefixTruncAux N) (2 * N + 1)

def oddPrefixTrunc : Degree41Finite.Trunc := oddPrefixTruncAux 71

def extendOddPrefixTrunc (N : Nat) : Nat → Degree41Finite.Trunc →
    Degree41Finite.Trunc
  | 0, p => p
  | k + 1, p =>
      multiplyOneAddMonomial (extendOddPrefixTrunc N k p) (2 * (N + k) + 1)

theorem oddPrefixTruncAux_add (N k : Nat) :
    oddPrefixTruncAux (N + k) =
      extendOddPrefixTrunc N k (oddPrefixTruncAux N) := by
  induction k with
  | zero => simp [extendOddPrefixTrunc]
  | succ k ih =>
      rw [Nat.add_succ, oddPrefixTruncAux, ih]
      rfl

end Degree41TaylorKernel
