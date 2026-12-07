import Submission.Tower.ExplicitPrimeFamily.Block00
import Submission.Tower.ExplicitPrimeFamily.Block01
import Submission.Tower.ExplicitPrimeFamily.Block02
import Submission.Tower.ExplicitPrimeFamily.Block03
import Submission.Tower.ExplicitPrimeFamily.Block04
import Submission.Tower.ExplicitPrimeFamily.Block05
import Submission.Tower.ExplicitPrimeFamily.Block06
import Submission.Tower.ExplicitPrimeFamily.Block07
import Submission.Tower.ExplicitPrimeFamily.Block08
import Submission.Tower.ExplicitPrimeFamily.Block09
import Submission.Tower.ExplicitPrimeFamily.Block10
import Submission.Tower.ExplicitPrimeFamily.Block11
import Submission.Tower.ExplicitPrimeFamily.Block12
import Submission.Tower.ExplicitPrimeFamily.Block13
import Submission.Tower.ExplicitPrimeFamily.Block14
import Submission.Tower.ExplicitPrimeFamily.Block15
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace Submission.Tower.ExplicitPrimeFamily

set_option maxRecDepth 100000

/--
A fixed certificate replacing any quantitative prime-number theorem.  These
are 1605 rational primes congruent to one modulo three.  Only the checked
facts below are used later.
-/
def ell : ℕ := 1605

def primes : List ℕ :=
    Block00.values ++
    Block01.values ++
    Block02.values ++
    Block03.values ++
    Block04.values ++
    Block05.values ++
    Block06.values ++
    Block07.values ++
    Block08.values ++
    Block09.values ++
    Block10.values ++
    Block11.values ++
    Block12.values ++
    Block13.values ++
    Block14.values ++
    Block15.values

theorem primes_length : primes.length = ell := by
  decide

private theorem certified_append {l₁ l₂ : List ℕ}
    (h₁ : ∀ p ∈ l₁, p.Prime ∧ p % 3 = 1)
    (h₂ : ∀ p ∈ l₂, p.Prime ∧ p % 3 = 1) :
    ∀ p ∈ l₁ ++ l₂, p.Prime ∧ p % 3 = 1 := by
  intro p hp
  rw [List.mem_append] at hp
  exact hp.elim (h₁ p) (h₂ p)

theorem primes_certified :
    ∀ p ∈ primes, p.Prime ∧ p % 3 = 1 := by
  simpa only [primes, List.append_assoc] using
    (certified_append Block00.certified (certified_append Block01.certified (certified_append Block02.certified (certified_append Block03.certified (certified_append Block04.certified (certified_append Block05.certified (certified_append Block06.certified (certified_append Block07.certified (certified_append Block08.certified (certified_append Block09.certified (certified_append Block10.certified (certified_append Block11.certified (certified_append Block12.certified (certified_append Block13.certified (certified_append Block14.certified Block15.certified)))))))))))))))

theorem primes_isChain : primes.IsChain (· < ·) := by
  decide

theorem primes_nodup : primes.Nodup :=
  primes_isChain.pairwise.nodup

theorem primes_nonempty : primes ≠ [] := by
  decide

theorem primes_getLast : primes.getLast primes_nonempty = 29881 := by
  decide

/-- The fixed prime family, indexed by the precise type expected by
`proposition_3_2`. -/
def r (i : Fin ell) : ℕ :=
  primes.get (Fin.cast primes_length.symm i)

theorem r_prime (i : Fin ell) : (r i).Prime :=
  (primes_certified (r i) (List.get_mem primes _)).1

theorem r_mod_three (i : Fin ell) : r i % 3 = 1 :=
  (primes_certified (r i) (List.get_mem primes _)).2

theorem r_lt_two_pow_fifteen (i : Fin ell) : r i < 32768 := by
  have hpair : primes.Pairwise (· ≤ ·) :=
    primes_isChain.pairwise.imp fun h ↦ Nat.le_of_lt h
  calc
    r i ≤ primes.getLast primes_nonempty :=
      hpair.rel_getLast (List.get_mem primes _)
    _ = 29881 := primes_getLast
    _ < 32768 := by decide

theorem r_injective : Function.Injective r := by
  intro i j hij
  have hcast :
      Fin.cast primes_length.symm i = Fin.cast primes_length.symm j := by
    apply primes_nodup.injective_get
    exact hij
  apply Fin.ext
  have hv :
      (Fin.cast primes_length.symm i).val =
        (Fin.cast primes_length.symm j).val :=
    congrArg (fun x : Fin primes.length ↦ x.val) hcast
  exact hv

theorem ell_eq : ell = 1605 := rfl

theorem ell_pos : 0 < ell := by norm_num [ell]

end Submission.Tower.ExplicitPrimeFamily
