import Mathlib

/--
Let $S$ be a set of rational numbers such that whenever $a$ and $b$ are members of $S$, so are $a+b$ and $ab$, and having the property that for every rational number $r$ exactly one of the following three statements is true: \[ r \in S, -r \in S, r = 0. \] Prove that $S$ is the set of all positive rational numbers.
-/
theorem putnam_1962_a6
(S : Set ℚ)
(hSadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
(hSprod : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
(hScond : ∀ r : ℚ, (r ∈ S ∨ -r ∈ S ∨ r = 0) ∧ ¬(r ∈ S ∧ -r ∈ S) ∧ ¬(r ∈ S ∧ r = 0) ∧ ¬(-r ∈ S ∧ r = 0))
: S = { r : ℚ | r > 0 } :=
by
  have hzero_not : (0 : ℚ) ∉ S := by
    intro h0
    exact (hScond (0 : ℚ)).2.2.1 ⟨h0, rfl⟩
  have hnegone_not : (-1 : ℚ) ∉ S := by
    intro hneg
    have hone' : (1 : ℚ) ∈ S := by
      have hprod := hSprod (-1 : ℚ) hneg (-1 : ℚ) hneg
      norm_num at hprod
      exact hprod
    exact (hScond (1 : ℚ)).2.1 ⟨hone', by simpa using hneg⟩
  have hOne : (1 : ℚ) ∈ S := by
    rcases (hScond (1 : ℚ)).1 with h1 | hneg | hzero
    · exact h1
    · exact False.elim (hnegone_not hneg)
    · norm_num at hzero
  have hNatSucc : ∀ n : ℕ, ((n.succ : ℕ) : ℚ) ∈ S := by
    intro n
    induction n with
    | zero => simpa using hOne
    | succ n ih =>
        have hsum := hSadd ((n.succ : ℕ) : ℚ) ih (1 : ℚ) hOne
        simpa [Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one] using hsum
  have hIntPos : ∀ z : ℤ, 0 < z → (z : ℚ) ∈ S := by
    intro z hz
    have hzInt : ((z.toNat : ℤ) = z) := Int.toNat_of_nonneg (le_of_lt hz)
    cases hzn : z.toNat with
    | zero =>
        rw [hzn] at hzInt
        omega
    | succ n =>
        have hmem := hNatSucc n
        have hzInt' : ((Nat.succ n : ℤ) = z) := by simpa [hzn] using hzInt
        have hcast : (((Nat.succ n : ℕ) : ℚ) = (z : ℚ)) := by exact_mod_cast hzInt'
        simpa [hcast] using hmem
  have hden_mem : ∀ r : ℚ, ((r.den : ℕ) : ℚ) ∈ S := by
    intro r
    obtain ⟨n, hdn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Rat.den_pos r))
    simpa [hdn] using hNatSucc n
  have hneg_pos_not_mem : ∀ q : ℚ, 0 < q → -q ∉ S := by
    intro q hq hnegS
    have hnumpos : 0 < q.num := (Rat.num_pos).2 hq
    have hnumS : (q.num : ℚ) ∈ S := hIntPos q.num hnumpos
    have hprodS : (-q * (q.den : ℚ)) ∈ S :=
      hSprod (-q) hnegS ((q.den : ℕ) : ℚ) (hden_mem q)
    have hprod_eq : -q * (q.den : ℚ) = -(q.num : ℚ) := by
      have hden_ne_nat : q.den ≠ 0 := Nat.ne_of_gt (Rat.den_pos q)
      have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast hden_ne_nat
      have hrepr : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      calc
        -q * (q.den : ℚ) = -((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [hrepr]
        _ = -(q.num : ℚ) := by
          field_simp [hden_ne]
    have hnegnumS : -(q.num : ℚ) ∈ S := by simpa [hprod_eq] using hprodS
    exact (hScond (q.num : ℚ)).2.1 ⟨hnumS, hnegnumS⟩
  ext r
  constructor
  · intro hrS
    change r > 0
    by_contra hrnot
    have hrle : r ≤ 0 := le_of_not_gt hrnot
    rcases lt_or_eq_of_le hrle with hrlt | hreq
    · have hnegpos : 0 < -r := by linarith
      exact hneg_pos_not_mem (-r) hnegpos (by simpa using hrS)
    · exact hzero_not (by simpa [hreq] using hrS)
  · intro hrpos
    change r > 0 at hrpos
    rcases (hScond r).1 with hrS | hnegS | hrzero
    · exact hrS
    · exact False.elim (hneg_pos_not_mem r hrpos hnegS)
    · linarith
