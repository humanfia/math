import Mathlib

open EuclideanGeometry Topology Filter Complex

/--
A round-robin tournament has $n > 1$ players $P_1, P_2, \dots, P_n$, who each play one game with each other player. Each game results in a win for one player and a loss for the other. If $w_r$ and $l_r$ denote the number of games won and lost, respectively, by $P_r$, prove that $$\sum_{r=1}^{n} w_r^2 = \sum_{r=1}^{n} l_r^2.$$
-/
theorem putnam_1965_b2
(n : ℕ)
(hn : n > 1)
(won : Fin n → Fin n → Bool)
(hirrefl : ∀ i : Fin n, won i i = false)
(hantisymm : ∀ i j : Fin n, i ≠ j → won i j = ¬won j i)
(w l : Fin n → ℤ)
(hw : w = fun r : Fin n => ∑ j : Fin n, (if won r j then 1 else 0))
(hl : l = fun r : Fin n => n - 1 - w r)
: ∑ r : Fin n, (w r)^2 = ∑ r : Fin n, (l r)^2 :=
by
  classical
  have _hn : n > 1 := hn
  subst w
  subst l
  let s : Fin n → ℤ := fun r => ∑ j : Fin n, if won r j then (1 : ℤ) else 0
  change ∑ r : Fin n, (s r)^2 = ∑ r : Fin n, ((n : ℤ) - 1 - s r)^2
  let m : ℤ := (n : ℤ) - 1
  have hpair : ∀ i j : Fin n,
      (if won i j then (1 : ℤ) else 0) + (if won j i then (1 : ℤ) else 0) =
        if i = j then 0 else 1 := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [hirrefl]
    · have hanti := hantisymm i j hij
      cases hijw : won i j <;> cases hjiw : won j i <;> simp [hij, hijw, hjiw] at hanti ⊢
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, (if won i j then (1 : ℤ) else 0)) =
        (∑ i : Fin n, ∑ j : Fin n, (if won j i then (1 : ℤ) else 0)) := by
    simpa using
      (Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin n)))
        (f := fun i j => (if won i j then (1 : ℤ) else 0)))
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, (if i = j then (0 : ℤ) else 1)) = (n : ℤ) - 1 := by
    intro i
    calc
      (∑ j : Fin n, (if i = j then (0 : ℤ) else 1))
          = ∑ j : Fin n, ((1 : ℤ) - (if i = j then (1 : ℤ) else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              by_cases h : i = j <;> simp [h]
      _ = (∑ j : Fin n, (1 : ℤ)) - ∑ j : Fin n, (if i = j then (1 : ℤ) else 0) := by
              rw [Finset.sum_sub_distrib]
      _ = (n : ℤ) - 1 := by
              simp [Finset.sum_ite_eq, Fintype.card_fin]
  have htotal : 2 * (∑ r : Fin n, s r) = (n : ℤ) * m := by
    change 2 * (∑ i : Fin n, ∑ j : Fin n, (if won i j then (1 : ℤ) else 0)) =
      (n : ℤ) * ((n : ℤ) - 1)
    calc
      2 * (∑ i : Fin n, ∑ j : Fin n, (if won i j then (1 : ℤ) else 0))
          = (∑ i : Fin n, ∑ j : Fin n, (if won i j then (1 : ℤ) else 0)) +
            (∑ i : Fin n, ∑ j : Fin n, (if won i j then (1 : ℤ) else 0)) := by ring
      _ = (∑ i : Fin n, ∑ j : Fin n, (if won i j then (1 : ℤ) else 0)) +
            (∑ i : Fin n, ∑ j : Fin n, (if won j i then (1 : ℤ) else 0)) := by rw [hswap]
      _ = ∑ i : Fin n,
            ((∑ j : Fin n, (if won i j then (1 : ℤ) else 0)) +
              (∑ j : Fin n, (if won j i then (1 : ℤ) else 0))) := by
            exact (Finset.sum_add_distrib
              (s := (Finset.univ : Finset (Fin n)))
              (f := fun i : Fin n => ∑ j : Fin n, (if won i j then (1 : ℤ) else 0))
              (g := fun i : Fin n => ∑ j : Fin n, (if won j i then (1 : ℤ) else 0))).symm
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ((if won i j then (1 : ℤ) else 0) + (if won j i then (1 : ℤ) else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            exact (Finset.sum_add_distrib
              (s := (Finset.univ : Finset (Fin n)))
              (f := fun j : Fin n => (if won i j then (1 : ℤ) else 0))
              (g := fun j : Fin n => (if won j i then (1 : ℤ) else 0))).symm
      _ = ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℤ) else 1) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            refine Finset.sum_congr rfl ?_
            intro j _
            exact hpair i j
      _ = ∑ i : Fin n, ((n : ℤ) - 1) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            exact hrow i
      _ = (n : ℤ) * ((n : ℤ) - 1) := by
            simp [Fintype.card_fin]
            ring
  have hzero : (n : ℤ) * m^2 - 2 * m * (∑ r : Fin n, s r) = 0 := by
    have hlin : (n : ℤ) * m - 2 * (∑ r : Fin n, s r) = 0 := by
      linarith
    nlinarith
  symm
  calc
    ∑ r : Fin n, (m - s r)^2
        = ∑ r : Fin n, ((s r)^2 + (m^2 - 2 * m * s r)) := by
            refine Finset.sum_congr rfl ?_
            intro r _
            ring
    _ = (∑ r : Fin n, (s r)^2) + ∑ r : Fin n, (m^2 - 2 * m * s r) := by
            rw [Finset.sum_add_distrib]
    _ = (∑ r : Fin n, (s r)^2) + ((n : ℤ) * m^2 - 2 * m * ∑ r : Fin n, s r) := by
            congr 1
            calc
              ∑ r : Fin n, (m^2 - 2 * m * s r)
                  = (∑ r : Fin n, m^2) - ∑ r : Fin n, 2 * m * s r := by
                      rw [Finset.sum_sub_distrib]
              _ = (n : ℤ) * m^2 - 2 * m * ∑ r : Fin n, s r := by
                      rw [← Finset.mul_sum]
                      simp [Fintype.card_fin]
    _ = ∑ r : Fin n, (s r)^2 := by
            simp [hzero]
