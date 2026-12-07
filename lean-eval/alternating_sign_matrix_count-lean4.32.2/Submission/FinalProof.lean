import Submission.RefinedEndpointSum

open scoped BigOperators

namespace Submission.Helpers

lemma choose_endpoint_factorization
    (n k : ℕ) (hk : k ≤ n) :
    Nat.choose (2 * n + 1) (k + 1) * Nat.choose (2 * n - k) n =
      Nat.choose (2 * n + 1) n * Nat.choose (n + 1) (k + 1) := by
  have hmul :=
    Nat.choose_mul (n := 2 * n + 1) (k := n + 1) (s := k + 1)
      (by omega : k + 1 ≤ n + 1)
  have hleft :=
    Nat.choose_symm (n := 2 * n + 1) (k := n)
      (by omega : n ≤ 2 * n + 1)
  have hright :=
    Nat.choose_symm (n := 2 * n - k) (k := n - k)
      (by omega : n - k ≤ 2 * n - k)
  have hleft' :
      Nat.choose (2 * n + 1) (n + 1) =
        Nat.choose (2 * n + 1) n := by
    simpa only [show 2 * n + 1 - n = n + 1 by omega] using hleft
  have hright' :
      Nat.choose (2 * n - k) n =
        Nat.choose (2 * n - k) (n - k) := by
    simpa only [show 2 * n - k - (n - k) = n by omega] using hright
  calc
    Nat.choose (2 * n + 1) (k + 1) * Nat.choose (2 * n - k) n =
        Nat.choose (2 * n + 1) (k + 1) *
          Nat.choose (2 * n - k) (n - k) := by
            rw [hright']
    _ = Nat.choose (2 * n + 1) (n + 1) *
          Nat.choose (n + 1) (k + 1) := by
            simpa only [
              show 2 * n + 1 - (k + 1) = 2 * n - k by omega,
              show n + 1 - (k + 1) = n - k by omega]
              using hmul.symm
    _ = Nat.choose (2 * n + 1) n *
          Nat.choose (n + 1) (k + 1) := by
            rw [hleft']

lemma alternating_endpoint_aux
    (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n + k + 2) *
          Nat.choose (n + k) n * Nat.choose (n + 1) (k + 1)) = 0 := by
  have h := alternating_choose_shift_all (n + 1) (n - 1) n
  rw [if_neg (by omega : ¬n + 1 ≤ n)] at h
  norm_num only [Nat.cast_zero] at h
  rw [Finset.sum_range_succ'] at h
  have hzero : Nat.choose (n - 1) n = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  simp only [Nat.choose_zero_right, hzero, Nat.cast_zero, mul_zero,
    add_zero] at h
  simpa only [
    show n + 1 + (0 + 1) = n + 2 by omega,
    show n - 1 + (0 + 1) = n by omega,
    show ∀ k : ℕ, n + 1 + (k + 1) = n + k + 2 by omega,
    show ∀ k : ℕ, n - 1 + (k + 1) = n + k by
      intro k
      omega,
    mul_assoc, mul_left_comm, mul_comm] using h

lemma refined_endpoint_weight_sum_zero (q : ℕ) :
    let n := 2 * q + 2
    (∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * Nat.choose (n + k) n *
          Nat.choose (2 * n - k) n *
            Nat.choose (2 * n + 1) (k + 1)) = 0 := by
  let n := 2 * q + 2
  have haux := alternating_endpoint_aux n (by omega)
  have hsign (k : ℕ) :
      (-1 : ℤ) ^ (n + k + 2) = (-1 : ℤ) ^ k := by
    rw [show n + k + 2 = 2 * (q + 2) + k by
      dsimp only [n]
      omega,
      pow_add]
    simp
  calc
    (∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * Nat.choose (n + k) n *
          Nat.choose (2 * n - k) n *
            Nat.choose (2 * n + 1) (k + 1)) =
        (Nat.choose (2 * n + 1) n : ℤ) *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ k * Nat.choose (n + k) n *
              Nat.choose (n + 1) (k + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by simpa using hk
      have hfactor := choose_endpoint_factorization n k hkn
      have hfactorInt :
          (Nat.choose (2 * n + 1) (k + 1) : ℤ) *
              Nat.choose (2 * n - k) n =
            Nat.choose (2 * n + 1) n *
              Nat.choose (n + 1) (k + 1) := by
        exact_mod_cast hfactor
      calc
        (-1 : ℤ) ^ k * Nat.choose (n + k) n *
              Nat.choose (2 * n - k) n *
                Nat.choose (2 * n + 1) (k + 1) =
            (-1 : ℤ) ^ k * Nat.choose (n + k) n *
              (Nat.choose (2 * n + 1) (k + 1) *
                Nat.choose (2 * n - k) n) := by ring
        _ = (-1 : ℤ) ^ k * Nat.choose (n + k) n *
              (Nat.choose (2 * n + 1) n *
                Nat.choose (n + 1) (k + 1)) := by rw [hfactorInt]
        _ = (Nat.choose (2 * n + 1) n : ℤ) *
              ((-1 : ℤ) ^ k * Nat.choose (n + k) n *
                Nat.choose (n + 1) (k + 1)) := by ring
    _ = (Nat.choose (2 * n + 1) n : ℤ) *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n + k + 2) * Nat.choose (n + k) n *
              Nat.choose (n + 1) (k + 1) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [hsign]
    _ = 0 := by rw [haux, mul_zero]

lemma topRefinedCount_refined_formula_of_cyclic
    (n : ℕ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) ^ n *
          generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (k : Fin (n + 1)) :
    topRefinedCount n k * Nat.choose (2 * n) n =
      interlacingCount n * Nat.choose (n + k.1) n *
        Nat.choose (2 * n - k.1) n := by
  induction k using Fin.induction with
  | zero =>
      rw [topRefinedCount_zero_eq_interlacingCount]
      simp
  | succ k ih =>
      have hk : k.1 < n := k.2
      have hpos : 0 < (k.1 + 1) * (2 * n - k.1) := by
        apply Nat.mul_pos <;> omega
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc
        (k.1 + 1) * (2 * n - k.1) *
            (topRefinedCount n k.succ * Nat.choose (2 * n) n) =
          ((k.1 + 1) * (2 * n - k.1) *
              topRefinedCount n k.succ) *
            Nat.choose (2 * n) n := by ring
        _ = ((n + k.1 + 1) * (n - k.1) *
              topRefinedCount n k.castSucc) *
            Nat.choose (2 * n) n := by
          rw [topRefinedCount_adjacent_of_cyclic n hcyclic k]
        _ = (n + k.1 + 1) * (n - k.1) *
            (topRefinedCount n k.castSucc *
              Nat.choose (2 * n) n) := by ring
        _ = (n + k.1 + 1) * (n - k.1) *
            (interlacingCount n * Nat.choose (n + k.1) n *
              Nat.choose (2 * n - k.1) n) := by
          simpa using congrArg
            (fun x => (n + k.1 + 1) * (n - k.1) * x) ih
        _ = interlacingCount n *
            ((n + k.1 + 1) * (n - k.1) *
              (Nat.choose (n + k.1) n *
                Nat.choose (2 * n - k.1) n)) := by ring
        _ = interlacingCount n *
            ((k.1 + 1) * (2 * n - k.1) *
              (Nat.choose (n + k.1 + 1) n *
                Nat.choose (2 * n - (k.1 + 1)) n)) := by
          rw [refinedChooseWeight_adjacent n k]
        _ = (k.1 + 1) * (2 * n - k.1) *
            (interlacingCount n *
              Nat.choose (n + k.1 + 1) n *
                Nat.choose (2 * n - (k.1 + 1)) n) := by ring

lemma refinedEndpoint_extendedSum_even_eq_zero
    (q : ℕ)
    (hcyclic : ∀ bottom : Fin (2 * q + 3) → ℤ,
      generalizedTriangleCount (2 * q + 3) bottom =
        generalizedTriangleCount (2 * q + 3) (rotateBottom bottom)) :
    extendedSum (-((2 * q + 2 : ℕ) : ℤ))
        ((2 * q + 2 : ℕ) : ℤ) (unitEndpointValue q) = 0 := by
  let n := 2 * q + 2
  have hcyclicPow : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        (-1 : ℤ) ^ n *
          generalizedTriangleCount (n + 1) (rotateBottom bottom) := by
    intro bottom
    have h := hcyclic bottom
    have hsign : (-1 : ℤ) ^ n = 1 := by
      rw [show n = 2 * (q + 1) by
        dsimp only [n]
        omega,
        pow_mul]
      norm_num
    rw [hsign, one_mul]
    simpa only [n] using h
  have href (k : Fin (n + 1)) :
      topRefinedCount n k * Nat.choose (2 * n) n =
        interlacingCount n * Nat.choose (n + k.1) n *
          Nat.choose (2 * n - k.1) n :=
    topRefinedCount_refined_formula_of_cyclic n hcyclicPow k
  have hrefRat (k : Fin (n + 1)) :
      (topRefinedCount n k : ℚ) * Nat.choose (2 * n) n =
        (interlacingCount n : ℚ) * Nat.choose (n + k.1) n *
          Nat.choose (2 * n - k.1) n := by
    exact_mod_cast href k
  have hweightedInt := refined_endpoint_weight_sum_zero q
  dsimp only at hweightedInt
  have hweightedRat :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * Nat.choose (n + k) n *
            Nat.choose (2 * n - k) n *
              Nat.choose (2 * n + 1) (k + 1)) = 0 := by
    exact_mod_cast hweightedInt
  let w : ℕ → ℚ := fun k =>
    (-1 : ℚ) ^ k * Nat.choose (n + k) n *
      Nat.choose (2 * n - k) n *
        Nat.choose (2 * n + 1) (k + 1)
  have hmul :
      (Nat.choose (2 * n) n : ℚ) *
          (∑ k : Fin (n + 1),
            (topRefinedCount n k : ℚ) *
              ((-1 : ℚ) ^ k.1 *
                Nat.choose (2 * n + 1) (k.1 + 1))) = 0 := by
    calc
      (Nat.choose (2 * n) n : ℚ) *
            (∑ k : Fin (n + 1),
              (topRefinedCount n k : ℚ) *
                ((-1 : ℚ) ^ k.1 *
                  Nat.choose (2 * n + 1) (k.1 + 1))) =
          ∑ k : Fin (n + 1),
            ((topRefinedCount n k : ℚ) * Nat.choose (2 * n) n) *
              ((-1 : ℚ) ^ k.1 *
                Nat.choose (2 * n + 1) (k.1 + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = ∑ k : Fin (n + 1),
            ((interlacingCount n : ℚ) * Nat.choose (n + k.1) n *
                Nat.choose (2 * n - k.1) n) *
              ((-1 : ℚ) ^ k.1 *
                Nat.choose (2 * n + 1) (k.1 + 1)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hrefRat]
      _ = (interlacingCount n : ℚ) *
            ∑ k : Fin (n + 1), w k.1 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [w]
        ring
      _ = (interlacingCount n : ℚ) *
            ∑ k ∈ Finset.range (n + 1), w k := by
        rw [Fin.sum_univ_eq_sum_range w (n + 1)]
      _ = 0 := by
        dsimp only [w]
        rw [hweightedRat, mul_zero]
  have hchoose : (Nat.choose (2 * n) n : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : n ≤ 2 * n))
  have hsum :
      (∑ k : Fin (n + 1),
        (topRefinedCount n k : ℚ) *
          ((-1 : ℚ) ^ k.1 *
            Nat.choose (2 * n + 1) (k.1 + 1))) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hchoose
  have hextRat := refinedEndpoint_extendedSum n
  rw [hsum] at hextRat
  have hext :
      extendedSum (-((n : ℕ) : ℤ)) (n : ℤ)
        (refinedEndpointValue n) = 0 := by
    exact_mod_cast hextRat
  have hfun : refinedEndpointValue n = unitEndpointValue q := by
    funext x
    simpa only [n] using refinedEndpointValue_even_unit q x
  rw [← hfun]
  simpa only [n] using hext

lemma cyclicResidualPolynomial_eq_zero_of_value
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (tail : Fin (n + 1) → ℤ)
    (hresidual : cyclicResidualValue n s tail = 0)
    (htail : generalizedTriangleCount (n + 1) tail ≠ 0) :
    cyclicResidualPolynomial n s = 0 := by
  obtain ⟨c, hc⟩ :=
    cyclicResidualPolynomial_proportional n s hcyclic
  have heval :=
    congrArg (MvPolynomial.eval (intCastFun tail)) hc
  rw [cyclicResidualPolynomial_eval,
    MvPolynomial.eval_mul, MvPolynomial.eval_C,
    generalizedTrianglePolynomialFin_eval] at heval
  rw [hresidual] at heval
  norm_num only [Int.cast_zero] at heval
  have htailRat :
      ((generalizedTriangleCount (n + 1) tail : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast htail
  have hcZero : c = 0 :=
    (mul_eq_zero.mp heval.symm).resolve_right htailRat
  rw [hc, hcZero]
  simp

lemma generalizedTriangleCount_cyclic_even_step
    (q : ℕ)
    (hprevious : ∀ bottom : Fin (2 * q + 2) → ℤ,
      generalizedTriangleCount (2 * q + 2) bottom =
        -generalizedTriangleCount (2 * q + 2) (rotateBottom bottom))
    (hcyclic : ∀ bottom : Fin (2 * q + 3) → ℤ,
      generalizedTriangleCount (2 * q + 3) bottom =
        generalizedTriangleCount (2 * q + 3) (rotateBottom bottom))
    (bottom : Fin (2 * q + 4) → ℤ) :
    generalizedTriangleCount (2 * q + 4) bottom =
      -generalizedTriangleCount (2 * q + 4) (rotateBottom bottom) := by
  let n := 2 * q + 2
  let tail := oddPairedIntBottom q
  have hcyclicOne : ∀ row : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) row =
        1 * generalizedTriangleCount (n + 1) (rotateBottom row) := by
    intro row
    simpa only [n, one_mul] using hcyclic row
  have htriple :
      IsTripleVanishing (2 * q + 3)
        (generalizedTriangleCount (2 * q + 3)) := by
    exact generalizedTriangleCount_isTripleVanishing
      (2 * q) 1
      (by simpa only [one_mul] using hcyclic)
  have htriplePrevious :
      IsTripleVanishing (2 * q + 2)
        (generalizedTriangleCount (2 * q + 2)) := by
    cases q with
    | zero =>
        trivial
    | succ q =>
        apply generalizedTriangleCount_isTripleVanishing
          (2 * q + 1) (-1)
        intro row
        simpa only [Nat.mul_succ, neg_one_mul, Nat.add_assoc]
          using hprevious row
  have htail :
      generalizedTriangleCount (n + 1) tail ≠ 0 := by
    simpa only [n, tail] using
      generalizedTriangleCount_oddPairedIntBottom_ne_zero
        q htriplePrevious
  have hendpoint :=
    refinedEndpoint_extendedSum_even_eq_zero q hcyclic
  have hresidual : cyclicResidualValue n 1 tail = 0 := by
    change
      cyclicResidualValue (2 * q + 2) 1
        (oddPairedIntBottom q) = 0
    rw [cyclicResidualValue_oddPairedIntBottom q hcyclic htriple,
      hendpoint, neg_zero]
  have hzero :
      cyclicResidualPolynomial n 1 = 0 :=
    cyclicResidualPolynomial_eq_zero_of_value
      n 1 hcyclicOne tail hresidual htail
  simpa only [n, neg_one_mul] using
    generalizedTriangleCount_cyclic_succ_of_residual_zero
      n 1 hcyclicOne hzero bottom

lemma generalizedTriangleCount_cyclic_pair :
    ∀ q : ℕ,
      (∀ bottom : Fin (2 * q + 2) → ℤ,
        generalizedTriangleCount (2 * q + 2) bottom =
          -generalizedTriangleCount (2 * q + 2)
            (rotateBottom bottom)) ∧
      (∀ bottom : Fin (2 * q + 3) → ℤ,
        generalizedTriangleCount (2 * q + 3) bottom =
          generalizedTriangleCount (2 * q + 3)
            (rotateBottom bottom))
  | 0 => by
      constructor
      · exact generalizedTriangleCount_two_cyclic
      · intro bottom
        have hnegative : ∀ row : Fin 2 → ℤ,
            generalizedTriangleCount 2 row =
              (-1 : ℤ) * generalizedTriangleCount 2
                (rotateBottom row) := by
          intro row
          simpa only [neg_one_mul] using
            generalizedTriangleCount_two_cyclic row
        exact generalizedTriangleCount_cyclic_succ_of_neg_one
          1 hnegative bottom
  | q + 1 => by
      obtain ⟨hnegative, hpositive⟩ :=
        generalizedTriangleCount_cyclic_pair q
      have hnegativeNext :
          ∀ bottom : Fin (2 * q + 4) → ℤ,
            generalizedTriangleCount (2 * q + 4) bottom =
              -generalizedTriangleCount (2 * q + 4)
                (rotateBottom bottom) :=
        generalizedTriangleCount_cyclic_even_step
          q hnegative hpositive
      constructor
      · simpa only [Nat.mul_succ, Nat.add_assoc] using hnegativeNext
      · intro bottom
        have hnegativeOne : ∀ row : Fin (2 * q + 4) → ℤ,
            generalizedTriangleCount (2 * q + 4) row =
              (-1 : ℤ) * generalizedTriangleCount (2 * q + 4)
                (rotateBottom row) := by
          intro row
          simpa only [neg_one_mul] using hnegativeNext row
        simpa only [Nat.mul_succ, Nat.add_assoc] using
          generalizedTriangleCount_cyclic_succ_of_neg_one
            (2 * q + 3) hnegativeOne bottom

lemma generalizedTriangleCount_cyclic_all
    (n : ℕ) (bottom : Fin (n + 1) → ℤ) :
    generalizedTriangleCount (n + 1) bottom =
      (-1 : ℤ) ^ n *
        generalizedTriangleCount (n + 1) (rotateBottom bottom) := by
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' n
  · subst n
    cases q with
    | zero =>
        rfl
    | succ q =>
        have h := (generalizedTriangleCount_cyclic_pair q).2 bottom
        have hsign : (-1 : ℤ) ^ (2 * (q + 1)) = 1 := by
          rw [pow_mul]
          norm_num
        rw [hsign, one_mul]
        simpa only [Nat.mul_succ, Nat.add_assoc] using h
  · subst n
    have h := (generalizedTriangleCount_cyclic_pair q).1 bottom
    have hsign : (-1 : ℤ) ^ (2 * q + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hsign, neg_one_mul]
    exact h

lemma refinedAdjacentRecurrence_proved :
    RefinedAdjacentRecurrence := by
  intro n k
  exact topRefinedCount_adjacent_of_cyclic
    n (generalizedTriangleCount_cyclic_all n) k

lemma interlacingCountRecurrence_proved :
    InterlacingCountRecurrence :=
  recurrence_of_refined_formula
    (refined_formula_of_adjacent_recurrence
      refinedAdjacentRecurrence_proved)

end Submission.Helpers
