import Submission.CyclicOddNormalization

open scoped BigOperators

namespace Submission.Helpers

/-- The consecutive integer row `1, 2, ..., n`. -/
def consecutiveIntRow (n : ℕ) : Fin n → ℤ :=
  fun i => i.1 + 1

/-- The last-coordinate specialization
`x ↦ G_{n+1}(1,2,...,n,x)`. -/
noncomputable def refinedEndpointValue (n : ℕ) (x : ℤ) : ℤ :=
  generalizedTriangleCount (n + 1) (Fin.snoc (consecutiveIntRow n) x)

/-- The Newton expansion expected for the last-coordinate specialization. -/
def RefinedEndpointExpansion : Prop :=
  ∀ (n : ℕ) (x : ℤ),
    (refinedEndpointValue n x : ℚ) =
      ∑ k : Fin (n + 1),
        (topRefinedCount n k : ℚ) *
          Ring.multichoose ((x : ℚ) - n) k.1

lemma refinedEndpointValue_neg
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (x : ℤ) :
    refinedEndpointValue n (-x) = s * refinedEndpointValue n x := by
  let left : Fin (n + 1) → ℤ :=
    Fin.snoc (consecutiveIntRow n) (-x)
  let first : Fin (n + 1) → ℤ :=
    Fin.cons (x + (n + 1 : ℕ)) (consecutiveIntRow n)
  have hreverse :
      addConst (reverseNeg left) (n + 1 : ℕ) = first := by
    dsimp only [left]
    rw [reverseNeg_snoc]
    simp only [neg_neg]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [first, addConst]
    · simp [first, addConst, reverseNeg, consecutiveIntRow]
      omega
  have hrotate :
      rotateBottom first = Fin.snoc (consecutiveIntRow n) x := by
    dsimp only [first]
    rw [rotateBottom_cons]
    congr 1
    push_cast
    ring
  calc
    refinedEndpointValue n (-x) =
        generalizedTriangleCount (n + 1) left := rfl
    _ = generalizedTriangleCount (n + 1) (reverseNeg left) :=
      (generalizedTriangleCount_reverseNeg (n + 1) left).symm
    _ = generalizedTriangleCount (n + 1)
        (addConst (reverseNeg left) (n + 1 : ℕ)) :=
      (generalizedTriangleCount_addConst (n + 1) (reverseNeg left)
        (n + 1 : ℕ)).symm
    _ = generalizedTriangleCount (n + 1) first := by rw [hreverse]
    _ = s * generalizedTriangleCount (n + 1) (rotateBottom first) :=
      hcyclic first
    _ = s * refinedEndpointValue n x := by
      rw [hrotate]
      rfl

lemma multichoose_neg_natCast_eq
    (m k : ℕ) (hk : k ≤ m) :
    Ring.multichoose (-((m : ℕ) : ℚ)) k =
      (-1 : ℚ) ^ k * Nat.choose m k := by
  rw [Ring.multichoose_eq]
  have harg :
      -((m : ℕ) : ℚ) + k - 1 =
        -(((m - k + 1 : ℕ) : ℚ)) := by
    push_cast
    rw [Nat.cast_sub hk]
    ring
  rw [harg, Ring.choose_neg]
  have hsum :
      ((m - k + 1 : ℕ) : ℚ) + k - 1 = (m : ℚ) := by
    push_cast
    rw [Nat.cast_sub hk]
    ring
  rw [hsum, Ring.choose_natCast]
  change ((Int.negOnePow k : ℤ) : ℚ) * Nat.choose m k =
    (-1 : ℚ) ^ k * Nat.choose m k
  rw [Int.cast_negOnePow_natCast]

lemma multichoose_neg_natCast_eq_choose (m k : ℕ) :
    Ring.multichoose (-((m : ℕ) : ℚ)) k =
      (-1 : ℚ) ^ k * Nat.choose m k := by
  by_cases hk : k ≤ m
  · exact multichoose_neg_natCast_eq m k hk
  · have hmk : m < k := Nat.lt_of_not_ge hk
    have hzero :
        Ring.multichoose (-((m : ℕ) : ℚ)) k = 0 := by
      have hzeroInt :
          Ring.multichoose (-((m : ℕ) : ℤ)) k = 0 :=
        Ring.multichoose_neg_of_lt m k hmk
      have hmap :=
        Ring.map_multichoose (Int.castRingHom ℚ)
          (-((m : ℕ) : ℤ)) k
      rw [hzeroInt, map_zero] at hmap
      simpa using hmap.symm
    rw [hzero, Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, mul_zero]

lemma alternating_choose_choose_orthogonal (i k : ℕ) :
    (∑ r ∈ Finset.range (i + 1),
        (-1 : ℚ) ^ (r + k) * Nat.choose i r * Nat.choose r k) =
      if i = k then 1 else 0 := by
  by_cases hki : k ≤ i
  · rw [show i + 1 = k + (i - k + 1) by omega,
      Finset.sum_range_add]
    have hfirst :
        (∑ r ∈ Finset.range k,
            (-1 : ℚ) ^ (r + k) * Nat.choose i r *
              Nat.choose r k) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hrk : r < k := by simpa using hr
      have hzero : Nat.choose r k = 0 :=
        Nat.choose_eq_zero_of_lt hrk
      rw [hzero, Nat.cast_zero, mul_zero]
    rw [hfirst, zero_add]
    calc
      (∑ r ∈ Finset.range (i - k + 1),
          (-1 : ℚ) ^ (k + r + k) * Nat.choose i (k + r) *
            Nat.choose (k + r) k) =
          (Nat.choose i k : ℚ) *
            ∑ r ∈ Finset.range (i - k + 1),
              (-1 : ℚ) ^ r * Nat.choose (i - k) r := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        have hrle : r ≤ i - k := by simpa using hr
        have hchoose :=
          Nat.choose_mul (n := i) (k := k + r) (s := k)
            (by omega : k ≤ k + r)
        rw [show k + r - k = r by omega] at hchoose
        have hchooseQ :
            (Nat.choose i (k + r) : ℚ) * Nat.choose (k + r) k =
              Nat.choose i k * Nat.choose (i - k) r := by
          exact_mod_cast hchoose
        have hsign :
            (-1 : ℚ) ^ (k + r + k) = (-1 : ℚ) ^ r := by
          rw [show k + r + k = 2 * k + r by omega, pow_add]
          simp
        rw [hsign]
        calc
          (-1 : ℚ) ^ r * Nat.choose i (k + r) *
                Nat.choose (k + r) k =
              (-1 : ℚ) ^ r *
                ((Nat.choose i (k + r) : ℚ) *
                  Nat.choose (k + r) k) := by ring
          _ = (-1 : ℚ) ^ r *
                ((Nat.choose i k : ℚ) *
                  Nat.choose (i - k) r) := by rw [hchooseQ]
          _ = (Nat.choose i k : ℚ) *
                ((-1 : ℚ) ^ r * Nat.choose (i - k) r) := by ring
      _ = if i = k then 1 else 0 := by
        have halt :
            (∑ r ∈ Finset.range (i - k + 1),
                (-1 : ℚ) ^ r * Nat.choose (i - k) r) =
              if i - k = 0 then 1 else 0 := by
          exact_mod_cast Int.alternating_sum_range_choose (n := i - k)
        rw [halt]
        by_cases hik : i = k
        · subst i
          simp
        · have hsub : i - k ≠ 0 := by omega
          simp [hik, hsub]
  · have hik : i < k := Nat.lt_of_not_ge hki
    have hzero :
        (∑ r ∈ Finset.range (i + 1),
            (-1 : ℚ) ^ (r + k) * Nat.choose i r *
              Nat.choose r k) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hri : r ≤ i := by simpa using hr
      have hrk : r < k := hri.trans_lt hik
      have hzero : Nat.choose r k = 0 :=
        Nat.choose_eq_zero_of_lt hrk
      rw [hzero, Nat.cast_zero, mul_zero]
    rw [hzero, if_neg (Nat.ne_of_lt hik)]

lemma newton_coefficient_of_expansion
    (n i : ℕ) (hi : i ≤ n)
    (F : ℤ → ℚ) (A : Fin (n + 1) → ℚ)
    (hexp : ∀ x : ℤ,
      F x = ∑ k : Fin (n + 1),
        A k * Ring.multichoose ((x : ℚ) - n) k.1) :
    A ⟨i, by omega⟩ =
      ∑ r ∈ Finset.range (i + 1),
        (-1 : ℚ) ^ r * Nat.choose i r *
          F ((n : ℤ) - r) := by
  let ii : Fin (n + 1) := ⟨i, by omega⟩
  have harg (r : ℕ) :
      ((((n : ℤ) - r : ℤ) : ℚ) - (n : ℕ)) =
        -((r : ℕ) : ℚ) := by
    push_cast
    ring
  have hinner (k : Fin (n + 1)) :
      (∑ r ∈ Finset.range (i + 1),
          (-1 : ℚ) ^ r * Nat.choose i r *
            Ring.multichoose (-((r : ℕ) : ℚ)) k.1) =
        if i = k.1 then 1 else 0 := by
    calc
      (∑ r ∈ Finset.range (i + 1),
          (-1 : ℚ) ^ r * Nat.choose i r *
            Ring.multichoose (-((r : ℕ) : ℚ)) k.1) =
          ∑ r ∈ Finset.range (i + 1),
            (-1 : ℚ) ^ (r + k.1) * Nat.choose i r *
              Nat.choose r k.1 := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [multichoose_neg_natCast_eq_choose]
        rw [pow_add]
        ring
      _ = if i = k.1 then 1 else 0 :=
        alternating_choose_choose_orthogonal i k.1
  symm
  calc
    (∑ r ∈ Finset.range (i + 1),
        (-1 : ℚ) ^ r * Nat.choose i r *
          F ((n : ℤ) - r)) =
        ∑ r ∈ Finset.range (i + 1),
          (-1 : ℚ) ^ r * Nat.choose i r *
            ∑ k : Fin (n + 1),
              A k * Ring.multichoose (-((r : ℕ) : ℚ)) k.1 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hexp, harg]
    _ = ∑ k : Fin (n + 1),
          A k * ∑ r ∈ Finset.range (i + 1),
            (-1 : ℚ) ^ r * Nat.choose i r *
              Ring.multichoose (-((r : ℕ) : ℚ)) k.1 := by
      calc
        (∑ r ∈ Finset.range (i + 1),
            (-1 : ℚ) ^ r * Nat.choose i r *
              ∑ k : Fin (n + 1),
                A k * Ring.multichoose (-((r : ℕ) : ℚ)) k.1) =
            ∑ r ∈ Finset.range (i + 1),
              ∑ k : Fin (n + 1),
                ((-1 : ℚ) ^ r * Nat.choose i r) *
                  (A k *
                    Ring.multichoose (-((r : ℕ) : ℚ)) k.1) := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.mul_sum]
        _ = ∑ k : Fin (n + 1),
              ∑ r ∈ Finset.range (i + 1),
                ((-1 : ℚ) ^ r * Nat.choose i r) *
                  (A k *
                    Ring.multichoose (-((r : ℕ) : ℚ)) k.1) := by
          rw [Finset.sum_comm]
        _ = ∑ k : Fin (n + 1),
              A k * ∑ r ∈ Finset.range (i + 1),
                (-1 : ℚ) ^ r * Nat.choose i r *
                  Ring.multichoose (-((r : ℕ) : ℚ)) k.1 := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r hr
          ring
    _ = ∑ k : Fin (n + 1),
          A k * (if i = k.1 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hinner]
    _ = A ii := by
      rw [Fintype.sum_eq_single ii]
      · simp [ii]
      · intro k hki
        have hval : i ≠ k.1 := by
          intro h
          apply hki
          apply Fin.ext
          simpa [ii] using h.symm
        simp [hval]

lemma topRefinedCount_newton_coefficient
    (href : RefinedEndpointExpansion)
    (n : ℕ) (i : Fin (n + 1)) :
    (topRefinedCount n i : ℚ) =
      ∑ r ∈ Finset.range (i.1 + 1),
        (-1 : ℚ) ^ r * Nat.choose i.1 r *
          refinedEndpointValue n ((n : ℤ) - r) := by
  exact newton_coefficient_of_expansion n i.1 (by omega)
    (fun x => (refinedEndpointValue n x : ℚ))
    (fun k => (topRefinedCount n k : ℚ))
    (fun x => href n x)

lemma refinedEndpointValue_even_unit (q : ℕ) (x : ℤ) :
    refinedEndpointValue (2 * q + 2) x = unitEndpointValue q x := by
  have hrow :
      consecutiveIntRow (2 * q + 2) = unitIntRow q := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [consecutiveIntRow, unitIntRow]
      ring
    · simp [consecutiveIntRow, unitIntRow, finRowToInt,
        canonicalInnerRow]
  rw [refinedEndpointValue, unitEndpointValue, hrow]

end Submission.Helpers
