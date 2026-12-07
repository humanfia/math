import Mathlib

private noncomputable def putnam2004a4SurjEquivPerm (n : ℕ) :
    {p : Fin n → Fin n // Function.Surjective p} ≃ Equiv.Perm (Fin n) where
  toFun p := Equiv.ofBijective p.1 (Function.Surjective.bijective_of_finite p.2)
  invFun e := ⟨e, e.surjective⟩
  left_inv p := by
    ext i
    rfl
  right_inv e := by
    ext i
    rfl

private lemma putnam2004a4Coeff (n : ℕ) (p : Fin n → Fin n) :
    (∑ S : Finset (Fin n),
      (-1 : ℝ) ^ S.card * ∏ i : Fin n, (if p i ∈ S then (0 : ℝ) else 1))
    = if Function.Surjective p then 1 else 0 := by
  classical
  let C : Finset (Fin n) := Finset.univ.filter fun j => ∀ i, p i ≠ j
  have hprod : ∀ S : Finset (Fin n),
      (∏ i : Fin n, (if p i ∈ S then (0 : ℝ) else 1)) =
        if S ⊆ C then 1 else 0 := by
    intro S
    have hiff : (∀ i : Fin n, p i ∉ S) ↔ S ⊆ C := by
      constructor
      · intro h j hjS
        simp [C]
        intro i hi
        exact h i (hi.symm ▸ hjS)
      · intro h i hiS
        have hC : p i ∈ C := h hiS
        have hne : ∀ k, p k ≠ p i := by simpa [C] using hC
        exact hne i rfl
    by_cases h : ∀ i : Fin n, p i ∉ S
    · rw [if_pos (hiff.mp h)]
      simp [h]
    · rw [if_neg (fun hSC => h (hiff.mpr hSC))]
      push_neg at h
      rcases h with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hCiff : (C = ∅) ↔ Function.Surjective p := by
    constructor
    · intro hC y
      by_contra hy
      push_neg at hy
      have hyC : y ∈ C := by simpa [C] using hy
      rw [hC] at hyC
      simp at hyC
    · intro hp
      exact Finset.eq_empty_iff_forall_notMem.mpr (by
        intro y hyC
        have hmissing : ∀ i, p i ≠ y := by simpa [C] using hyC
        rcases hp y with ⟨i, rfl⟩
        exact hmissing i rfl)
  calc
    (∑ S : Finset (Fin n),
      (-1 : ℝ) ^ S.card * ∏ i : Fin n, (if p i ∈ S then (0 : ℝ) else 1))
        = ∑ S : Finset (Fin n), if S ⊆ C then (-1 : ℝ) ^ S.card else 0 := by
            refine Finset.sum_congr rfl ?_
            intro S _
            rw [hprod S]
            by_cases hSC : S ⊆ C <;> simp [hSC]
    _ = ∑ S ∈ C.powerset, (-1 : ℝ) ^ S.card := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ ?_
            · ext S
              simp
            · intro S hS
              rfl
    _ = if C = ∅ then 1 else 0 := by
            have h := Finset.sum_powerset_neg_one_pow_card (x := C)
            exact_mod_cast h
    _ = if Function.Surjective p then 1 else 0 := by
            by_cases hC : C = ∅
            · have hp : Function.Surjective p := hCiff.mp hC
              simp [hC, hp]
            · have hp : ¬ Function.Surjective p := fun hp => hC (hCiff.mpr hp)
              simp [hC, hp]

private lemma putnam2004a4SurjSum (n : ℕ) (x : Fin n → ℝ) :
    (∑ p : {p : Fin n → Fin n // Function.Surjective p}, ∏ i, x (p.1 i))
      = (n.factorial : ℝ) * ∏ i, x i := by
  calc
    (∑ p : {p : Fin n → Fin n // Function.Surjective p}, ∏ i, x (p.1 i))
        = ∑ e : Equiv.Perm (Fin n), ∏ i, x (e i) := by
            refine Fintype.sum_equiv (putnam2004a4SurjEquivPerm n) _ _ ?_
            intro p
            rfl
    _ = ∑ _e : Equiv.Perm (Fin n), ∏ i, x i := by
            refine Finset.sum_congr rfl ?_
            intro e _
            exact Equiv.prod_comp e x
    _ = (n.factorial : ℝ) * ∏ i, x i := by
            simp [Fintype.card_perm, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]

private lemma putnam2004a4Identity (n : ℕ) (x : Fin n → ℝ) :
    (∑ S : Finset (Fin n),
        ((-1 : ℝ) ^ S.card / (n.factorial : ℝ)) *
          (∑ j : Fin n, (if j ∈ S then (0 : ℝ) else 1) * x j) ^ n)
      = ∏ j : Fin n, x j := by
  classical
  have hmain :
      (∑ S : Finset (Fin n),
        (-1 : ℝ) ^ S.card *
          (∑ j : Fin n, (if j ∈ S then (0 : ℝ) else 1) * x j) ^ n)
        = (n.factorial : ℝ) * ∏ j : Fin n, x j := by
    calc
      (∑ S : Finset (Fin n),
        (-1 : ℝ) ^ S.card *
          (∑ j : Fin n, (if j ∈ S then (0 : ℝ) else 1) * x j) ^ n)
          = ∑ S : Finset (Fin n),
              (-1 : ℝ) ^ S.card *
                (∑ p : Fin n → Fin n,
                  ∏ i : Fin n, ((if p i ∈ S then (0 : ℝ) else 1) * x (p i))) := by
              refine Finset.sum_congr rfl ?_
              intro S _
              rw [Fintype.sum_pow]
          _ = ∑ S : Finset (Fin n), ∑ p : Fin n → Fin n,
              (-1 : ℝ) ^ S.card *
                ∏ i : Fin n, ((if p i ∈ S then (0 : ℝ) else 1) * x (p i)) := by
              refine Finset.sum_congr rfl ?_
              intro S _
              rw [Finset.mul_sum]
          _ = ∑ p : Fin n → Fin n, ∑ S : Finset (Fin n),
              (-1 : ℝ) ^ S.card *
                ∏ i : Fin n, ((if p i ∈ S then (0 : ℝ) else 1) * x (p i)) := by
              rw [Finset.sum_comm]
          _ = ∑ p : Fin n → Fin n,
              (∏ i : Fin n, x (p i)) *
                (∑ S : Finset (Fin n),
                  (-1 : ℝ) ^ S.card * ∏ i : Fin n, (if p i ∈ S then (0 : ℝ) else 1)) := by
              refine Finset.sum_congr rfl ?_
              intro p _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro S _
              rw [Finset.prod_mul_distrib]
              ring
          _ = ∑ p : Fin n → Fin n,
              (∏ i : Fin n, x (p i)) * (if Function.Surjective p then 1 else 0) := by
              refine Finset.sum_congr rfl ?_
              intro p _
              rw [putnam2004a4Coeff n p]
          _ = ∑ p : Fin n → Fin n, if Function.Surjective p then ∏ i : Fin n, x (p i) else 0 := by
              refine Finset.sum_congr rfl ?_
              intro p _
              by_cases hp : Function.Surjective p <;> simp [hp]
          _ = ∑ p : {p : Fin n → Fin n // Function.Surjective p}, ∏ i : Fin n, x (p.1 i) := by
              rw [← Finset.sum_filter (s := (Finset.univ : Finset (Fin n → Fin n)))
                (p := fun p : Fin n → Fin n => Function.Surjective p)
                (f := fun p : Fin n → Fin n => ∏ i : Fin n, x (p i))]
              exact Finset.sum_subtype
                ((Finset.univ : Finset (Fin n → Fin n)).filter fun p : Fin n → Fin n =>
                  Function.Surjective p)
                (by intro p; simp)
                (fun p : Fin n → Fin n => ∏ i : Fin n, x (p i))
          _ = (n.factorial : ℝ) * ∏ j : Fin n, x j := by
              exact putnam2004a4SurjSum n x
  calc
    (∑ S : Finset (Fin n),
        ((-1 : ℝ) ^ S.card / (n.factorial : ℝ)) *
          (∑ j : Fin n, (if j ∈ S then (0 : ℝ) else 1) * x j) ^ n)
      = (n.factorial : ℝ)⁻¹ *
          (∑ S : Finset (Fin n),
            (-1 : ℝ) ^ S.card *
              (∑ j : Fin n, (if j ∈ S then (0 : ℝ) else 1) * x j) ^ n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro S _
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    _ = (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * ∏ j : Fin n, x j) := by
          rw [hmain]
    _ = ∏ j : Fin n, x j := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

-- Note: uses (ℕ → Fin n → ℝ) instead of (Fin N → Fin n → ℝ)
/--
Show that for any positive integer $n$ there is an integer $N$ such that the product $x_1x_2 \cdots x_n$ can be expressed identically in the form $x_1x_2 \cdots x_n=\sum_{i=1}^Nc_i(a_{i1}x_1+a_{i2}x_2+\cdots+a_{in}x_n)^n$ where the $c_i$ are rational numbers and each $a_{ij}$ is one of the numbers $-1,0,1$.
-/
theorem putnam_2004_a4
  (n : ℕ) (npos : n > 0)
  (x : Fin n → ℝ)
  (avals : ℕ → (ℕ → Fin n → ℝ) → Prop)
  (havals : ∀ N a, avals N a ↔ ∀ (i : Fin N) (j : Fin n), (a i j = -1 ∨ a i j = 0 ∨ a i j = 1)) :
  ∃ (N : ℕ) (c : Fin N → ℚ) (a : ℕ → Fin n → ℝ),
    avals N a ∧
    (∏ i : Fin n, x i) = ∑ i : Fin N, c i * (∑ j : Fin n, a i j * x j) ^ n :=
by
  classical
  have _npos : n > 0 := npos
  let N : ℕ := Fintype.card (Finset (Fin n))
  let enc : Finset (Fin n) ≃ Fin N := Fintype.equivFin (Finset (Fin n))
  let dec : Fin N → Finset (Fin n) := fun i => enc.symm i
  let c : Fin N → ℚ := fun i => ((-1 : ℚ) ^ (dec i).card) / (n.factorial : ℚ)
  let a : ℕ → Fin n → ℝ := fun k j =>
    if h : k < N then
      if j ∈ dec ⟨k, h⟩ then 0 else 1
    else 0
  refine ⟨N, c, a, ?_, ?_⟩
  · rw [havals]
    intro i j
    dsimp [a]
    by_cases hi : (i : ℕ) < N
    · by_cases hj : j ∈ dec ⟨i, hi⟩ <;> simp [hi, hj]
    · simp [hi]
  · have hsum :
        (∑ i : Fin N, (c i : ℝ) * (∑ j : Fin n, a i j * x j) ^ n)
          =
        (∑ S : Finset (Fin n),
          ((-1 : ℝ) ^ S.card / (n.factorial : ℝ)) *
            (∑ j : Fin n, (if j ∈ S then (0 : ℝ) else 1) * x j) ^ n) := by
      refine Fintype.sum_equiv enc.symm _ _ ?_
      intro i
      dsimp [c, a, dec]
      simp [Rat.cast_div]
    rw [hsum, putnam2004a4Identity n x]
