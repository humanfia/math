import Submission.PolynomialUniqueness

namespace Submission.Helpers

open MvPolynomial

noncomputable def singleOut
    {σ : Type*} [DecidableEq σ] (i : σ) (p : MvPolynomial σ ℚ) :
    Polynomial (MvPolynomial {j : σ // j ≠ i} ℚ) :=
  MvPolynomial.optionEquivLeft ℚ {j : σ // j ≠ i}
    (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm p)

def replaceAt
    {σ α : Type*} [DecidableEq σ] (i : σ) (x : α)
    (v : σ → α) : σ → α :=
  fun j => if j = i then x else v j

lemma singleOut_eval
    {σ : Type*} [DecidableEq σ] (i : σ)
    (p : MvPolynomial σ ℚ) (v : σ → ℚ) (x : ℚ) :
    (Polynomial.map
        (MvPolynomial.eval (fun j : {j : σ // j ≠ i} => v j))
        (singleOut i p)).eval x =
      MvPolynomial.eval (replaceAt i x v) p := by
  rw [singleOut]
  rw [← MvPolynomial.optionEquivLeft_elim_eval]
  rw [MvPolynomial.eval_rename]
  apply congrArg (fun w => MvPolynomial.eval w p)
  funext j
  simp only [Function.comp_apply, replaceAt]
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji]

lemma singleOut_natDegree
    {σ : Type*} [DecidableEq σ] (i : σ) (p : MvPolynomial σ ℚ) :
    (singleOut i p).natDegree = p.degreeOf i := by
  exact (MvPolynomial.degreeOf_eq_natDegree i p).symm

lemma singleOut_ne_zero
    {σ : Type*} [DecidableEq σ] (i : σ) {p : MvPolynomial σ ℚ}
    (hp : p ≠ 0) :
    singleOut i p ≠ 0 := by
  exact (MvPolynomial.optionEquivLeft ℚ {j : σ // j ≠ i}).injective.ne
    ((MvPolynomial.renameEquiv ℚ (Equiv.optionSubtypeNe i).symm).injective.ne hp)

lemma exists_int_eval_leadingCoeff_singleOut_ne_zero
    {σ : Type*} [DecidableEq σ] (i : σ) {p : MvPolynomial σ ℚ}
    (hp : p ≠ 0) :
    ∃ v : {j : σ // j ≠ i} → ℤ,
      MvPolynomial.eval (intCastFun v) (singleOut i p).leadingCoeff ≠ 0 := by
  have hleading : (singleOut i p).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (singleOut_ne_zero i hp)
  by_contra h
  push Not at h
  apply hleading
  apply mvPolynomial_eq_of_int_eval_eq
  intro v
  rw [h v]
  simp

noncomputable def restrictAt
    {σ : Type*} [DecidableEq σ] (i : σ)
    (p : MvPolynomial σ ℚ) (v : σ → ℤ) : Polynomial ℚ :=
  Polynomial.map
    (MvPolynomial.eval (fun j : {j : σ // j ≠ i} => (v j : ℚ)))
    (singleOut i p)

lemma restrictAt_eval
    {σ : Type*} [DecidableEq σ] (i : σ)
    (p : MvPolynomial σ ℚ) (v : σ → ℤ) (x : ℤ) :
    (restrictAt i p v).eval (x : ℚ) =
      MvPolynomial.eval (intCastFun (replaceAt i x v)) p := by
  rw [restrictAt]
  have h := singleOut_eval i p (intCastFun v) (x : ℚ)
  calc
    (Polynomial.map
          (MvPolynomial.eval
            (fun j : {j : σ // j ≠ i} => (v j : ℚ)))
          (singleOut i p)).eval (x : ℚ) =
        MvPolynomial.eval (replaceAt i (x : ℚ) (intCastFun v)) p := h
    _ = MvPolynomial.eval (intCastFun (replaceAt i x v)) p := by
      apply congrArg (fun w => MvPolynomial.eval w p)
      funext j
      simp only [intCastFun, replaceAt]
      split_ifs <;> rfl

lemma restrictAt_natDegree_le
    {σ : Type*} [DecidableEq σ] (i : σ)
    (p : MvPolynomial σ ℚ) (v : σ → ℤ) :
    (restrictAt i p v).natDegree ≤ p.degreeOf i := by
  rw [restrictAt, ← singleOut_natDegree]
  exact Polynomial.natDegree_map_le

lemma restrictAt_coeff_degreeOf
    {σ : Type*} [DecidableEq σ] (i : σ)
    (p : MvPolynomial σ ℚ) (v : σ → ℤ) :
    (restrictAt i p v).coeff (p.degreeOf i) =
      MvPolynomial.eval
        (fun j : {j : σ // j ≠ i} => (v j : ℚ))
        (singleOut i p).leadingCoeff := by
  rw [restrictAt, Polynomial.coeff_map, ← singleOut_natDegree]
  rfl

lemma replaceAt_same_outside
    {σ α : Type*} [DecidableEq σ] (i : σ) (x : α)
    {v w : σ → α} (h : ∀ j, j ≠ i → v j = w j) :
    replaceAt i x v = replaceAt i x w := by
  funext j
  simp only [replaceAt]
  split_ifs with hji
  · rfl
  · exact h j hji

lemma restrictAt_eq_of_eq_outside
    {σ : Type*} [DecidableEq σ] (i : σ)
    (p : MvPolynomial σ ℚ) {v w : σ → ℤ}
    (h : ∀ j, j ≠ i → v j = w j) :
    restrictAt i p v = restrictAt i p w := by
  unfold restrictAt
  congr 2
  ext j
  exact_mod_cast h j j.property

lemma natDegree_comp_X_add_one (P : Polynomial ℚ) :
    (P.comp (Polynomial.X + Polynomial.C 1)).natDegree =
      P.natDegree := by
  rw [Polynomial.natDegree_comp]
  have hdegree :
      (Polynomial.X + Polynomial.C (1 : ℚ)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C 1
  rw [hdegree, Nat.mul_one]

lemma coeff_comp_X_add_one_of_natDegree_le
    (P : Polynomial ℚ) (k : ℕ) (hk : P.natDegree ≤ k) :
    (P.comp (Polynomial.X + Polynomial.C 1)).coeff k =
      P.coeff k := by
  rcases hk.eq_or_lt with rfl | hk
  · change
      (P.comp (Polynomial.X + Polynomial.C 1)).coeff P.natDegree =
        P.leadingCoeff
    rw [← natDegree_comp_X_add_one P]
    change
      (P.comp (Polynomial.X + Polynomial.C 1)).leadingCoeff =
        P.leadingCoeff
    have hdegree :
        (Polynomial.X + Polynomial.C (1 : ℚ)).natDegree = 1 :=
      Polynomial.natDegree_X_add_C 1
    rw [Polynomial.leadingCoeff_comp (by rw [hdegree]; exact one_ne_zero)]
    have hmonic :
        (Polynomial.X + Polynomial.C (1 : ℚ)).Monic :=
      Polynomial.monic_X_add_C 1
    rw [hmonic.leadingCoeff, one_pow, mul_one]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk,
      Polynomial.coeff_eq_zero_of_natDegree_lt]
    rw [natDegree_comp_X_add_one]
    exact hk

@[simp]
lemma bothAt_adjacentLeft (i n : ℕ) :
    bothAt i n (adjacentLeft i n) = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change bothAt i n (adjacentLeft i n) = 1
      exact ih

@[simp]
lemma bothAt_adjacentRight (i n : ℕ) :
    bothAt i n (adjacentRight i n) = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change bothAt i n (adjacentRight i n) = 1
      exact ih

@[simp]
lemma secondAt_adjacentLeft (i n : ℕ) :
    secondAt i n (adjacentLeft i n) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change secondAt i n (adjacentLeft i n) = 0
      exact ih

@[simp]
lemma secondAt_adjacentRight (i n : ℕ) :
    secondAt i n (adjacentRight i n) = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change secondAt i n (adjacentRight i n) = 1
      exact ih

lemma bothAt_eq_secondAt_of_ne
    (i n : ℕ) (j : Fin (n + i + 2))
    (hj : j ≠ adjacentLeft i n) :
    bothAt i n j = secondAt i n j := by
  induction i with
  | zero =>
      revert hj
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hj
        apply False.elim
        apply hj
        apply Fin.ext
        rfl
      · intro _hj
        rfl
  | succ i ih =>
      revert hj
      refine Fin.cases ?_ (fun j => ?_) j
      · intro _hj
        rfl
      · intro hj
        change bothAt i n j = secondAt i n j
        apply ih
        intro h
        subst j
        apply hj
        apply Fin.ext
        simp [adjacentLeft]

lemma addRows_replaceAt_both
    (i n : ℕ) (row : Fin (n + i + 2) → ℤ) (x : ℤ) :
    addRows (replaceAt (adjacentLeft i n) x row) (bothAt i n) =
      replaceAt (adjacentLeft i n) (x + 1)
        (addRows row (secondAt i n)) := by
  funext j
  by_cases hj : j = adjacentLeft i n
  · subst j
    simp [addRows, replaceAt]
  · simp only [addRows, replaceAt, if_neg hj]
    rw [bothAt_eq_secondAt_of_ne i n j hj]

lemma addRows_replaceAt_second
    (i n : ℕ) (row : Fin (n + i + 2) → ℤ) (x : ℤ) :
    addRows (replaceAt (adjacentLeft i n) x row) (secondAt i n) =
      replaceAt (adjacentLeft i n) x
        (addRows row (secondAt i n)) := by
  funext j
  by_cases hj : j = adjacentLeft i n
  · subst j
    simp [addRows, replaceAt]
  · simp [addRows, replaceAt, hj]

lemma swapAt_replaceAt_left
    (i n : ℕ) (row : Fin (n + i + 2) → ℤ) (x : ℤ) :
    swapAt i n (replaceAt (adjacentLeft i n) x row) =
      replaceAt (adjacentRight i n) x (swapAt i n row) := by
  rw [swapAt_eq_comp_adjacentPerm, swapAt_eq_comp_adjacentPerm]
  funext j
  simp only [Function.comp_apply, adjacentPerm, replaceAt]
  have hlr : adjacentLeft i n ≠ adjacentRight i n := by
    intro h
    have hv := congrArg Fin.val h
    simp [adjacentLeft, adjacentRight] at hv
  by_cases hjr : j = adjacentRight i n
  · subst j
    simp only [Equiv.swap_apply_right, if_pos]
  · by_cases hjl : j = adjacentLeft i n
    · subst j
      simp only [Equiv.swap_apply_left, if_neg hlr, if_neg hlr.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hjl hjr]
      simp only [if_neg hjl, if_neg hjr]

lemma addRows_replaceAt_right
    (i n : ℕ) (row c : Fin (n + i + 2) → ℤ) (x : ℤ) :
    addRows (replaceAt (adjacentRight i n) x row) c =
      replaceAt (adjacentRight i n)
        (x + c (adjacentRight i n)) (addRows row c) := by
  funext j
  by_cases hj : j = adjacentRight i n
  · subst j
    simp [addRows, replaceAt]
  · simp [addRows, replaceAt, hj]

lemma degreeOf_adjacent_le_of_fullShiftRat
    (i n : ℕ) (p : MvPolynomial (Fin (n + i + 2)) ℚ)
    (f : (Fin (n + i + 2) → ℤ) → ℚ)
    (hrep : ∀ row, MvPolynomial.eval (intCastFun row) p = f row)
    (hfull : IsFullyShiftAntisymmetricRat (n + i + 2) f) :
    p.degreeOf (adjacentLeft i n) ≤
      p.degreeOf (adjacentRight i n) := by
  by_cases hp : p = 0
  · simp [hp]
  by_contra hle
  have hdegree :
      p.degreeOf (adjacentRight i n) <
        p.degreeOf (adjacentLeft i n) := by
    omega
  obtain ⟨u, hu⟩ :=
    exists_int_eval_leadingCoeff_singleOut_ne_zero
      (adjacentLeft i n) hp
  let row : Fin (n + i + 2) → ℤ := fun j =>
    if hj : j = adjacentLeft i n then 0 else u ⟨j, hj⟩
  let swapped := swapAt i n row
  let P := restrictAt (adjacentLeft i n) p row
  let Q := restrictAt (adjacentLeft i n) p
    (addRows row (secondAt i n))
  let R₀ := restrictAt (adjacentRight i n) p swapped
  let Rb := restrictAt (adjacentRight i n) p
    (addRows swapped (bothAt i n))
  let Rs := restrictAt (adjacentRight i n) p
    (addRows swapped (secondAt i n))
  let shift : Polynomial ℚ := Polynomial.X + Polynomial.C 1
  let Z : Polynomial ℚ :=
    P + Q.comp shift - Q + (R₀ + Rb.comp shift - Rs.comp shift)
  have hPcoeff :
      P.coeff (p.degreeOf (adjacentLeft i n)) ≠ 0 := by
    dsimp only [P]
    rw [restrictAt_coeff_degreeOf]
    have hvalues :
        (fun j : {j : Fin (n + i + 2) // j ≠ adjacentLeft i n} =>
            (row j : ℚ)) =
          intCastFun u := by
      funext j
      dsimp only [row, intCastFun]
      rw [dif_neg j.property]
    rw [hvalues]
    exact hu
  have hZ : Z = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_
      (Set.infinite_range_of_injective Int.cast_injective)
    intro t ht
    rcases ht with ⟨t, rfl⟩
    change Z.eval (t : ℚ) = 0
    have hcast : (t : ℚ) + 1 = ((t + 1 : ℤ) : ℚ) := by
      push_cast
      rfl
    have hboth := addRows_replaceAt_both i n row t
    have hsecond := addRows_replaceAt_second i n row t
    have hswap := swapAt_replaceAt_left i n row t
    have hswapBoth :=
      addRows_replaceAt_right i n swapped (bothAt i n) t
    have hswapSecond :=
      addRows_replaceAt_right i n swapped (secondAt i n) t
    rw [← hswap] at hswapBoth hswapSecond
    simp only [Z, shift, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C,
      hcast]
    rw [restrictAt_eval, restrictAt_eval, restrictAt_eval,
      restrictAt_eval, restrictAt_eval, restrictAt_eval]
    rw [← hboth, ← hsecond, ← hswap]
    rw [bothAt_adjacentRight] at hswapBoth
    rw [secondAt_adjacentRight] at hswapSecond
    rw [← hswapBoth, ← hswapSecond]
    rw [hrep, hrep, hrep, hrep, hrep, hrep]
    have hrelation :=
      fullyShiftAntisymmetricRat_relation_at i n f hfull
        (replaceAt (adjacentLeft i n) t row)
    linarith
  have hQdegree :
      Q.natDegree ≤ p.degreeOf (adjacentLeft i n) := by
    exact restrictAt_natDegree_le _ _ _
  have hR₀degree :
      R₀.natDegree < p.degreeOf (adjacentLeft i n) :=
    (restrictAt_natDegree_le _ _ _).trans_lt hdegree
  have hRbdegree :
      Rb.natDegree < p.degreeOf (adjacentLeft i n) :=
    (restrictAt_natDegree_le _ _ _).trans_lt hdegree
  have hRsdegree :
      Rs.natDegree < p.degreeOf (adjacentLeft i n) :=
    (restrictAt_natDegree_le _ _ _).trans_lt hdegree
  have hcoeff := congrArg
    (fun W : Polynomial ℚ =>
      W.coeff (p.degreeOf (adjacentLeft i n))) hZ
  simp only [Z, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_zero] at hcoeff
  rw [coeff_comp_X_add_one_of_natDegree_le Q
      (p.degreeOf (adjacentLeft i n)) hQdegree,
    coeff_comp_X_add_one_of_natDegree_le Rb
      (p.degreeOf (adjacentLeft i n)) hRbdegree.le,
    coeff_comp_X_add_one_of_natDegree_le Rs
      (p.degreeOf (adjacentLeft i n)) hRsdegree.le] at hcoeff
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hR₀degree,
    Polynomial.coeff_eq_zero_of_natDegree_lt hRbdegree,
    Polynomial.coeff_eq_zero_of_natDegree_lt hRsdegree] at hcoeff
  apply hPcoeff
  linarith

noncomputable def signedRename
    {σ τ : Type*} (e : σ ≃ τ) (p : MvPolynomial σ ℚ) :
    MvPolynomial τ ℚ :=
  mvSubst p (fun i => -X (e i))

lemma degreeOf_signedRename_le
    {σ τ : Type*} (e : σ ≃ τ) (p : MvPolynomial σ ℚ) (i : σ) :
    (signedRename e p).degreeOf (e i) ≤ p.degreeOf i := by
  classical
  change
    (p.eval₂ C (fun j => -X (e j))).degreeOf (e i) ≤
      p.degreeOf i
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  simp only [MvPolynomial.eval₂_sum]
  refine (MvPolynomial.degreeOf_sum_le (e i) p.support
    (fun d => MvPolynomial.eval₂ C (fun j => -X (e j))
      (MvPolynomial.monomial d (p.coeff d)))).trans ?_
  rw [Finset.sup_le_iff]
  intro d hd
  simp only [MvPolynomial.eval₂_monomial]
  refine (MvPolynomial.degreeOf_mul_le (e i) _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_prod_le (e i) d.support
    (fun j => (-X (e j)) ^ d j)).trans ?_
  calc
    (∑ j ∈ d.support,
        ((-X (e j) : MvPolynomial τ ℚ) ^ d j).degreeOf (e i)) ≤
        ∑ j ∈ d.support,
          d j * (-X (e j) : MvPolynomial τ ℚ).degreeOf (e i) := by
      apply Finset.sum_le_sum
      intro j hj
      exact MvPolynomial.degreeOf_pow_le (e i) (-X (e j)) (d j)
    _ = ∑ j ∈ d.support,
          d j * (if i = j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X]
      rw [e.injective.eq_iff]
    _ = d i := by
      by_cases hi : i ∈ d.support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hji
          simp [hji.symm]
        · exact fun h => (h hi).elim
      · have hdi : d i = 0 := Finsupp.notMem_support_iff.mp hi
        rw [hdi]
        apply Finset.sum_eq_zero
        intro j hj
        have hji : i ≠ j := by
          intro h
          subst j
          exact hi hj
        simp [hji]
    _ ≤ p.degreeOf i :=
      MvPolynomial.monomial_le_degreeOf i hd

lemma signedRename_symm_signedRename
    {σ τ : Type*} (e : σ ≃ τ) (p : MvPolynomial σ ℚ) :
    signedRename e.symm (signedRename e p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp [signedRename, mvSubst]
  | add p q hp hq =>
      simp only [signedRename, mvSubst, MvPolynomial.eval₂_add] at hp hq ⊢
      rw [hp, hq]
  | mul_X p i hp =>
      simp only [signedRename, mvSubst, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_neg] at hp ⊢
      rw [hp]
      simp

lemma degreeOf_signedRename_eq
    {σ τ : Type*} (e : σ ≃ τ) (p : MvPolynomial σ ℚ) (i : σ) :
    (signedRename e p).degreeOf (e i) = p.degreeOf i := by
  apply Nat.le_antisymm
  · exact degreeOf_signedRename_le e p i
  · have h :=
      degreeOf_signedRename_le e.symm (signedRename e p) (e i)
    rw [signedRename_symm_signedRename] at h
    simpa using h

noncomputable def reverseNegPolynomial
    (n : ℕ) (p : MvPolynomial (Fin n) ℚ) :
    MvPolynomial (Fin n) ℚ :=
  signedRename Fin.revPerm p

lemma reverseNegPolynomial_eval
    (n : ℕ) (p : MvPolynomial (Fin n) ℚ)
    (row : Fin n → ℤ) :
    MvPolynomial.eval (intCastFun row) (reverseNegPolynomial n p) =
      MvPolynomial.eval (intCastFun (reverseNeg row)) p := by
  rw [reverseNegPolynomial, signedRename, eval_mvSubst]
  apply congrArg (fun v => MvPolynomial.eval v p)
  funext i
  simp [intCastFun, reverseNeg]

lemma degreeOf_reverseNegPolynomial
    (n : ℕ) (p : MvPolynomial (Fin n) ℚ) (i : Fin n) :
    (reverseNegPolynomial n p).degreeOf i.rev =
      p.degreeOf i := by
  exact degreeOf_signedRename_eq Fin.revPerm p i

lemma reverseNegPolynomial_generalizedTrianglePolynomialFin
    (n : ℕ) :
    reverseNegPolynomial n (generalizedTrianglePolynomialFin n) =
      generalizedTrianglePolynomialFin n := by
  apply mvPolynomial_eq_of_int_eval_eq
  intro row
  rw [reverseNegPolynomial_eval,
    generalizedTrianglePolynomialFin_eval,
    generalizedTrianglePolynomialFin_eval,
    generalizedTriangleCount_reverseNeg]

lemma degreeOf_zero_generalizedTrianglePolynomialFin_le
    (m : ℕ) :
    (generalizedTrianglePolynomialFin (m + 1)).degreeOf 0 ≤ m := by
  exact degreeOf_zero_le_of_fullShiftRat m
    (generalizedTrianglePolynomialFin (m + 1))
    (fun row => (generalizedTriangleCount (m + 1) row : ℚ))
    (generalizedTrianglePolynomialFin_eval (m + 1))
    (fullyShiftAntisymmetric_cast (m + 1)
      (generalizedTriangleCount (m + 1))
      (generalizedTriangleCount_isFullyShiftAntisymmetric (m + 1)))
    (totalDegree_generalizedTrianglePolynomialFin_le (m + 1))

lemma degreeOf_last_generalizedTrianglePolynomialFin_le
    (m : ℕ) :
    (generalizedTrianglePolynomialFin (m + 1)).degreeOf (Fin.last m) ≤ m := by
  have hdegree := degreeOf_reverseNegPolynomial (m + 1)
    (generalizedTrianglePolynomialFin (m + 1)) (Fin.last m)
  rw [reverseNegPolynomial_generalizedTrianglePolynomialFin] at hdegree
  rw [Fin.rev_last] at hdegree
  rw [← hdegree]
  exact degreeOf_zero_generalizedTrianglePolynomialFin_le m

lemma degreeOf_adjacent_le_of_fullShiftRat_cast
    (i n m : ℕ) (hsize : n + i + 2 = m)
    (p : MvPolynomial (Fin m) ℚ)
    (f : (Fin m → ℤ) → ℚ)
    (hrep : ∀ row, MvPolynomial.eval (intCastFun row) p = f row)
    (hfull : IsFullyShiftAntisymmetricRat m f) :
    p.degreeOf ⟨i, by omega⟩ ≤ p.degreeOf ⟨i + 1, by omega⟩ := by
  subst m
  simpa [adjacentLeft, adjacentRight] using
    degreeOf_adjacent_le_of_fullShiftRat i n p f hrep hfull

lemma degreeOf_castSucc_le_succ_of_fullShiftRat
    (m : ℕ) (j : Fin m) (p : MvPolynomial (Fin (m + 1)) ℚ)
    (f : (Fin (m + 1) → ℤ) → ℚ)
    (hrep : ∀ row, MvPolynomial.eval (intCastFun row) p = f row)
    (hfull : IsFullyShiftAntisymmetricRat (m + 1) f) :
    p.degreeOf j.castSucc ≤ p.degreeOf j.succ := by
  let n := m - (j.1 + 1)
  have hsize : n + j.1 + 2 = m + 1 := by
    dsimp only [n]
    omega
  have h :=
    degreeOf_adjacent_le_of_fullShiftRat_cast
      j.1 n (m + 1) hsize p f hrep hfull
  calc
    p.degreeOf j.castSucc =
        p.degreeOf (⟨j.1, by omega⟩ : Fin (m + 1)) := by
      congr 1
    _ ≤ p.degreeOf (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) := h
    _ = p.degreeOf j.succ := by
      congr 1

lemma degreeOf_generalizedTrianglePolynomialFin_le
    (m : ℕ) (j : Fin (m + 1)) :
    (generalizedTrianglePolynomialFin (m + 1)).degreeOf j ≤ m := by
  let p := generalizedTrianglePolynomialFin (m + 1)
  let f : (Fin (m + 1) → ℤ) → ℚ :=
    fun row => (generalizedTriangleCount (m + 1) row : ℚ)
  have hrep : ∀ row, MvPolynomial.eval (intCastFun row) p = f row :=
    generalizedTrianglePolynomialFin_eval (m + 1)
  have hfull : IsFullyShiftAntisymmetricRat (m + 1) f :=
    fullyShiftAntisymmetric_cast (m + 1)
      (generalizedTriangleCount (m + 1))
      (generalizedTriangleCount_isFullyShiftAntisymmetric (m + 1))
  have hmonotone : Monotone (fun i => p.degreeOf i) := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    exact degreeOf_castSucc_le_succ_of_fullShiftRat
      m i p f hrep hfull
  exact (hmonotone (Fin.le_last j)).trans
    (degreeOf_last_generalizedTrianglePolynomialFin_le m)

lemma degreeOf_mvSubst_le_degreeOf_of_single
    {σ τ : Type*} (p : MvPolynomial σ ℚ)
    (q : σ → MvPolynomial τ ℚ) (target : τ) (source : σ)
    (hsource : (q source).degreeOf target ≤ 1)
    (hother : ∀ i, i ≠ source → (q i).degreeOf target = 0) :
    (mvSubst p q).degreeOf target ≤ p.degreeOf source := by
  classical
  change (p.eval₂ C q).degreeOf target ≤ p.degreeOf source
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  simp only [MvPolynomial.eval₂_sum]
  refine (MvPolynomial.degreeOf_sum_le target p.support
    (fun d => MvPolynomial.eval₂ C q
      (MvPolynomial.monomial d (p.coeff d)))).trans ?_
  rw [Finset.sup_le_iff]
  intro d hd
  simp only [MvPolynomial.eval₂_monomial]
  refine (MvPolynomial.degreeOf_mul_le target _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_prod_le target d.support
    (fun i => q i ^ d i)).trans ?_
  calc
    (∑ i ∈ d.support, (q i ^ d i).degreeOf target) ≤
        ∑ i ∈ d.support, d i * (q i).degreeOf target := by
      apply Finset.sum_le_sum
      intro i hi
      exact MvPolynomial.degreeOf_pow_le target (q i) (d i)
    _ ≤ ∑ i ∈ d.support, if i = source then d i else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases his : i = source
      · subst i
        simpa using Nat.mul_le_mul_left (d source) hsource
      · rw [hother i his]
        simp [his]
    _ = d source := by
      by_cases hs : source ∈ d.support
      · rw [Finset.sum_eq_single source]
        · simp
        · intro i hi his
          simp [his]
        · exact fun h => (h hs).elim
      · have hdsource : d source = 0 :=
          Finsupp.notMem_support_iff.mp hs
        rw [hdsource]
        apply Finset.sum_eq_zero
        intro i hi
        have his : i ≠ source := by
          intro h
          subst i
          exact hs hi
        simp [his]
    _ ≤ p.degreeOf source :=
      MvPolynomial.monomial_le_degreeOf source hd

lemma degreeOf_mvSubst_cons_zero_le
    (m : ℕ) (p : MvPolynomial (Fin (m + 2)) ℚ)
    (i : Fin (m + 1)) :
    (mvSubst p (Fin.cases 0 fun j => X j)).degreeOf i ≤
      p.degreeOf i.succ := by
  apply degreeOf_mvSubst_le_degreeOf_of_single
  · simp
  · intro j hj
    revert hj
    refine Fin.cases ?_ (fun k => ?_) j
    · intro hj
      simp
    · intro hj
      have hki : k ≠ i := by
        intro hki
        subst k
        exact hj rfl
      simp [MvPolynomial.degreeOf_X, hki.symm]

lemma degreeOf_mvSubst_snoc_const_le
    (m : ℕ) (p : MvPolynomial (Fin (m + 2)) ℚ)
    (c : ℚ) (i : Fin (m + 1)) :
    (mvSubst p (Fin.lastCases (C c) fun j => X j)).degreeOf i ≤
      p.degreeOf i.castSucc := by
  apply degreeOf_mvSubst_le_degreeOf_of_single
  · simp
  · intro j hj
    revert hj
    refine Fin.lastCases ?_ (fun k => ?_) j
    · intro hj
      simp
    · intro hj
      have hki : k ≠ i := by
        intro hki
        subst k
        exact hj rfl
      simp [MvPolynomial.degreeOf_X, hki.symm]

lemma degreeOf_cyclicResidualPolynomial_le
    (n : ℕ) (s : ℤ) (i : Fin (n + 1)) :
    (cyclicResidualPolynomial n s).degreeOf i ≤ n + 1 := by
  rw [cyclicResidualPolynomial]
  refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mvSubst_cons_zero_le n
      (generalizedTrianglePolynomialFin (n + 2)) i).trans
        (degreeOf_generalizedTrianglePolynomialFin_le (n + 1) i.succ)
  · refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    exact (degreeOf_mvSubst_snoc_const_le n
      (generalizedTrianglePolynomialFin (n + 2))
      (-((n + 2 : ℕ) : ℚ)) i).trans
        (degreeOf_generalizedTrianglePolynomialFin_le
          (n + 1) i.castSucc)

noncomputable def directionalDerivative
    {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℚ) :
    MvPolynomial σ ℚ :=
  ∑ i, MvPolynomial.pderiv i p

lemma coeff_pderiv
    {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℚ) (i : σ) (e : σ →₀ ℕ) :
    (MvPolynomial.pderiv i p).coeff e =
      ((e i + 1 : ℕ) : ℚ) *
        p.coeff (e + Finsupp.single i 1) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, MvPolynomial.coeff_add, hp, hq]
      ring
  | monomial d a =>
      simp only [MvPolynomial.pderiv_monomial,
        MvPolynomial.coeff_monomial]
      split_ifs with hleft hright
      · subst d
        simp [Finsupp.add_apply]
        ring
      · have hdi : d i = 0 := by
          by_contra hdi
          apply hright
          rw [← hleft]
          exact (Finsupp.sub_add_single_one_cancel hdi).symm
        simp [hdi]
      · simp_all
      · simp

noncomputable def commonTranslate
    {σ : Type*} (p : MvPolynomial σ ℚ) :
    MvPolynomial (Option σ) ℚ :=
  mvSubst p (fun i => X (some i) + X none)

noncomputable def dropCommon
    {σ : Type*} (p : MvPolynomial (Option σ) ℚ) :
    MvPolynomial σ ℚ :=
  mvSubst p (fun o => match o with
    | none => 0
    | some i => X i)

lemma dropCommon_commonTranslate
    {σ : Type*} (p : MvPolynomial σ ℚ) :
    dropCommon (commonTranslate p) = p := by
  simp only [dropCommon, commonTranslate, mvSubst]
  rw [← MvPolynomial.eval₂_assoc]
  simp

lemma directionalDerivative_mul_X
    {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℚ) (i : σ) :
    directionalDerivative (p * X i) =
      directionalDerivative p * X i + p := by
  classical
  rw [directionalDerivative]
  simp_rw [MvPolynomial.pderiv_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp [directionalDerivative, MvPolynomial.pderiv_X,
    Pi.single_apply]

lemma pderiv_none_commonTranslate
    {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℚ) :
    MvPolynomial.pderiv none (commonTranslate p) =
      commonTranslate (directionalDerivative p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp [commonTranslate, directionalDerivative, mvSubst]
  | add p q hp hq =>
      rw [show commonTranslate (p + q) =
          commonTranslate p + commonTranslate q by
        simp [commonTranslate, mvSubst]]
      rw [map_add, hp, hq]
      rw [show directionalDerivative (p + q) =
          directionalDerivative p + directionalDerivative q by
        simp [directionalDerivative, Finset.sum_add_distrib]]
      simp [commonTranslate, mvSubst]
  | mul_X p i hp =>
      rw [directionalDerivative_mul_X]
      rw [show commonTranslate (p * X i) =
          commonTranslate p * (X (some i) + X none) by
        simp [commonTranslate, mvSubst]]
      rw [MvPolynomial.pderiv_mul, hp]
      simp [commonTranslate, mvSubst]

lemma commonTranslate_eq_rename
    {σ : Type*} (p : MvPolynomial σ ℚ)
    (htranslate : ∀ c : ℤ,
      mvSubst p (fun i => X i + C (c : ℚ)) = p) :
    commonTranslate p = MvPolynomial.rename some p := by
  apply mvPolynomial_eq_of_int_eval_eq
  intro v
  rw [commonTranslate, eval_mvSubst, MvPolynomial.eval_rename]
  let row : σ → ℤ := fun i => v (some i)
  let c : ℤ := v none
  have hleft :
      MvPolynomial.eval (intCastFun v) ∘
          (fun i => X (some i) + X none) =
        intCastFun (fun i => row i + c) := by
    funext i
    simp [intCastFun, row, c]
  have hright :
      intCastFun v ∘ some = intCastFun row := by
    funext i
    rfl
  rw [hleft, hright]
  have h := congrArg (MvPolynomial.eval (intCastFun row))
    (htranslate c)
  rw [eval_mvSubst] at h
  have hvalues :
      MvPolynomial.eval (intCastFun row) ∘
          (fun i => X i + C (c : ℚ)) =
        intCastFun (fun i => row i + c) := by
    funext i
    simp [intCastFun]
  rw [hvalues] at h
  exact h

lemma pderiv_none_rename_some
    {σ : Type*} (p : MvPolynomial σ ℚ) :
    MvPolynomial.pderiv none (MvPolynomial.rename some p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp
  | add p q hp hq =>
      simp [hp, hq]
  | mul_X p i hp =>
      simp [hp]

lemma directionalDerivative_eq_zero
    {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℚ)
    (htranslate : ∀ c : ℤ,
      mvSubst p (fun i => X i + C (c : ℚ)) = p) :
    directionalDerivative p = 0 := by
  have hcommon := commonTranslate_eq_rename p htranslate
  have hderiv := congrArg (MvPolynomial.pderiv (none : Option σ)) hcommon
  rw [pderiv_none_commonTranslate, pderiv_none_rename_some] at hderiv
  have hdrop := congrArg dropCommon hderiv
  rw [dropCommon_commonTranslate] at hdrop
  simpa [dropCommon, mvSubst] using hdrop

lemma exists_missing_exponent
    {N : ℕ} (d : Fin N →₀ ℕ) (hinj : Function.Injective d)
    (hbound : ∀ i, d i ≤ N)
    (hlarge : Nat.choose N 2 < d.degree) :
    ∃ (r : ℕ) (a : Fin N),
      r < N ∧
        (∀ i, d i ≠ r) ∧
        d a = r + 1 ∧
        ∀ k, k ≤ N → k ≠ r → ∃ i, d i = k := by
  classical
  let s : Finset ℕ := Finset.univ.image d
  have hcard : s.card = N := by
    dsimp only [s]
    rw [Finset.card_image_of_injective Finset.univ hinj]
    simp
  have hsubset : s ⊆ Finset.range (N + 1) := by
    intro k hk
    rw [Finset.mem_range]
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    have hiBound := hbound i
    omega
  have hmissing : ∃ r, r < N ∧ r ∉ s := by
    by_contra h
    have hall : ∀ r, r < N → r ∈ s := by
      intro r hr
      by_contra hrs
      exact h ⟨r, hr, hrs⟩
    have hrange : Finset.range N ⊆ s := by
      intro r hr
      exact hall r (Finset.mem_range.mp hr)
    have heq : Finset.range N = s :=
      Finset.eq_of_subset_of_card_le hrange (by simp [hcard])
    have hsum :
        d.degree = Nat.choose N 2 := by
      calc
        d.degree = ∑ i : Fin N, d i := by
          rw [Finsupp.degree_eq_sum]
        _ = ∑ k ∈ s, k := by
          dsimp only [s]
          rw [Finset.sum_image]
          exact hinj.injOn
        _ = ∑ k ∈ Finset.range N, k := by rw [heq]
        _ = Nat.choose N 2 := by
          simp [Finset.sum_range_id, Nat.choose_two_right]
    omega
  obtain ⟨r, hr, hrs⟩ := hmissing
  let t := (Finset.range (N + 1)).erase r
  have hst : s ⊆ t := by
    intro k hk
    have hkr : k ≠ r := by
      intro h
      subst k
      exact hrs hk
    exact Finset.mem_erase.mpr ⟨hkr, hsubset hk⟩
  have htcard : t.card = N := by
    dsimp only [t]
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega))]
    simp
  have hst_eq : s = t :=
    Finset.eq_of_subset_of_card_le hst (by simp [hcard, htcard])
  have hcover :
      ∀ k, k ≤ N → k ≠ r → ∃ i : Fin N, d i = k := by
    intro k hkN hkr
    have hkt : k ∈ t := by
      exact Finset.mem_erase.mpr
        ⟨hkr, Finset.mem_range.mpr (by omega)⟩
    have hks : k ∈ s := by rw [hst_eq]; exact hkt
    rcases Finset.mem_image.mp hks with ⟨i, hi, hik⟩
    exact ⟨i, hik⟩
  obtain ⟨a, ha⟩ := hcover (r + 1) (by omega) (by omega)
  refine ⟨r, a, hr, ?_, ha, hcover⟩
  intro i hdi
  apply hrs
  dsimp only [s]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hdi⟩

lemma totalDegree_le_choose_of_translation
    (N : ℕ) (p : MvPolynomial (Fin N) ℚ)
    (f : (Fin N → ℤ) → ℚ)
    (hrep : ∀ row, MvPolynomial.eval (intCastFun row) p = f row)
    (hfull : IsFullyShiftAntisymmetricRat N f)
    (htranslate : ∀ c : ℤ,
      mvSubst p (fun i => X i + C (c : ℚ)) = p)
    (hcoord : ∀ i, p.degreeOf i ≤ N) :
    p.totalDegree ≤ Nat.choose N 2 := by
  cases N with
  | zero =>
      simp only [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro d hd
      have hd0 : d = 0 := by
        ext i
        exact Fin.elim0 i
      subst d
      simp
  | succ m =>
      by_contra hle
      have hlarge :
          Nat.choose (m + 1) 2 < p.totalDegree := by
        omega
      have hp : p ≠ 0 := by
        intro hp
        subst p
        simp at hlarge
      have hsupp : p.support.Nonempty :=
        MvPolynomial.support_nonempty.mpr hp
      obtain ⟨d, hd, hdegree⟩ :=
        p.support.exists_mem_eq_sup hsupp (fun e => e.degree)
      have hdegree' : d.degree = p.totalDegree := by
        simpa only [MvPolynomial.totalDegree, Finsupp.degree_apply,
          Finsupp.sum] using hdegree.symm
      let H := MvPolynomial.homogeneousComponent p.totalDegree p
      have hdH : d ∈ H.support := by
        dsimp only [H]
        rw [MvPolynomial.support_homogeneousComponent]
        exact Finset.mem_filter.mpr ⟨hd, hdegree'⟩
      have hperm (e : Equiv.Perm (Fin (m + 1))) :
          MvPolynomial.rename e H =
            ((Equiv.Perm.sign e : ℤˣ) : ℤ) • H := by
        dsimp only [H]
        exact homogeneousComponent_rename_perm_rat m p f hrep hfull
          p.totalDegree le_rfl e
      have hinj : Function.Injective d :=
        exponent_injective_of_rename_sign H hperm hdH
      have hdbound : ∀ i, d i ≤ m + 1 := by
        intro i
        exact (MvPolynomial.monomial_le_degreeOf i hd).trans (hcoord i)
      obtain ⟨r, a, hr, hmissing, ha, hcover⟩ :=
        exists_missing_exponent d hinj hdbound
          (hlarge.trans_eq hdegree'.symm)
      let e := d - Finsupp.single a 1
      have hea : e a = r := by
        dsimp only [e]
        simp [ha]
      have hei (i : Fin (m + 1)) (hia : i ≠ a) :
          e i = d i := by
        dsimp only [e]
        simp [hia]
      have hsingle : Finsupp.single a 1 ≤ d := by
        intro i
        by_cases hia : i = a
        · subst i
          simp [ha]
        · simp [hia]
      have hed : e + Finsupp.single a 1 = d := by
        dsimp only [e]
        exact tsub_add_cancel_of_le hsingle
      have hdegree_e : e.degree + 1 = d.degree := by
        calc
          e.degree + 1 =
              (e + Finsupp.single a 1).degree := by simp
          _ = d.degree := congrArg Finsupp.degree hed
      have hdegree_source (i : Fin (m + 1)) :
          (e + Finsupp.single i 1).degree = d.degree := by
        calc
          (e + Finsupp.single i 1).degree = e.degree + 1 := by simp
          _ = d.degree := hdegree_e
      have hderiv : directionalDerivative p = 0 :=
        directionalDerivative_eq_zero p htranslate
      have htermzero (i : Fin (m + 1)) (hia : i ≠ a) :
          p.coeff (e + Finsupp.single i 1) = 0 := by
        by_contra hgcoeff
        let g := e + Finsupp.single i 1
        have hgmem : g ∈ p.support :=
          MvPolynomial.mem_support_iff.mpr hgcoeff
        have hgdegree : g.degree = p.totalDegree := by
          exact (hdegree_source i).trans hdegree'
        have hgH : g ∈ H.support := by
          dsimp only [H]
          rw [MvPolynomial.support_homogeneousComponent]
          exact Finset.mem_filter.mpr ⟨hgmem, hgdegree⟩
        have hginj : Function.Injective g :=
          exponent_injective_of_rename_sign H hperm hgH
        by_cases hiN : d i = m + 1
        · have hgi : g i = m + 2 := by
            dsimp only [g]
            simp [hei i hia, hiN]
          have hmonomial :=
            MvPolynomial.monomial_le_degreeOf i hgmem
          have hpcoord := hcoord i
          rw [hgi] at hmonomial
          omega
        · have hiN' : d i < m + 1 := by
            have := hdbound i
            omega
          let k := d i + 1
          by_cases hkr : k = r
          · have hga : g a = r := by
              dsimp only [g]
              simp [hea, hia]
            have hgi : g i = r := by
              dsimp only [g]
              simp [hei i hia, k, hkr]
            have hai : a = i :=
              hginj (hga.trans hgi.symm)
            exact hia hai.symm
          · obtain ⟨b, hb⟩ :=
              hcover k (by dsimp only [k]; omega) hkr
            have hbi : b ≠ i := by
              intro h
              subst b
              dsimp only [k] at hb
              omega
            have hba : b ≠ a := by
              intro h
              subst b
              rw [ha] at hb
              have hdir := hmissing i
              dsimp only [k] at hb
              omega
            have hgb : g b = k := by
              dsimp only [g]
              simp [hei b hba, hb, hbi]
            have hgi : g i = k := by
              dsimp only [g]
              simp [hei i hia, k]
            have hbi' : b = i :=
              hginj (hgb.trans hgi.symm)
            exact hbi hbi'
      have hcoeff := congrArg
        (fun q : MvPolynomial (Fin (m + 1)) ℚ => q.coeff e) hderiv
      have hsum :
          (∑ i : Fin (m + 1),
              ((e i + 1 : ℕ) : ℚ) *
                p.coeff (e + Finsupp.single i 1)) = 0 := by
        simpa only [directionalDerivative,
          MvPolynomial.coeff_sum, coeff_pderiv,
          MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using hcoeff
      rw [Finset.sum_eq_single a
        (fun i _ hia => by rw [htermzero i hia]; simp)
        (by simp)] at hsum
      rw [hea, hed] at hsum
      have hfactor : (((r + 1 : ℕ) : ℚ)) ≠ 0 := by
        positivity
      have hdcoeff : p.coeff d ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hd
      exact hdcoeff (mul_eq_zero.mp hsum |>.resolve_left hfactor)

lemma totalDegree_cyclicResidualPolynomial_sharp_le
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom)) :
    (cyclicResidualPolynomial n s).totalDegree ≤
      Nat.choose (n + 1) 2 := by
  exact totalDegree_le_choose_of_translation (n + 1)
    (cyclicResidualPolynomial n s)
    (fun tail => (cyclicResidualValue n s tail : ℚ))
    (cyclicResidualPolynomial_eval n s)
    (fullyShiftAntisymmetric_cast (n + 1)
      (cyclicResidualValue n s)
      (cyclicResidualValue_isFullyShiftAntisymmetric n s))
    (cyclicResidualPolynomial_addConst n s hcyclic)
    (degreeOf_cyclicResidualPolynomial_le n s)

end Submission.Helpers
