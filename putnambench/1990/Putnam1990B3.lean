import Mathlib

open Filter Topology Nat

private abbrev Root1990B3 := Fin 15
private abbrev RootMat1990B3 := Matrix (Fin 2) (Fin 2) Root1990B3

private def rootVal1990B3 (r : Root1990B3) : ℕ := r.val ^ 2

private def decodeRoot1990B3 (M : RootMat1990B3) : Matrix (Fin 2) (Fin 2) ℕ :=
  fun i j => rootVal1990B3 (M i j)

private lemma natAbs_lt_fifteen_of_square_le_200 {n : ℕ} {x : ℤ}
    (hx : (n : ℤ) = x ^ 2) (hn : n ≤ 200) : x.natAbs < 15 := by
  have hnz : (n : ℤ) ≤ 200 := by exact_mod_cast hn
  have hx2lt : x ^ 2 < (15 : ℤ) ^ 2 := by nlinarith
  have h := (Int.natAbs_lt_iff_sq_lt (a := x) (b := (15 : ℤ))).2 hx2lt
  simpa using h

private noncomputable def rootOf1990B3 (n : ℕ)
    (hsq : ∃ x : ℤ, (n : ℤ) = x ^ 2) (hle : n ≤ 200) : Root1990B3 :=
  ⟨(Classical.choose hsq).natAbs,
    natAbs_lt_fifteen_of_square_le_200 (Classical.choose_spec hsq) hle⟩

private lemma rootOf1990B3_spec (n : ℕ)
    (hsq : ∃ x : ℤ, (n : ℤ) = x ^ 2) (hle : n ≤ 200) :
    rootVal1990B3 (rootOf1990B3 n hsq hle) = n := by
  unfold rootOf1990B3 rootVal1990B3
  let x : ℤ := Classical.choose hsq
  have hx : (n : ℤ) = x ^ 2 := Classical.choose_spec hsq
  have hnat : x.natAbs ^ 2 = n := by
    have h := congrArg Int.natAbs hx
    simpa [Int.natAbs_natCast, Int.natAbs_sq] using h.symm
  exact hnat

private noncomputable def encodeMatrix1990B3
    (A : Matrix (Fin 2) (Fin 2) ℕ)
    (hA : ∀ i j : Fin 2, (∃ x : ℤ, (A i j : ℤ) = x ^ 2) ∧ A i j ≤ 200) :
    RootMat1990B3 :=
  fun i j => rootOf1990B3 (A i j) (hA i j).1 (hA i j).2

private lemma decode_encodeMatrix1990B3
    (A : Matrix (Fin 2) (Fin 2) ℕ)
    (hA : ∀ i j : Fin 2, (∃ x : ℤ, (A i j : ℤ) = x ^ 2) ∧ A i j ≤ 200) :
    decodeRoot1990B3 (encodeMatrix1990B3 A hA) = A := by
  ext i j
  exact rootOf1990B3_spec (A i j) (hA i j).1 (hA i j).2

private def diagRoot1990B3 (M : RootMat1990B3) : Prop := M 0 1 = 0 ∧ M 1 0 = 0

private def upperRoot1990B3 (M : RootMat1990B3) : Prop :=
  M 1 0 = 0 ∧ M 0 0 = M 1 1 ∧ M 0 1 ≠ 0

private def specialRoot1990B3 (M : RootMat1990B3) : Prop :=
  diagRoot1990B3 M ∨ upperRoot1990B3 M

private instance diagRoot1990B3Decidable : DecidablePred diagRoot1990B3 := by
  intro M
  unfold diagRoot1990B3
  infer_instance

private instance upperRoot1990B3Decidable : DecidablePred upperRoot1990B3 := by
  intro M
  unfold upperRoot1990B3
  infer_instance

private instance specialRoot1990B3Decidable : DecidablePred specialRoot1990B3 := by
  intro M
  unfold specialRoot1990B3
  infer_instance

private def diagSet1990B3 : Set RootMat1990B3 := {M | diagRoot1990B3 M}
private def upperSet1990B3 : Set RootMat1990B3 := {M | upperRoot1990B3 M}
private def specialSet1990B3 : Set RootMat1990B3 := {M | specialRoot1990B3 M}

private def specialFinset1990B3 : Finset RootMat1990B3 :=
  Finset.univ.filter specialRoot1990B3

private lemma specialSet1990B3_eq :
    specialSet1990B3 = (specialFinset1990B3 : Set RootMat1990B3) := by
  ext M
  simp [specialSet1990B3, specialFinset1990B3, specialRoot1990B3]

private lemma specialSet1990B3_ncard : specialSet1990B3.ncard = 435 := by
  have h : specialFinset1990B3.card = 435 := by native_decide
  rw [specialSet1990B3_eq, Set.ncard_coe_finset, h]

private lemma rootMat1990B3_card : Nat.card RootMat1990B3 = 50625 := by
  have hF : Fintype.card RootMat1990B3 = 50625 := by native_decide
  rw [Nat.card_eq_fintype_card]
  exact hF

private lemma specialSet1990B3_compl_ncard : specialSet1990B3ᶜ.ncard = 50190 := by
  rw [Set.ncard_compl specialSet1990B3, specialSet1990B3_ncard, rootMat1990B3_card]

private lemma decodeRoot1990B3_commute_of_diag {A B : RootMat1990B3}
    (hA : diagRoot1990B3 A) (hB : diagRoot1990B3 B) :
    decodeRoot1990B3 A * decodeRoot1990B3 B = decodeRoot1990B3 B * decodeRoot1990B3 A := by
  rcases hA with ⟨hA01, hA10⟩
  rcases hB with ⟨hB01, hB10⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [decodeRoot1990B3, rootVal1990B3, Matrix.mul_apply, Fin.sum_univ_two, hA01, hB10,
      hB01, mul_comm]
  · simp [decodeRoot1990B3, rootVal1990B3, Matrix.mul_apply, Fin.sum_univ_two, hA01, hB01]
  · simp [decodeRoot1990B3, rootVal1990B3, Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10]
  · simp [decodeRoot1990B3, rootVal1990B3, Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10,
      mul_comm]

private lemma decodeRoot1990B3_commute_of_upper {A B : RootMat1990B3}
    (hA : upperRoot1990B3 A) (hB : upperRoot1990B3 B) :
    decodeRoot1990B3 A * decodeRoot1990B3 B = decodeRoot1990B3 B * decodeRoot1990B3 A := by
  rcases hA with ⟨hA10, hAdiag, _hA01⟩
  rcases hB with ⟨hB10, hBdiag, _hB01⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [decodeRoot1990B3, rootVal1990B3, Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10,
      hAdiag, hBdiag, mul_comm]
  · simp [decodeRoot1990B3, rootVal1990B3, Matrix.mul_apply, Fin.sum_univ_two, hAdiag, hBdiag]
    ring_nf
  · simp [decodeRoot1990B3, rootVal1990B3, Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10]
  · simp [decodeRoot1990B3, rootVal1990B3, Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10,
      mul_comm]

private lemma rootRange1990B3_ncard_le (R : Set RootMat1990B3)
    (hRDle : (R ∩ diagSet1990B3).ncard ≤ 1)
    (hRUle : (R ∩ upperSet1990B3).ncard ≤ 1) :
    R.ncard ≤ 50192 := by
  have hRWle : (R ∩ specialSet1990B3).ncard ≤ 2 := by
    have hsplit : R ∩ specialSet1990B3 =
        (R ∩ diagSet1990B3) ∪ (R ∩ upperSet1990B3) := by
      ext M
      simp [specialSet1990B3, diagSet1990B3, upperSet1990B3, specialRoot1990B3,
        and_or_left]
    rw [hsplit]
    calc
      ((R ∩ diagSet1990B3) ∪ (R ∩ upperSet1990B3)).ncard ≤
          (R ∩ diagSet1990B3).ncard + (R ∩ upperSet1990B3).ncard :=
        Set.ncard_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hRDle hRUle
      _ = 2 := by norm_num
  have hRdiffle : (R \ specialSet1990B3).ncard ≤ specialSet1990B3ᶜ.ncard := by
    exact Set.ncard_le_ncard (by rintro M ⟨_, hM⟩; exact hM)
  have hdecomp : R = (R \ specialSet1990B3) ∪ (R ∩ specialSet1990B3) := by
    ext M
    by_cases hM : M ∈ specialSet1990B3 <;> simp
  calc
    R.ncard = ((R \ specialSet1990B3) ∪ (R ∩ specialSet1990B3)).ncard :=
      congrArg Set.ncard hdecomp
    _ ≤ (R \ specialSet1990B3).ncard + (R ∩ specialSet1990B3).ncard :=
      Set.ncard_union_le _ _
    _ ≤ specialSet1990B3ᶜ.ncard + 2 := Nat.add_le_add hRdiffle hRWle
    _ = 50190 + 2 := by rw [specialSet1990B3_compl_ncard]
    _ = 50192 := by norm_num

/--
Let $S$ be a set of $2 \times 2$ integer matrices whose entries $a_{ij}$ (1) are all squares of integers, and, (2) satisfy $a_{ij} \leq 200$. Show that if $S$ has more than $50387$ ($=15^4-15^2-15+2$) elements, then it has two elements that commute.
-/
theorem putnam_1990_b3
(S : Set (Matrix (Fin 2) (Fin 2) ℕ))
(hS : ∀ A ∈ S, ∀ i j : Fin 2, (∃ x : ℤ, A i j = x ^ 2) ∧ A i j ≤ 200)
: (S.encard > 50387) → (∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧ A * B = B * A) :=
by
  classical
  intro hbig
  let encodeS : {A // A ∈ S} → RootMat1990B3 :=
    fun A => encodeMatrix1990B3 A.1 (hS A.1 A.2)
  have hencode_inj : Function.Injective encodeS := by
    intro A B hAB
    apply Subtype.ext
    have hdec := congrArg decodeRoot1990B3 hAB
    simpa [encodeS, decode_encodeMatrix1990B3] using hdec
  let R : Set RootMat1990B3 := Set.range encodeS
  haveI : Fintype {A // A ∈ S} := Fintype.ofInjective encodeS hencode_inj
  have hSfin : S.Finite := Set.toFinite S
  have hSncard_gt : 50387 < S.ncard := by
    have h' : (50387 : ℕ∞) < (S.ncard : ℕ∞) := by
      simpa [hSfin.cast_ncard_eq] using hbig
    exact_mod_cast h'
  by_contra hno
  have hRDle : (R ∩ diagSet1990B3).ncard ≤ 1 := by
    rw [Set.ncard_le_one]
    rintro X ⟨⟨A, rfl⟩, hXD⟩ Y ⟨⟨B, rfl⟩, hYD⟩
    change diagRoot1990B3 (encodeS A) at hXD
    change diagRoot1990B3 (encodeS B) at hYD
    by_cases hAB : A = B
    · subst B
      rfl
    · exfalso
      exact hno ⟨A.1, A.2, B.1, B.2, fun hval => hAB (Subtype.ext hval), by
        have hcomm := decodeRoot1990B3_commute_of_diag hXD hYD
        simpa [encodeS, decode_encodeMatrix1990B3] using hcomm⟩
  have hRUle : (R ∩ upperSet1990B3).ncard ≤ 1 := by
    rw [Set.ncard_le_one]
    rintro X ⟨⟨A, rfl⟩, hXU⟩ Y ⟨⟨B, rfl⟩, hYU⟩
    change upperRoot1990B3 (encodeS A) at hXU
    change upperRoot1990B3 (encodeS B) at hYU
    by_cases hAB : A = B
    · subst B
      rfl
    · exfalso
      exact hno ⟨A.1, A.2, B.1, B.2, fun hval => hAB (Subtype.ext hval), by
        have hcomm := decodeRoot1990B3_commute_of_upper hXU hYU
        simpa [encodeS, decode_encodeMatrix1990B3] using hcomm⟩
  have hRle : R.ncard ≤ 50192 := rootRange1990B3_ncard_le R hRDle hRUle
  have hRcard : R.ncard = S.ncard := by
    have himage : R = encodeS '' (Set.univ : Set {A // A ∈ S}) := by
      ext M
      simp [R]
    rw [himage, Set.ncard_image_of_injective _ hencode_inj, Set.ncard_univ,
      Nat.card_coe_set_eq]
  have hRgt : 50387 < R.ncard := by
    rwa [hRcard]
  omega
