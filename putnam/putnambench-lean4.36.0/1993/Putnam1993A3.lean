import Mathlib

noncomputable section

private def putnam_1993_a3_good {n m : ℕ}
    (f : Finset (Fin n) → Fin m) : Prop :=
  ∀ A B : Finset (Fin n), f (A ∩ B) = min (f A) (f B)

private def Putnam1993A3Good (n m : ℕ) :=
  {f : Finset (Fin n) → Fin m // putnam_1993_a3_good f}

private instance putnam_1993_a3_goodFintype (n m : ℕ) :
    Fintype (Putnam1993A3Good n m) := by
  classical
  unfold Putnam1993A3Good
  infer_instance

private def Putnam1993A3Code (n m : ℕ) :=
  {x : Fin m × (Fin n → Fin m) // ∀ i, x.2 i ≤ x.1}

private instance putnam_1993_a3_codeFintype (n m : ℕ) :
    Fintype (Putnam1993A3Code n m) := by
  classical
  unfold Putnam1993A3Code
  infer_instance

private def putnam_1993_a3_outside (n : ℕ)
    (A : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i ∉ A)

private def putnam_1993_a3_common (n : ℕ)
    (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i ∉ S)

private lemma putnam_1993_a3_outside_inter {n : ℕ}
    (A B : Finset (Fin n)) :
    putnam_1993_a3_outside n (A ∩ B) =
      putnam_1993_a3_outside n A ∪ putnam_1993_a3_outside n B := by
  ext i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
    simp [putnam_1993_a3_outside, hA, hB]

private lemma putnam_1993_a3_common_insert {n : ℕ}
    {i : Fin n} {S : Finset (Fin n)} :
    putnam_1993_a3_common n (insert i S) =
      (Finset.univ.erase i) ∩ putnam_1993_a3_common n S := by
  ext j
  by_cases hji : j = i <;> by_cases hS : j ∈ S <;>
    simp [putnam_1993_a3_common, hji, hS]

private lemma putnam_1993_a3_common_outside {n : ℕ}
    (A : Finset (Fin n)) :
    putnam_1993_a3_common n (putnam_1993_a3_outside n A) = A := by
  ext i
  by_cases hA : i ∈ A <;>
    simp [putnam_1993_a3_common, putnam_1993_a3_outside, hA]

private lemma putnam_1993_a3_good_le_univ {n m : ℕ}
    {f : Finset (Fin n) → Fin m} (hf : putnam_1993_a3_good f)
    (A : Finset (Fin n)) : f A ≤ f Finset.univ := by
  have h := hf Finset.univ A
  have h' : f A = min (f Finset.univ) (f A) := by
    simpa using h
  rw [h']
  exact min_le_left _ _

private def putnam_1993_a3_eraseValues {n m : ℕ}
    (x : Putnam1993A3Good n m) : Fin n → Set.Iic (x.1 Finset.univ) :=
  fun i => ⟨x.1 (Finset.univ.erase i), putnam_1993_a3_good_le_univ x.2 _⟩

private def putnam_1993_a3_encodeGood {n m : ℕ}
    (x : Putnam1993A3Good n m) : Putnam1993A3Code n m :=
  ⟨⟨x.1 Finset.univ, fun i => x.1 (Finset.univ.erase i)⟩,
    fun _ => putnam_1993_a3_good_le_univ x.2 _⟩

private def putnam_1993_a3_boundedValues {n m : ℕ}
    (x : Putnam1993A3Code n m) : Fin n → Set.Iic x.1.1 :=
  fun i => ⟨x.1.2 i, x.2 i⟩

private def putnam_1993_a3_infDecodeFun {n m : ℕ}
    (x : Putnam1993A3Code n m) : Finset (Fin n) → Fin m :=
  fun A => ((putnam_1993_a3_outside n A).inf
    (putnam_1993_a3_boundedValues x)).1

private def putnam_1993_a3_decodeFun {n m : ℕ}
    (x : Putnam1993A3Code n m) : Finset (Fin n) → Fin m :=
  fun A => if A = Finset.univ then x.1.1 else putnam_1993_a3_infDecodeFun x A

private lemma putnam_1993_a3_decodeFun_eq_inf {n m : ℕ}
    (x : Putnam1993A3Code n m) (A : Finset (Fin n)) :
    putnam_1993_a3_decodeFun x A = putnam_1993_a3_infDecodeFun x A := by
  by_cases hA : A = Finset.univ
  · subst A
    simp [putnam_1993_a3_decodeFun, putnam_1993_a3_infDecodeFun,
      putnam_1993_a3_outside]
  · simp [putnam_1993_a3_decodeFun, hA]

private lemma putnam_1993_a3_decode_good {n m : ℕ}
    (x : Putnam1993A3Code n m) :
    putnam_1993_a3_good (putnam_1993_a3_decodeFun x) := by
  intro A B
  rw [putnam_1993_a3_decodeFun_eq_inf x (A ∩ B),
    putnam_1993_a3_decodeFun_eq_inf x A,
    putnam_1993_a3_decodeFun_eq_inf x B]
  simp [putnam_1993_a3_infDecodeFun, putnam_1993_a3_outside_inter,
    Finset.inf_union]

private def putnam_1993_a3_decodeGood {n m : ℕ}
    (x : Putnam1993A3Code n m) : Putnam1993A3Good n m :=
  ⟨putnam_1993_a3_decodeFun x, putnam_1993_a3_decode_good x⟩

private lemma putnam_1993_a3_encode_decode_aux {n m : ℕ}
    (x : Putnam1993A3Good n m) (S : Finset (Fin n)) :
    (↑(S.inf (putnam_1993_a3_eraseValues x)) : Fin m) =
      x.1 (putnam_1993_a3_common n S) := by
  induction S using Finset.induction_on with
  | empty =>
      simp [putnam_1993_a3_common]
  | insert i S _ ih =>
      have hcommon :
          putnam_1993_a3_common n (insert i S) =
            (Finset.univ.erase i) ∩ putnam_1993_a3_common n S :=
        putnam_1993_a3_common_insert
      rw [Finset.inf_insert]
      change min (x.1 (Finset.univ.erase i))
          (↑(S.inf (putnam_1993_a3_eraseValues x)) : Fin m) =
        x.1 (putnam_1993_a3_common n (insert i S))
      rw [ih]
      rw [hcommon]
      exact (x.2 (Finset.univ.erase i) (putnam_1993_a3_common n S)).symm

private lemma putnam_1993_a3_decode_encode {n m : ℕ}
    (x : Putnam1993A3Good n m) :
    putnam_1993_a3_decodeGood (putnam_1993_a3_encodeGood x) = x := by
  apply Subtype.ext
  funext A
  rw [show (putnam_1993_a3_decodeGood (putnam_1993_a3_encodeGood x)).1 A =
      putnam_1993_a3_infDecodeFun (putnam_1993_a3_encodeGood x) A from
    putnam_1993_a3_decodeFun_eq_inf (putnam_1993_a3_encodeGood x) A]
  change (↑((putnam_1993_a3_outside n A).inf
    (putnam_1993_a3_eraseValues x)) : Fin m) = x.1 A
  rw [putnam_1993_a3_encode_decode_aux x (putnam_1993_a3_outside n A)]
  rw [putnam_1993_a3_common_outside]

private lemma putnam_1993_a3_outside_erase {n : ℕ} (i : Fin n) :
    putnam_1993_a3_outside n (Finset.univ.erase i) = ({i} : Finset (Fin n)) := by
  ext j
  by_cases hji : j = i <;> simp [putnam_1993_a3_outside, hji]

private lemma putnam_1993_a3_encode_decode {n m : ℕ}
    (x : Putnam1993A3Code n m) :
    putnam_1993_a3_encodeGood (putnam_1993_a3_decodeGood x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · simp [putnam_1993_a3_encodeGood, putnam_1993_a3_decodeGood,
      putnam_1993_a3_decodeFun]
  · funext i
    simp [putnam_1993_a3_encodeGood, putnam_1993_a3_decodeGood,
      putnam_1993_a3_decodeFun, putnam_1993_a3_infDecodeFun,
      putnam_1993_a3_outside_erase, putnam_1993_a3_boundedValues]

private def putnam_1993_a3_goodEquiv (n m : ℕ) :
    Putnam1993A3Good n m ≃ Putnam1993A3Code n m where
  toFun := putnam_1993_a3_encodeGood
  invFun := putnam_1993_a3_decodeGood
  left_inv := putnam_1993_a3_decode_encode
  right_inv := putnam_1993_a3_encode_decode

private def putnam_1993_a3_codeSigmaEquiv (n m : ℕ) :
    Putnam1993A3Code n m ≃ Sigma (fun t : Fin m => Fin n → Set.Iic t) where
  toFun x := ⟨x.1.1, fun i => ⟨x.1.2 i, x.2 i⟩⟩
  invFun x := ⟨⟨x.1, fun i => (x.2 i).1⟩, fun i => (x.2 i).2⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    cases x with
    | mk t a =>
        apply Sigma.ext
        · rfl
        · apply heq_of_eq
          funext i
          apply Subtype.ext
          rfl

private lemma putnam_1993_a3_code_card (n m : ℕ) :
    Fintype.card (Putnam1993A3Code n m) =
      ∑ t : Fin m, (t.1 + 1) ^ n := by
  calc
    Fintype.card (Putnam1993A3Code n m) =
        Fintype.card (Sigma (fun t : Fin m => Fin n → Set.Iic t)) :=
      Fintype.card_congr (putnam_1993_a3_codeSigmaEquiv n m)
    _ = ∑ t : Fin m, Fintype.card (Fin n → Set.Iic t) := by
      rw [Fintype.card_sigma]
    _ = ∑ t : Fin m, (t.1 + 1) ^ n := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.card_fun, Fintype.card_fin]
      rw [Fintype.card_Iic, Fin.card_Iic]

private lemma putnam_1993_a3_good_nat_card (n m : ℕ) :
    Nat.card (Putnam1993A3Good n m) =
      ∑ t : Fin m, (t.1 + 1) ^ n := by
  calc
    Nat.card (Putnam1993A3Good n m) = Nat.card (Putnam1993A3Code n m) :=
      Nat.card_congr (putnam_1993_a3_goodEquiv n m)
    _ = Fintype.card (Putnam1993A3Code n m) :=
      Nat.card_eq_fintype_card
    _ = ∑ t : Fin m, (t.1 + 1) ^ n :=
      putnam_1993_a3_code_card n m

private lemma putnam_1993_a3_good_set_encard (n m : ℕ) :
    ({f : Finset (Fin n) → Fin m | putnam_1993_a3_good f} :
        Set (Finset (Fin n) → Fin m)).encard =
      (∑ t : Fin m, (t.1 + 1) ^ n : ℕ) := by
  classical
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  rw [Fintype.card_eq_nat_card]
  exact congrArg Nat.cast (putnam_1993_a3_good_nat_card n m)

private def putnam_1993_a3_finIccEquiv (m : ℕ) :
    Fin m ≃ Set.Icc (1 : ℕ) m where
  toFun i := ⟨i.1 + 1, by constructor <;> omega⟩
  invFun j := ⟨j.1 - 1, Nat.sub_one_lt_of_le j.2.1 j.2.2⟩
  left_inv i := by
    ext
    simp
  right_inv j := by
    apply Subtype.ext
    change (j.1 - 1) + 1 = j.1
    exact Nat.sub_add_cancel j.2.1

private lemma putnam_1993_a3_fin_sum_eq_Icc_tsum {n m : ℕ} :
    ((∑ t : Fin m, (t.1 + 1) ^ n : ℕ) : ℤ) =
      ∑' j : Set.Icc (1 : ℕ) m, (j : ℤ) ^ n := by
  rw [tsum_fintype]
  calc
    ((∑ t : Fin m, (t.1 + 1) ^ n : ℕ) : ℤ) =
        ∑ t : Fin m, (((t.1 + 1 : ℕ) : ℤ) ^ n) := by
      simp
    _ = ∑ j : Set.Icc (1 : ℕ) m, (j : ℤ) ^ n := by
      refine Fintype.sum_equiv (putnam_1993_a3_finIccEquiv m)
        (fun t : Fin m => (((t.1 + 1 : ℕ) : ℤ) ^ n))
        (fun j : Set.Icc (1 : ℕ) m => (j : ℤ) ^ n) ?_
      intro t
      simp [putnam_1993_a3_finIccEquiv]

/--
Let $\mathcal{P}_n$ be the set of subsets of $\{1,2,\dots,n\}$. Let $c(n,m)$ be the number of functions $f:\mathcal{P}_n \to \{1,2,\dots,m\}$ such that $f(A \cap B)=\min\{f(A),f(B)\}$. Prove that $c(n,m)=\sum_{j=1}^m j^n$.
-/
theorem putnam_1993_a3
(c : ℕ → ℕ → ℕ)
(hc : ∀ n ≥ 1, ∀ m ≥ 1, c n m = {f : Finset (Fin n) → Fin m | ∀ A B : Finset (Fin n), f (A ∩ B) = min (f A) (f B)}.encard)
: ∀ n ≥ 1, ∀ m ≥ 1, c n m = ∑' j : Set.Icc 1 m, (j : ℤ) ^ n :=
by
  intro n hn m hm
  have henc := putnam_1993_a3_good_set_encard n m
  have hnat : c n m = ∑ t : Fin m, (t.1 + 1) ^ n := by
    apply ENat.coe_inj.mp
    calc
      (c n m : ℕ∞) =
          ({f : Finset (Fin n) → Fin m |
              ∀ A B : Finset (Fin n), f (A ∩ B) = min (f A) (f B)} :
            Set (Finset (Fin n) → Fin m)).encard := hc n hn m hm
      _ = (∑ t : Fin m, (t.1 + 1) ^ n : ℕ) := by
        simpa [putnam_1993_a3_good] using henc
  calc
    (c n m : ℤ) =
        ((∑ t : Fin m, (t.1 + 1) ^ n : ℕ) : ℤ) := by
      rw [hnat]
    _ = ∑' j : Set.Icc (1 : ℕ) m, (j : ℤ) ^ n :=
      putnam_1993_a3_fin_sum_eq_Icc_tsum
