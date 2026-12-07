import Mathlib

open Matrix Function

private lemma putnam_2012_a5_two_pow_pred_ge_succ (n : ℕ) (hn : 3 ≤ n) :
    n + 1 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hpow : 2 ^ (n.succ - 1) = 2 * 2 ^ (n - 1) := by
        rw [Nat.succ_sub_one]
        have hns : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hns]
        rw [pow_succ]
        rw [mul_comm]
      rw [hpow]
      nlinarith

private lemma putnam_2012_a5_large_power_of_not_exception {n p : ℕ}
    (hp : Nat.Prime p) (hn : 1 < n) (hnot : ¬ (n = 2 ∧ p = 2)) :
    n + 1 ≤ p ^ (n - 1) := by
  by_cases hn2 : n = 2
  · subst n
    have hpne : p ≠ 2 := by
      intro hp2
      exact hnot ⟨rfl, hp2⟩
    have hp3 : 3 ≤ p := by
      have hp2le : 2 ≤ p := hp.two_le
      omega
    simpa using hp3
  · have hn3 : 3 ≤ n := by omega
    exact (putnam_2012_a5_two_pow_pred_ge_succ n hn3).trans
      (Nat.pow_le_pow_left hp.two_le (n - 1))

private lemma putnam_2012_a5_dim_one
    (p : ℕ) (hp : Nat.Prime p)
    {F : Type*} [Field F] [Fintype F]
    (hK : Fintype.card F = p)
    (G : Matrix (Fin 1) (Fin 1) F → (Fin 1 → F) → (Fin 1 → F) → (Fin 1 → F))
    (hG : ∀ M v x, G M v x = v + mulVec M x) :
    ∃ᵉ (M : Matrix (Fin 1) (Fin 1) F) (v : (Fin 1 → F)),
      ¬(∃ i j : Finset.range (p^1), i ≠ j ∧
        (G M v)^[i + 1] 0 = (G M v)^[j + 1] 0) := by
  haveI hChar : CharP F p := (CharP.charP_iff_prime_eq_zero (R := F) hp).2 (by
    rw [← hK]
    exact Nat.cast_card_eq_zero F)
  let M : Matrix (Fin 1) (Fin 1) F := 1
  let v : Fin 1 → F := 1
  have hT (x : Fin 1 → F) : G M v x = 1 + x := by
    ext i
    simp [hG, M, v, Matrix.one_mulVec]
  have hiter : ∀ k : ℕ, (G M v)^[k] 0 = fun _ : Fin 1 => (k : F) := by
    intro k
    induction k with
    | zero =>
        ext i
        simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        rw [ih, hT]
        ext i
        simp [Nat.cast_succ, add_comm]
  refine ⟨M, v, ?_⟩
  rintro ⟨i, j, hij, heq⟩
  have hcoord := congr_fun heq (0 : Fin 1)
  rw [hiter, hiter] at hcoord
  have hcast : ((i : ℕ) + 1) ≡ ((j : ℕ) + 1) [MOD p] :=
    (CharP.natCast_eq_natCast F p).mp hcoord
  have hmod : (i : ℕ) ≡ (j : ℕ) [MOD p] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hcast
  have hi : (i : ℕ) < p := by
    simpa using i.2
  have hj : (j : ℕ) < p := by
    simpa using j.2
  exact hij (Subtype.ext (hmod.eq_of_lt_of_lt hi hj))

private lemma putnam_2012_a5_two_two
    {F : Type*} [Field F] [Fintype F]
    (hK : Fintype.card F = 2)
    (G : Matrix (Fin 2) (Fin 2) F → (Fin 2 → F) → (Fin 2 → F) → (Fin 2 → F))
    (hG : ∀ M v x, G M v x = v + mulVec M x) :
    ∃ᵉ (M : Matrix (Fin 2) (Fin 2) F) (v : (Fin 2 → F)),
      ¬(∃ i j : Finset.range (2^2), i ≠ j ∧
        (G M v)^[i + 1] 0 = (G M v)^[j + 1] 0) := by
  haveI hChar : CharP F 2 := (CharP.charP_iff_prime_eq_zero (R := F) (by norm_num)).2 (by
    rw [← hK]
    exact Nat.cast_card_eq_zero F)
  have htwo : (1 : F) + 1 = 0 := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    norm_num at h2 ⊢
    exact h2
  let M : Matrix (Fin 2) (Fin 2) F := fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  let v : Fin 2 → F := fun i => if i = 1 then 1 else 0
  have hT (x : Fin 2 → F) : G M v x = ![x 1, x 0 + 1] := by
    ext i
    rw [hG]
    fin_cases i <;> simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]
  have h2 : (G M v)^[2] 0 = ![(1 : F), (1 : F)] := by
    rw [Function.iterate_succ_apply']
    simp [hT]
  have h3 : (G M v)^[3] 0 = ![(1 : F), (0 : F)] := by
    rw [Function.iterate_succ_apply']
    rw [h2, hT]
    simp [htwo]
  have h4 : (G M v)^[4] 0 = ![(0 : F), (0 : F)] := by
    rw [Function.iterate_succ_apply']
    rw [h3, hT]
    simp [htwo]
  refine ⟨M, v, ?_⟩
  rintro ⟨i, j, hij, heq⟩
  fin_cases i <;> fin_cases j <;> simp [hT, h2, h3, h4] at hij heq <;> exact hij rfl

private lemma putnam_2012_a5_false_of_not_exception
    (n p : ℕ)
    (hn : n > 0)
    (hp : Nat.Prime p)
    {F : Type*} [Field F] [Fintype F]
    (hK : Fintype.card F = p)
    (G : Matrix (Fin n) (Fin n) F → (Fin n → F) → (Fin n → F) → (Fin n → F))
    (hG : ∀ M v x, G M v x = v + mulVec M x)
    (M : Matrix (Fin n) (Fin n) F) (v : (Fin n → F))
    (hno : ¬(∃ i j : Finset.range (p^n), i ≠ j ∧
      (G M v)^[i + 1] 0 = (G M v)^[j + 1] 0))
    (hn1ne : n ≠ 1) (hnotpair : ¬ (n = 2 ∧ p = 2)) : False := by
  classical
  haveI hChar : CharP F p := (CharP.charP_iff_prime_eq_zero (R := F) hp).2 (by
    rw [← hK]
    exact Nat.cast_card_eq_zero F)
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  let T : (Fin n → F) → (Fin n → F) := G M v
  have hT (x : Fin n → F) : T x = v + M.mulVec x := by
    exact hG M v x
  have hqpos : 0 < p ^ n := by exact Nat.pow_pos hp.pos
  have hdistinct {a b : ℕ} (ha : a < p ^ n) (hb : b < p ^ n)
      (heq : T^[a + 1] 0 = T^[b + 1] 0) : a = b := by
    by_contra hne
    apply hno
    refine ⟨⟨a, by simpa using ha⟩, ⟨b, by simpa using hb⟩, ?_, ?_⟩
    · intro hsub
      exact hne (congrArg Subtype.val hsub)
    · simpa [T] using heq
  let S : Finset (Fin n → F) := (Finset.range (p ^ n)).image fun a => T^[a + 1] 0
  have hcardS : S.card = p ^ n := by
    have hinj : Set.InjOn (fun a : ℕ => T^[a + 1] 0)
        (↑(Finset.range (p ^ n)) : Set ℕ) := by
      intro a ha b hb heq
      exact hdistinct (by simpa using ha) (by simpa using hb) heq
    calc
      S.card = (Finset.range (p ^ n)).card := by
        exact Finset.card_image_of_injOn hinj
      _ = p ^ n := by simp
  have hcardV : Fintype.card (Fin n → F) = p ^ n := by
    rw [Fintype.card_fun, hK, Fintype.card_fin]
  have hS_univ : S = Finset.univ := by
    apply (Finset.card_eq_iff_eq_univ S).1
    rw [hcardS, hcardV]
  have hzero_mem : (0 : Fin n → F) ∈ S := by
    rw [hS_univ]
    simp
  rcases Finset.mem_image.mp hzero_mem with ⟨a, ha, ha0⟩
  have ha_lt : a < p ^ n := by simpa using ha
  have ha_succ_eq : a + 1 = p ^ n := by
    have hle : a + 1 ≤ p ^ n := Nat.succ_le_of_lt ha_lt
    by_contra hne
    have halt : a + 1 < p ^ n := lt_of_le_of_ne hle hne
    have heq01 : T^[0 + 1] 0 = T^[(a + 1) + 1] 0 := by
      rw [zero_add]
      calc
        T^[1] 0 = T 0 := by simp
        _ = T (T^[a + 1] 0) := by rw [ha0]
        _ = T^[(a + 1) + 1] 0 := by
          simpa [Nat.succ_eq_add_one, add_assoc] using
            (Function.iterate_succ_apply' (f := T) (a + 1) 0).symm
    have hidx := hdistinct (a := 0) (b := a + 1) hqpos halt heq01
    omega
  have hTq0 : T^[p ^ n] 0 = 0 := by
    rwa [ha_succ_eq] at ha0
  let A : Module.End F (F × (Fin n → F)) :=
    LinearMap.prod (LinearMap.fst F F (Fin n → F))
      (LinearMap.smulRight (LinearMap.fst F F (Fin n → F)) v +
        (Matrix.mulVecLin M).comp (LinearMap.snd F F (Fin n → F)))
  have hA_apply (a : F) (x : Fin n → F) : A (a, x) = (a, a • v + M.mulVec x) := by
    ext i <;> simp [A]
  have hA_iter : ∀ k : ℕ, A^[k] (1, (0 : Fin n → F)) = (1, T^[k] 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        rw [ih]
        rw [hA_apply]
        ext i <;> simp [hT, Function.iterate_succ_apply']
  have hAq : (A ^ (p ^ n)) (1, (0 : Fin n → F)) = (1, (0 : Fin n → F)) := by
    rw [Module.End.pow_apply, hA_iter, hTq0]
  haveI hEndChar : CharP (Module.End F (F × (Fin n → F))) p :=
    (CharP.charP_iff_prime_eq_zero (R := Module.End F (F × (Fin n → F))) hp).2 (by
      ext x <;> simp)
  have hcomm : Commute A (1 : Module.End F (F × (Fin n → F))) := by
    rw [Commute]
    ext x <;> simp
  have hfreshq := sub_pow_char_pow_of_commute
    (R := Module.End F (F × (Fin n → F))) (p := p) (n := n) hcomm
  have hNq : ((A - 1) ^ (p ^ n)) (1, (0 : Fin n → F)) = 0 := by
    have hdiff : ((A - 1) ^ (p ^ n)) (1, (0 : Fin n → F)) =
        (A ^ (p ^ n) - 1) (1, (0 : Fin n → F)) := by
      simpa using congrArg
        (fun L : Module.End F (F × (Fin n → F)) => L (1, (0 : Fin n → F))) hfreshq
    rw [hdiff]
    simp [hAq]
  have he_gen_q : (1, (0 : Fin n → F)) ∈
      A.genEigenspace (1 : F) (p ^ n : ℕ) := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
    simpa [one_smul] using hNq
  have he_gen_fin : (1, (0 : Fin n → F)) ∈
      A.genEigenspace (1 : F) (Module.finrank F (F × (Fin n → F))) :=
    Module.End.genEigenspace_le_genEigenspace_finrank A (1 : F) (p ^ n : ℕ∞) he_gen_q
  have hfin : Module.finrank F (F × (Fin n → F)) = n + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega
  have hNfin : ((A - 1) ^ (n + 1)) (1, (0 : Fin n → F)) = 0 := by
    have hmem := he_gen_fin
    rw [hfin] at hmem
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hmem
    simpa [one_smul] using hmem
  let r := p ^ (n - 1)
  have hn_gt1 : 1 < n := by omega
  have hle : n + 1 ≤ r := by
    simpa [r] using putnam_2012_a5_large_power_of_not_exception hp hn_gt1 hnotpair
  have hN_r : ((A - 1) ^ r) (1, (0 : Fin n → F)) = 0 := by
    have hsplit : (A - 1) ^ r =
        (A - 1) ^ (r - (n + 1)) * (A - 1) ^ (n + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit]
    simp [hNfin]
  have hfreshr := sub_pow_char_pow_of_commute
    (R := Module.End F (F × (Fin n → F))) (p := p) (n := n - 1) hcomm
  have hdiff_r : (A ^ r - 1) (1, (0 : Fin n → F)) = 0 := by
    have hEq : ((A - 1) ^ r) (1, (0 : Fin n → F)) =
        (A ^ r - 1) (1, (0 : Fin n → F)) := by
      simpa [r] using congrArg
        (fun L : Module.End F (F × (Fin n → F)) => L (1, (0 : Fin n → F))) hfreshr
    rw [← hEq]
    exact hN_r
  have hAr : (A ^ r) (1, (0 : Fin n → F)) = (1, (0 : Fin n → F)) := by
    simpa [sub_eq_zero] using hdiff_r
  have hAr_fun : A^[r] (1, (0 : Fin n → F)) = (1, (0 : Fin n → F)) := by
    simpa [Module.End.pow_apply] using hAr
  have hTr : T^[r] 0 = 0 := by
    rw [hA_iter r] at hAr_fun
    exact congrArg Prod.snd hAr_fun
  have hrlt : r < p ^ n := by
    have hpredlt : n - 1 < n := Nat.sub_lt (by omega) (by norm_num)
    simpa [r] using Nat.pow_lt_pow_right hp.one_lt hpredlt
  have heq_list : T^[0 + 1] 0 = T^[r + 1] 0 := by
    rw [zero_add]
    calc
      T^[1] 0 = T 0 := by simp
      _ = T (T^[r] 0) := by rw [hTr]
      _ = T^[r + 1] 0 := by
        simpa [Nat.succ_eq_add_one] using
          (Function.iterate_succ_apply' (f := T) r 0).symm
  have hidx := hdistinct (a := 0) (b := r) hqpos hrlt heq_list
  have hrpos : 0 < r := by exact Nat.pow_pos hp.pos
  omega

-- {q | let ⟨n, _⟩ := q; n = 1} ∪ {(2,2)}
/--
Let $\FF_p$ denote the field of integers modulo a prime $p$, and let $n$ be a positive integer. Let $v$ be a fixed vector in $\FF_p^n$, let $M$ be an $n \times n$ matrix with entries of $\FF_p$, and define $G: \FF_p^n \to \FF_p^n$ by $G(x) = v + Mx$. Let $G^{(k)}$ denote the $k$-fold composition of $G$ with itself, that is, $G^{(1)}(x) = G(x)$ and $G^{(k+1)}(x) = G(G^{(k)}(x))$. Determine all pairs $p, n$ for which there exist $v$ and $M$ such that the $p^n$ vectors $G^{(k)}(0)$, $k=1,2,\dots,p^n$ are distinct.
-/
theorem putnam_2012_a5
  (n p : ℕ)
  (hn : n > 0)
  (hp : Nat.Prime p)
  {F : Type*} [Field F] [Fintype F]
  (hK : Fintype.card F = p)
  (G : Matrix (Fin n) (Fin n) F → (Fin n → F) → (Fin n → F) → (Fin n → F))
  (hG : ∀ M v x, G M v x = v + mulVec M x) :
  (n, p) ∈ (({q | let ⟨n, _⟩ := q; n = 1} ∪ {(2,2)}) : Set (ℕ × ℕ) ) ↔
    ∃ᵉ (M : Matrix (Fin n) (Fin n) F) (v : (Fin n → F)),
      ¬(∃ i j : Finset.range (p^n), i ≠ j ∧ (G M v)^[i + 1] 0 = (G M v)^[j + 1] 0) := by
  constructor
  · intro hmem
    rw [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at hmem
    rcases hmem with hn1 | hpair
    · subst n
      exact putnam_2012_a5_dim_one p hp hK G hG
    · have hn2 : n = 2 := congrArg Prod.fst hpair
      have hp2 : p = 2 := congrArg Prod.snd hpair
      have hK2 : Fintype.card F = 2 := by simpa [hp2] using hK
      subst n
      subst p
      simpa [hK2] using putnam_2012_a5_two_two hK2 G hG
  · rintro ⟨M, v, hno⟩
    rw [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · by_cases hpair : n = 2 ∧ p = 2
      · exact Or.inr (Prod.ext hpair.1 hpair.2)
      · exact False.elim
          (putnam_2012_a5_false_of_not_exception n p hn hp hK G hG M v hno hn1 hpair)
