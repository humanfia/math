import Mathlib

open Set Filter Topology Real Polynomial Function
open scoped Finset

private structure Putnam1985B3Index where
  i : Fin 17
  r : Fin (2 ^ i.1)
  n : Fin (2 ^ (16 - i.1))
deriving DecidableEq, Fintype

private def putnam1985B3IndexEquiv :
    Putnam1985B3Index ≃ Sigma fun i : Fin 17 => Fin (2 ^ i.1) × Fin (2 ^ (16 - i.1)) where
  toFun x := ⟨x.i, x.r, x.n⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv := by
    intro x
    cases x
    rfl
  right_inv := by
    intro x
    rcases x with ⟨i, r, n⟩
    rfl

private def putnam1985B3Pair (x : Putnam1985B3Index) : ℕ × ℕ :=
  (2 ^ x.i.1 + x.r.1, x.n.1 + 1)

private def putnam1985B3Value (a : ℕ → ℕ → ℕ) (x : Putnam1985B3Index) : ℕ :=
  a (putnam1985B3Pair x).1 (putnam1985B3Pair x).2

private lemma putnam1985B3_index_card :
    Fintype.card Putnam1985B3Index = 17 * 2 ^ 16 := by
  rw [Fintype.card_congr putnam1985B3IndexEquiv]
  rw [show Fintype.card (Sigma fun i : Fin 17 => Fin (2 ^ i.1) × Fin (2 ^ (16 - i.1))) =
      ∑ i : Fin 17, Fintype.card (Fin (2 ^ i.1) × Fin (2 ^ (16 - i.1))) by
    exact Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc
    (∑ i : Fin 17, 2 ^ i.1 * 2 ^ (16 - i.1)) = ∑ _i : Fin 17, 2 ^ 16 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [← Nat.pow_add]
      congr 1
      omega
    _ = 17 * 2 ^ 16 := by simp

private lemma putnam1985B3_pair_pos (x : Putnam1985B3Index) :
    0 < (putnam1985B3Pair x).1 ∧ 0 < (putnam1985B3Pair x).2 := by
  cases x
  simp [putnam1985B3Pair]

private lemma putnam1985B3_row_lt_next (i : Fin 17) (r : Fin (2 ^ i.1)) :
    2 ^ (i : ℕ) + (r : ℕ) < 2 ^ ((i : ℕ) + 1) := by
  calc
    2 ^ (i : ℕ) + (r : ℕ) < 2 ^ (i : ℕ) + 2 ^ (i : ℕ) :=
      Nat.add_lt_add_left r.isLt _
    _ = 2 ^ ((i : ℕ) + 1) := by
      rw [Nat.pow_succ]
      omega

private lemma putnam1985B3_pair_mul_lt (x : Putnam1985B3Index) :
    (putnam1985B3Pair x).1 * (putnam1985B3Pair x).2 < 2 ^ 17 := by
  rcases x with ⟨i, r, n⟩
  simp only [putnam1985B3Pair]
  have hn : (n : ℕ) + 1 ≤ 2 ^ (16 - (i : ℕ)) := Nat.succ_le_of_lt n.isLt
  have hm : 2 ^ (i : ℕ) + (r : ℕ) < 2 ^ ((i : ℕ) + 1) :=
    putnam1985B3_row_lt_next i r
  have hpow : 2 ^ ((i : ℕ) + 1) * 2 ^ (16 - (i : ℕ)) = 2 ^ 17 := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hmpos : 0 < 2 ^ ((i : ℕ) + 1) := by positivity
  have hnpos : 0 < (n : ℕ) + 1 := Nat.succ_pos _
  nlinarith

private lemma putnam1985B3_pair_injective : Function.Injective putnam1985B3Pair := by
  intro x y hxy
  rcases x with ⟨i, r, n⟩
  rcases y with ⟨j, s, t⟩
  simp only [putnam1985B3Pair, Prod.mk.injEq] at hxy
  obtain ⟨hrow, hcol⟩ := hxy
  have row_upper_i := putnam1985B3_row_lt_next i r
  have row_upper_j := putnam1985B3_row_lt_next j s
  have hi : (i : ℕ) = (j : ℕ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hpowle : 2 ^ ((i : ℕ) + 1) ≤ 2 ^ (j : ℕ) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hleft_lt : 2 ^ (i : ℕ) + (r : ℕ) < 2 ^ (j : ℕ) := lt_of_lt_of_le row_upper_i hpowle
      have hright_ge : 2 ^ (j : ℕ) ≤ 2 ^ (j : ℕ) + (s : ℕ) := Nat.le_add_right _ _
      omega
    · have hpowle : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ (i : ℕ) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hright_lt : 2 ^ (j : ℕ) + (s : ℕ) < 2 ^ (i : ℕ) := lt_of_lt_of_le row_upper_j hpowle
      have hleft_ge : 2 ^ (i : ℕ) ≤ 2 ^ (i : ℕ) + (r : ℕ) := Nat.le_add_right _ _
      omega
  have hij : i = j := Fin.ext hi
  subst hij
  have hr : r = s := Fin.ext (Nat.add_left_cancel hrow)
  subst hr
  have hn : n = t := Fin.ext (Nat.succ.inj hcol)
  subst hn
  rfl

/--
Let
\[
\begin{array}{cccc} a_{1,1} & a_{1,2} & a_{1,3} & \dots \\
a_{2,1} & a_{2,2} & a_{2,3} & \dots \\
a_{3,1} & a_{3,2} & a_{3,3} & \dots \\
\vdots & \vdots & \vdots & \ddots
\end{array}
\]
be a doubly infinite array of positive integers, and suppose each positive integer appears exactly eight times in the array. Prove that $a_{m,n} > mn$ for some pair of positive integers $(m,n)$.
-/
theorem putnam_1985_b3
(a : ℕ → ℕ → ℕ)
(apos : ∀ m n : ℕ, a m n > 0)
(ha : ∀ k : ℕ, k > 0 → {(m, n) : ℕ × ℕ | m > 0 ∧ n > 0 ∧ a m n = k}.encard = 8)
: (∃ m n, m > 0 ∧ n > 0 ∧ a m n > m * n) :=
by
  classical
  by_contra hnone
  have hle : ∀ m n : ℕ, 0 < m → 0 < n → a m n ≤ m * n := by
    intro m n hm hn
    by_contra hnot
    exact hnone ⟨m, n, hm, hn, Nat.lt_of_not_ge hnot⟩
  have hmaps : ∀ x : Putnam1985B3Index, putnam1985B3Value a x ∈ Finset.Icc 1 (2 ^ 17) := by
    intro x
    have hpos := putnam1985B3_pair_pos x
    have hmul := putnam1985B3_pair_mul_lt x
    have haval_pos : 0 < putnam1985B3Value a x :=
      apos (putnam1985B3Pair x).1 (putnam1985B3Pair x).2
    have haval_le_mul : putnam1985B3Value a x ≤ (putnam1985B3Pair x).1 * (putnam1985B3Pair x).2 :=
      hle (putnam1985B3Pair x).1 (putnam1985B3Pair x).2 hpos.1 hpos.2
    exact Finset.mem_Icc.mpr ⟨haval_pos, le_of_lt (lt_of_le_of_lt haval_le_mul hmul)⟩
  let target : Finset ℕ := Finset.Icc 1 (2 ^ 17)
  let f : Putnam1985B3Index → target := fun x => ⟨putnam1985B3Value a x, hmaps x⟩
  have hbig : Fintype.card target * 8 < Fintype.card Putnam1985B3Index := by
    rw [Fintype.card_coe, putnam1985B3_index_card]
    norm_num [target]
  obtain ⟨y, hybig⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (α := Putnam1985B3Index) (β := target) (f := f) (n := 8) hbig
  let k : ℕ := y.1
  have hkpos : 0 < k := (Finset.mem_Icc.mp y.2).1
  let T : Set (ℕ × ℕ) := {(m, n) : ℕ × ℕ | m > 0 ∧ n > 0 ∧ a m n = k}
  have hTenc : T.encard = 8 := ha k hkpos
  have hTfin : T.Finite := Set.finite_of_encard_eq_coe (k := 8) hTenc
  haveI := hTfin.fintype
  have emb : {x : Putnam1985B3Index // f x = y} ↪ T :=
    { toFun := fun z =>
        ⟨putnam1985B3Pair z.1, by
          have hpos := putnam1985B3_pair_pos z.1
          have hval : putnam1985B3Value a z.1 = k := by
            change (f z.1).1 = k
            exact congrArg Subtype.val z.2
          exact ⟨hpos.1, hpos.2, hval⟩⟩
      inj' := by
        intro z w hzw
        apply Subtype.ext
        apply putnam1985B3_pair_injective
        exact congrArg Subtype.val hzw }
  have hfiber_le_T : Fintype.card {x : Putnam1985B3Index // f x = y} ≤ Fintype.card T :=
    Fintype.card_le_of_embedding emb
  have hfiber_eq : #{x | f x = y} = Fintype.card {x : Putnam1985B3Index // f x = y} := by
    rw [Fintype.card_subtype]
  have hTcard : Fintype.card T = 8 := by
    have henc : (Fintype.card T : ℕ∞) = (8 : ℕ∞) := by
      simp [Set.coe_fintypeCard, hTenc]
    exact ENat.coe_inj.mp henc
  rw [hTcard] at hfiber_le_T
  rw [hfiber_eq] at hybig
  omega
