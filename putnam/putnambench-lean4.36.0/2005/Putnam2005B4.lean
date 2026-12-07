import Mathlib

open Nat Set

private def putnam_2005_b4_finBall (M N : ℕ) : Set (Fin N → ℤ) :=
  {x | ∑ i : Fin N, (x i).natAbs ≤ M}

private theorem putnam_2005_b4_finBall_zero_right (M : ℕ) :
    (putnam_2005_b4_finBall M 0).encard = 1 := by
  have hset : putnam_2005_b4_finBall M 0 = Set.univ := by
    ext x
    simp [putnam_2005_b4_finBall]
  simp [hset]

private theorem putnam_2005_b4_finBall_zero_left (N : ℕ) :
    (putnam_2005_b4_finBall 0 N).encard = 1 := by
  have hset : putnam_2005_b4_finBall 0 N = {fun _ : Fin N => (0 : ℤ)} := by
    ext x
    constructor
    · intro hx
      funext i
      have hle : (x i).natAbs ≤ ∑ j : Fin N, (x j).natAbs := by
        exact Finset.single_le_sum (f := fun j : Fin N => (x j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hsumzero : ∑ j : Fin N, (x j).natAbs = 0 := Nat.eq_zero_of_le_zero hx
      have hzero : (x i).natAbs = 0 := Nat.eq_zero_of_le_zero (hle.trans_eq hsumzero)
      exact Int.natAbs_eq_zero.mp hzero
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      simp [putnam_2005_b4_finBall]
  simp [hset]

private def putnam_2005_b4_shell (M N : ℕ) : Set (Fin N → ℤ) :=
  {x | ∑ i : Fin N, (x i).natAbs = M}

private def putnam_2005_b4_ballShellEquiv (M N : ℕ) :
    (putnam_2005_b4_finBall (M + 1) N) ≃
      (putnam_2005_b4_finBall M N) ⊕ (putnam_2005_b4_shell (M + 1) N) where
  toFun x := by
    by_cases h : ∑ i : Fin N, (x.1 i).natAbs ≤ M
    · exact Sum.inl ⟨x.1, h⟩
    · exact Sum.inr ⟨x.1, by
        exact le_antisymm x.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))⟩
  invFun y :=
    match y with
    | Sum.inl x => ⟨x.1, x.2.trans (Nat.le_succ M)⟩
    | Sum.inr x => ⟨x.1, le_of_eq x.2⟩
  left_inv x := by
    dsimp
    by_cases h : ∑ i : Fin N, (x.1 i).natAbs ≤ M
    · rw [dif_pos h]
    · rw [dif_neg h]
  right_inv y := by
    cases y with
    | inl x =>
        dsimp
        rw [dif_pos (show ∑ i : Fin N, (x.1 i).natAbs ≤ M from x.2)]
    | inr x =>
        dsimp
        have hnot : ¬ ∑ i : Fin N, (x.1 i).natAbs ≤ M := by
          intro h
          have hbad : M + 1 ≤ M := by
            rw [← x.2]
            exact h
          exact (Nat.not_succ_le_self M) hbad
        rw [dif_neg hnot]

private theorem putnam_2005_b4_snoc_sum_natAbs (N : ℕ) (x : Fin N → ℤ) (a : ℤ) :
    (∑ i : Fin (N + 1), Int.natAbs (@Fin.snoc N (fun _ => ℤ) x a i)) =
      (∑ i : Fin N, (x i).natAbs) + a.natAbs := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private def putnam_2005_b4_shellSuccEquiv (M N : ℕ) :
    (putnam_2005_b4_shell (M + 1) (N + 1)) ≃
      (putnam_2005_b4_finBall (M + 1) N) ⊕ (putnam_2005_b4_finBall M N) where
  toFun x := by
    let s : ℕ := ∑ i : Fin N, (Fin.init x.1 i).natAbs
    let a : ℤ := x.1 (Fin.last N)
    have hsum : s + a.natAbs = M + 1 := by
      simpa [s, a, putnam_2005_b4_shell, Fin.sum_univ_castSucc, Fin.init] using x.2
    by_cases ha : 0 ≤ a
    · exact Sum.inl ⟨Fin.init x.1, (Nat.le_add_right s a.natAbs).trans_eq hsum⟩
    · exact Sum.inr ⟨Fin.init x.1, by
        have hapos : 0 < a.natAbs := by
          have : a ≠ 0 := (lt_of_not_ge ha).ne
          exact Int.natAbs_pos.mpr this
        have hle : s + 1 ≤ M + 1 := by
          exact (Nat.add_le_add_left (Nat.succ_le_of_lt hapos) s).trans_eq hsum
        exact Nat.succ_le_succ_iff.mp hle⟩
  invFun y :=
    match y with
    | Sum.inl x =>
        let s : ℕ := ∑ i : Fin N, (x.1 i).natAbs
        ⟨Fin.snoc x.1 ((M + 1 - s : ℕ) : ℤ), by
          have hs : s ≤ M + 1 := x.2
          change ∑ i : Fin (N + 1),
              Int.natAbs (@Fin.snoc N (fun _ => ℤ) x.1 (((M + 1 - s : ℕ) : ℤ)) i) = M + 1
          rw [putnam_2005_b4_snoc_sum_natAbs]
          simp [s, Nat.add_sub_of_le hs]⟩
    | Sum.inr x =>
        let s : ℕ := ∑ i : Fin N, (x.1 i).natAbs
        ⟨Fin.snoc x.1 (-(((M + 1 - s : ℕ) : ℤ))), by
          have hs : s ≤ M := x.2
          have hs' : s ≤ M + 1 := hs.trans (Nat.le_succ M)
          change ∑ i : Fin (N + 1),
              Int.natAbs (@Fin.snoc N (fun _ => ℤ) x.1 (-(((M + 1 - s : ℕ) : ℤ))) i) = M + 1
          rw [putnam_2005_b4_snoc_sum_natAbs]
          simp [s, Nat.add_sub_of_le hs']⟩
  left_inv x := by
    dsimp
    let s : ℕ := ∑ i : Fin N, (Fin.init x.1 i).natAbs
    let a : ℤ := x.1 (Fin.last N)
    have hsum : s + a.natAbs = M + 1 := by
      simpa [s, a, putnam_2005_b4_shell, Fin.sum_univ_castSucc, Fin.init] using x.2
    by_cases ha : 0 ≤ a
    · apply Subtype.ext
      rw [dif_pos ha]
      dsimp
      have hsub : M + 1 - s = a.natAbs := by omega
      have hlast :
          (((M + 1 -
              (∑ i : Fin N,
                (Fin.init x.1 i).natAbs) : ℕ) : ℤ)) =
            x.1 (Fin.last N) := by
        change ((M + 1 - s : ℕ) : ℤ) = a
        rw [hsub, Int.natCast_natAbs, abs_of_nonneg ha]
      rw [hlast]
      exact Fin.snoc_init_self x.1
    · have hapos : 0 < a.natAbs := by
        have : a ≠ 0 := (lt_of_not_ge ha).ne
        exact Int.natAbs_pos.mpr this
      have hsub : M + 1 - s = a.natAbs := by omega
      have haneg : -(((M + 1 - s : ℕ) : ℤ)) = a := by
        have habs : ((a.natAbs : ℕ) : ℤ) = -a := by
          rw [Int.natCast_natAbs]
          exact abs_of_neg (lt_of_not_ge ha)
        rw [hsub, habs, neg_neg]
      apply Subtype.ext
      rw [dif_neg ha]
      dsimp
      rw [haneg]
      exact Fin.snoc_init_self x.1
  right_inv y := by
    cases y with
    | inl x =>
        dsimp
        let s : ℕ := ∑ i : Fin N, (x.1 i).natAbs
        have hnonneg : 0 ≤ (((M + 1 - s : ℕ) : ℤ)) := by exact_mod_cast Nat.zero_le _
        simp [hnonneg, s]
    | inr x =>
        dsimp
        let s : ℕ := ∑ i : Fin N, (x.1 i).natAbs
        have hs : s ≤ M := x.2
        have hpos : 0 < M + 1 - s := by omega
        simp [s, hpos.ne']

private theorem putnam_2005_b4_finBall_recurrence (M N : ℕ) :
    (putnam_2005_b4_finBall (M + 1) (N + 1)).encard =
      (putnam_2005_b4_finBall M (N + 1)).encard +
        (putnam_2005_b4_finBall (M + 1) N).encard +
          (putnam_2005_b4_finBall M N).encard := by
  change ENat.card (putnam_2005_b4_finBall (M + 1) (N + 1)) =
    ENat.card (putnam_2005_b4_finBall M (N + 1)) +
      ENat.card (putnam_2005_b4_finBall (M + 1) N) +
        ENat.card (putnam_2005_b4_finBall M N)
  rw [ENat.card_congr (putnam_2005_b4_ballShellEquiv M (N + 1)),
    ENat.card_sum, ENat.card_congr (putnam_2005_b4_shellSuccEquiv M N), ENat.card_sum]
  ac_rfl

private theorem putnam_2005_b4_finBall_symm (M N : ℕ) :
    (putnam_2005_b4_finBall M N).encard =
      (putnam_2005_b4_finBall N M).encard := by
  induction M generalizing N with
  | zero =>
      rw [putnam_2005_b4_finBall_zero_left, putnam_2005_b4_finBall_zero_right]
  | succ M ih =>
      induction N with
      | zero =>
          rw [putnam_2005_b4_finBall_zero_right, putnam_2005_b4_finBall_zero_left]
      | succ N ihN =>
          rw [putnam_2005_b4_finBall_recurrence M N,
            putnam_2005_b4_finBall_recurrence N M]
          rw [ih (N + 1), ihN, ih N]
          rw [add_assoc, add_assoc, add_left_comm]

private def putnam_2005_b4_natBall (α : Type*) [Fintype α] (M : ℕ) : Set (α → ℤ) :=
  {x | ∑ i : α, (x i).natAbs ≤ M}

private theorem putnam_2005_b4_natBall_congr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : ℕ) :
    (putnam_2005_b4_natBall α M).encard =
      (putnam_2005_b4_natBall β M).encard := by
  refine Set.encard_congr ((Equiv.arrowCongr e (Equiv.refl ℤ)).subtypeEquiv ?_)
  intro x
  simp only [putnam_2005_b4_natBall, Set.mem_setOf_eq, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply]
  have hsum :
      (∑ b : β, (x (e.symm b)).natAbs) = ∑ a : α, (x a).natAbs := by
    simpa using (e.symm.sum_comp (fun a : α => (x a).natAbs))
  rw [hsum]

private theorem putnam_2005_b4_intNatBall (α : Type*) [Fintype α] (M : ℕ) :
    {x : α → ℤ | ∑ i : α, |x i| ≤ (M : ℤ)} =
      putnam_2005_b4_natBall α M := by
  ext x
  simp only [putnam_2005_b4_natBall, Set.mem_setOf_eq]
  have hsum : (∑ i : α, |x i|) = ((∑ i : α, (x i).natAbs) : ℤ) := by
    simp
  rw [hsum]
  exact_mod_cast Iff.rfl

private theorem putnam_2005_b4_interval_natBall (M n : ℕ) :
    (putnam_2005_b4_natBall (Finset.Icc (1 : ℤ) (n : ℤ)) M).encard =
      (putnam_2005_b4_finBall M n).encard := by
  classical
  have hcard : (Finset.Icc (1 : ℤ) (n : ℤ)).card = n := by
    rw [Int.card_Icc]
    norm_num
  exact (putnam_2005_b4_natBall_congr ((Finset.Icc (1 : ℤ) (n : ℤ)).equivFinOfCardEq hcard) M)

/--
For positive integers $m$ and $n$, let $f(m,n)$ denote the number of $n$-tuples $(x_1,x_2,\dots,x_n)$ of integers such that $|x_1|+|x_2|+\cdots+|x_n| \leq m$. Show that $f(m,n)=f(n,m)$.
-/
theorem putnam_2005_b4
(m n : ℤ)
(mnpos : m > 0 ∧ n > 0)
(f : ℤ → ℤ → ℕ)
(hf : ∀ m' > 0, ∀ n' > 0, f m' n' = Set.encard {x : Finset.Icc 1 n' → ℤ | ∑ i : Finset.Icc 1 n', |x i| ≤ m'})
: f m n = f n m :=
by
  apply ENat.coe_inj.mp
  have hmnonneg : 0 ≤ m := le_of_lt mnpos.1
  have hnnonneg : 0 ≤ n := le_of_lt mnpos.2
  have hmcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hmnonneg
  have hncast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hnnonneg
  rw [hf m mnpos.1 n mnpos.2, hf n mnpos.2 m mnpos.1]
  rw [← hmcast, ← hncast]
  rw [putnam_2005_b4_intNatBall (Finset.Icc (1 : ℤ) ((n.toNat : ℕ) : ℤ)) m.toNat,
    putnam_2005_b4_intNatBall (Finset.Icc (1 : ℤ) ((m.toNat : ℕ) : ℤ)) n.toNat]
  rw [putnam_2005_b4_interval_natBall m.toNat n.toNat,
    putnam_2005_b4_interval_natBall n.toNat m.toNat]
  exact putnam_2005_b4_finBall_symm m.toNat n.toNat
