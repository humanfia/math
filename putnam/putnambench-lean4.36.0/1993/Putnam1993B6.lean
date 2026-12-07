import Mathlib

private abbrev Putnam1993B6State := Fin 3 → ℕ

private def putnam_1993_b6_step
    (f : Fin 3 → Fin 3 → Putnam1993B6State → Putnam1993B6State)
    (A B : Putnam1993B6State) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ f i j A = B

private abbrev putnam_1993_b6_reaches
    (f : Fin 3 → Fin 3 → Putnam1993B6State → Putnam1993B6State)
    (A B : Putnam1993B6State) : Prop :=
  Relation.ReflTransGen (putnam_1993_b6_step f) A B

private def putnam_1993_b6_min (A : Putnam1993B6State) : ℕ :=
  min (A 0) (min (A 1) (A 2))

private lemma putnam_1993_b6_min_le (A : Putnam1993B6State) (i : Fin 3) :
    putnam_1993_b6_min A ≤ A i := by
  fin_cases i <;> simp [putnam_1993_b6_min]

private lemma putnam_1993_b6_min_eq_of_le_all
    (A : Putnam1993B6State) (i : Fin 3) (hi : ∀ j : Fin 3, A i ≤ A j) :
    putnam_1993_b6_min A = A i := by
  apply le_antisymm
  · exact putnam_1993_b6_min_le A i
  · exact le_min (hi 0) (le_min (hi 1) (hi 2))

private lemma putnam_1993_b6_order (A : Putnam1993B6State) :
    ∃ i j k : Fin 3,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        putnam_1993_b6_min A = A i ∧ A i ≤ A j ∧ A j ≤ A k := by
  by_cases h01 : A 0 ≤ A 1
  · by_cases h12 : A 1 ≤ A 2
    · refine ⟨0, 1, 2, by decide, by decide, by decide, ?_, h01, h12⟩
      exact putnam_1993_b6_min_eq_of_le_all A 0 (by
        intro l
        fin_cases l <;> simp [h01, le_trans h01 h12])
    · have h21 : A 2 ≤ A 1 := le_of_not_ge h12
      by_cases h02 : A 0 ≤ A 2
      · refine ⟨0, 2, 1, by decide, by decide, by decide, ?_, h02, h21⟩
        exact putnam_1993_b6_min_eq_of_le_all A 0 (by
          intro l
          fin_cases l <;> simp [h01, h02])
      · have h20 : A 2 ≤ A 0 := le_of_not_ge h02
        refine ⟨2, 0, 1, by decide, by decide, by decide, ?_, h20, h01⟩
        exact putnam_1993_b6_min_eq_of_le_all A 2 (by
          intro l
          fin_cases l <;> simp [h20, h21])
  · have h10 : A 1 ≤ A 0 := le_of_not_ge h01
    by_cases h02 : A 0 ≤ A 2
    · refine ⟨1, 0, 2, by decide, by decide, by decide, ?_, h10, h02⟩
      exact putnam_1993_b6_min_eq_of_le_all A 1 (by
        intro l
        fin_cases l <;> simp [h10, le_trans h10 h02])
    · have h20 : A 2 ≤ A 0 := le_of_not_ge h02
      by_cases h12 : A 1 ≤ A 2
      · refine ⟨1, 2, 0, by decide, by decide, by decide, ?_, h12, h20⟩
        exact putnam_1993_b6_min_eq_of_le_all A 1 (by
          intro l
          fin_cases l <;> simp [h10, h12])
      · have h21 : A 2 ≤ A 1 := le_of_not_ge h12
        refine ⟨2, 1, 0, by decide, by decide, by decide, ?_, h21, h10⟩
        exact putnam_1993_b6_min_eq_of_le_all A 2 (by
          intro l
          fin_cases l <;> simp [h20, h21])

private lemma putnam_1993_b6_step_values
    {f : Fin 3 → Fin 3 → Putnam1993B6State → Putnam1993B6State}
    (hf : ∀ i j k : Fin 3, (i ≠ j ∧ i ≠ k ∧ j ≠ k) →
      ∀ S' : Putnam1993B6State,
        if S' i ≤ S' j then
          ((f i j S') i = 2 * S' i ∧
            (f i j S') j = S' j - S' i ∧
            (f i j S') k = S' k)
        else
          (f i j S' = S'))
    {A : Putnam1993B6State} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hle : A i ≤ A j) :
    putnam_1993_b6_step f A (f i j A) ∧
      (f i j A) i = 2 * A i ∧
      (f i j A) j = A j - A i ∧
      (f i j A) k = A k := by
  have h := hf i j k ⟨hij, hik, hjk⟩ A
  simp [hle] at h
  exact ⟨⟨i, j, hij, rfl⟩, h⟩

private lemma putnam_1993_b6_consume
    {f : Fin 3 → Fin 3 → Putnam1993B6State → Putnam1993B6State}
    (hf : ∀ i j k : Fin 3, (i ≠ j ∧ i ≠ k ∧ j ≠ k) →
      ∀ S' : Putnam1993B6State,
        if S' i ≤ S' j then
          ((f i j S') i = 2 * S' i ∧
            (f i j S') j = S' j - S' i ∧
            (f i j S') k = S' k)
        else
          (f i j S' = S'))
    {ix iy iz : Fin 3} (hxy : ix ≠ iy) (hxz : ix ≠ iz) (hyz : iy ≠ iz) :
    ∀ q x r (A : Putnam1993B6State), 0 < x →
      A ix = x →
      A iy = q * x + r →
      (q - 1) * x ≤ A iz →
      ∃ B : Putnam1993B6State, putnam_1993_b6_reaches f A B ∧ B iy = r := by
  intro q
  induction q using Nat.strongRec with
  | ind q ih =>
      intro x r A hxpos hix hiy hiz
      by_cases hq0 : q = 0
      · subst q
        refine ⟨A, Relation.ReflTransGen.refl, ?_⟩
        simpa using hiy
      · rcases Nat.even_or_odd q with heven | hodd
        · rcases heven with ⟨m, rfl⟩
          cases m with
          | zero =>
              exact (hq0 rfl).elim
          | succ n =>
              let A' : Putnam1993B6State := f ix iz A
              have hbound :
                  x + n * (2 * x) ≤ A iz := by
                have hrewrite : (n + 1 + n) * x = x + n * (2 * x) := by
                  have hsub : n + 1 + n = 2 * n + 1 := by omega
                  rw [hsub]
                  ring
                simpa [hrewrite] using hiz
              have hle : A ix ≤ A iz := by
                rw [hix]
                exact le_trans (Nat.le_add_right x (n * (2 * x))) hbound
              rcases putnam_1993_b6_step_values (f := f) hf hxz hxy hyz.symm hle with
                ⟨hstep, hxA', hzA', hyA'⟩
              have hxA'' : A' ix = 2 * x := by
                simpa [A', hix] using hxA'
              have hyA'' : A' iy = (n + 1) * (2 * x) + r := by
                calc
                  A' iy = A iy := by simpa [A'] using hyA'
                  _ = (n + 1 + (n + 1)) * x + r := by simpa using hiy
                  _ = (n + 1) * (2 * x) + r := by ring
              have hzA'' : ((n + 1) - 1) * (2 * x) ≤ A' iz := by
                have hsub : n * (2 * x) ≤ A iz - x := by
                  exact Nat.le_sub_of_add_le (by
                    simpa [Nat.add_comm] using hbound)
                have hn : (n + 1 - 1) * (2 * x) = n * (2 * x) := by
                  rw [Nat.add_sub_cancel]
                rw [hn]
                calc
                  n * (2 * x) ≤ A iz - x := hsub
                  _ = A' iz := by simpa [A', hix] using hzA'.symm
              have hxpos' : 0 < 2 * x := by nlinarith
              have hlt : n + 1 < n + 1 + (n + 1) := by omega
              rcases ih (n + 1) hlt (2 * x) r A' hxpos' hxA'' hyA'' hzA'' with
                ⟨B, hreach, hB⟩
              exact ⟨B, Relation.ReflTransGen.head hstep hreach, hB⟩
        · rcases hodd with ⟨n, rfl⟩
          let A' : Putnam1993B6State := f ix iy A
          have hle : A ix ≤ A iy := by
            rw [hix, hiy]
            nlinarith [Nat.mul_le_mul_right x (show 1 ≤ 2 * n + 1 by omega)]
          rcases putnam_1993_b6_step_values (f := f) hf hxy hxz hyz hle with
            ⟨hstep, hxA', hyA', hzA'⟩
          have hxA'' : A' ix = 2 * x := by
            simpa [A', hix] using hxA'
          have hyA'' : A' iy = n * (2 * x) + r := by
            calc
              A' iy = A iy - A ix := by simpa [A'] using hyA'
              _ = ((2 * n + 1) * x + r) - x := by rw [hiy, hix]
              _ = n * (2 * x) + r := by
                  have hdecomp :
                      (2 * n + 1) * x + r = x + (n * (2 * x) + r) := by
                    ring
                  rw [hdecomp, Nat.add_sub_cancel_left]
          have hzA'' : (n - 1) * (2 * x) ≤ A' iz := by
            have hmul : (n - 1) * (2 * x) ≤ n * (2 * x) :=
              Nat.mul_le_mul_right (2 * x) (Nat.sub_le n 1)
            have hn2 : n * (2 * x) = (2 * n) * x := by ring
            have hqminus : (2 * n + 1 - 1) * x = (2 * n) * x := by
              rw [Nat.add_sub_cancel]
            calc
              (n - 1) * (2 * x) ≤ n * (2 * x) := hmul
              _ = (2 * n) * x := hn2
              _ = (2 * n + 1 - 1) * x := hqminus.symm
              _ ≤ A iz := hiz
              _ = A' iz := by simpa [A'] using hzA'.symm
          have hxpos' : 0 < 2 * x := by nlinarith
          have hlt : n < 2 * n + 1 := by omega
          rcases ih n hlt (2 * x) r A' hxpos' hxA'' hyA'' hzA'' with
            ⟨B, hreach, hB⟩
          exact ⟨B, Relation.ReflTransGen.head hstep hreach, hB⟩

private lemma putnam_1993_b6_sequence_of_reaches
    {f : Fin 3 → Fin 3 → Putnam1993B6State → Putnam1993B6State}
    {A B : Putnam1993B6State}
    (h : putnam_1993_b6_reaches f A B) :
    ∃ (Ss : ℕ → Putnam1993B6State) (N : ℕ),
      Ss 0 = A ∧ Ss N = B ∧
        ∀ n : Fin N,
          ∃ i j : Fin 3, i ≠ j ∧ f i j (Ss n) = Ss ((n : ℕ) + 1) := by
  induction h with
  | refl =>
      refine ⟨fun _ => A, 0, rfl, rfl, ?_⟩
      intro n
      exact Fin.elim0 n
  | tail _ hBC ih =>
      rcases ih with ⟨Ss, N, h0, hN, hsteps⟩
      rcases hBC with ⟨i0, j0, hij0, hlast⟩
      let next : Putnam1993B6State := f i0 j0 (Ss N)
      let Ss' : ℕ → Putnam1993B6State := fun n => if n ≤ N then Ss n else next
      refine ⟨Ss', N + 1, ?_, ?_, ?_⟩
      · simp [Ss', h0]
      · have hnot : ¬N + 1 ≤ N := by omega
        simp [Ss', hnot, next, hN, hlast]
      · intro n
        by_cases hn : (n : ℕ) < N
        · have hle_n : (n : ℕ) ≤ N := le_of_lt hn
          have hle_succ : (n : ℕ) + 1 ≤ N := Nat.succ_le_of_lt hn
          have hold := hsteps ⟨(n : ℕ), hn⟩
          simpa [Ss', hle_n, hle_succ] using hold
        · have hn_eq : (n : ℕ) = N := by
            have hnlt : (n : ℕ) < N + 1 := n.isLt
            omega
          refine ⟨i0, j0, hij0, ?_⟩
          have hle_n : (n : ℕ) ≤ N := by omega
          have hnot_succ : ¬(n : ℕ) + 1 ≤ N := by omega
          calc
            f i0 j0 (Ss' n) = f i0 j0 (Ss N) := by simp [Ss', hn_eq]
            _ = next := rfl
            _ = Ss' ((n : ℕ) + 1) := by simp [Ss', hnot_succ]

private lemma putnam_1993_b6_reaches_zero
    {f : Fin 3 → Fin 3 → Putnam1993B6State → Putnam1993B6State}
    (hf : ∀ i j k : Fin 3, (i ≠ j ∧ i ≠ k ∧ j ≠ k) →
      ∀ S' : Putnam1993B6State,
        if S' i ≤ S' j then
          ((f i j S') i = 2 * S' i ∧
            (f i j S') j = S' j - S' i ∧
            (f i j S') k = S' k)
        else
          (f i j S' = S')) :
    ∀ A : Putnam1993B6State, (∀ i : Fin 3, A i > 0) →
      ∃ B : Putnam1993B6State,
        putnam_1993_b6_reaches f A B ∧ ∃ i : Fin 3, B i = 0 := by
  intro A hApos
  refine
    (Nat.strongRec
      (motive := fun m =>
        ∀ A : Putnam1993B6State, putnam_1993_b6_min A = m →
          (∀ i : Fin 3, A i > 0) →
          ∃ B : Putnam1993B6State,
            putnam_1993_b6_reaches f A B ∧ ∃ i : Fin 3, B i = 0)
      ?_ (putnam_1993_b6_min A)) A rfl hApos
  intro m ih A hmin hpos
  rcases putnam_1993_b6_order A with
    ⟨i, j, k, hij, hik, hjk, hmini, hij_le, hjk_le⟩
  have hi_m : A i = m := by
    rw [← hmin, hmini]
  let q : ℕ := A j / A i
  let r : ℕ := A j % A i
  have hiy : A j = q * A i + r := by
    dsimp [q, r]
    simpa [Nat.mul_comm] using (Nat.div_add_mod (A j) (A i)).symm
  have hthird : (q - 1) * A i ≤ A k := by
    dsimp [q]
    exact le_trans
      (Nat.mul_le_mul_right (A i) (Nat.sub_le (A j / A i) 1))
      (le_trans (Nat.div_mul_le_self (A j) (A i)) hjk_le)
  rcases putnam_1993_b6_consume (f := f) hf hij hik hjk q (A i) r A
      (hpos i) rfl hiy hthird with
    ⟨B, hreachAB, hBj⟩
  by_cases hzeroB : ∃ t : Fin 3, B t = 0
  · exact ⟨B, hreachAB, hzeroB⟩
  · have hBpos : ∀ t : Fin 3, B t > 0 := by
      intro t
      exact Nat.pos_of_ne_zero fun ht => hzeroB ⟨t, ht⟩
    have hr_lt_m : r < m := by
      dsimp [r]
      have hmod := Nat.mod_lt (A j) (hpos i)
      simpa [hi_m] using hmod
    have hminB_lt : putnam_1993_b6_min B < m := by
      exact lt_of_le_of_lt (by
        simpa [hBj] using putnam_1993_b6_min_le B j) hr_lt_m
    rcases ih (putnam_1993_b6_min B) hminB_lt B rfl hBpos with
      ⟨C, hreachBC, hzeroC⟩
    exact ⟨C, Relation.ReflTransGen.trans hreachAB hreachBC, hzeroC⟩

-- Note: uses (ℕ → (Fin 3 → ℕ)) instead of (Fin (N + 1) → (Fin 3 → ℕ))
/--
Let $S$ be a set of three, not necessarily distinct, positive integers. Show that one can transform $S$ into a set containing $0$ by a finite number of applications of the following rule: Select two of the three integers, say $x$ and $y$, where $x \leq y$ and replace them with $2x$ and $y-x$.
-/
theorem putnam_1993_b6
(S : Fin 3 → ℕ)
(f : Fin 3 → Fin 3 → (Fin 3 → ℕ) → (Fin 3 → ℕ))
(Spos : ∀ i : Fin 3, S i > 0)
(hf : ∀ i j k : Fin 3, (i ≠ j ∧ i ≠ k ∧ j ≠ k) → ∀ S' : Fin 3 → ℕ, if S' i ≤ S' j then ((f i j S') i = 2 * S' i ∧ (f i j S') j = S' j - S' i ∧ (f i j S') k = S' k) else (f i j S' = S'))
: ∃ (Ss : ℕ → (Fin 3 → ℕ)) (N : ℕ), Ss 0 = S ∧ (∃ i : Fin 3, Ss N i = 0) ∧ (∀ n : Fin N, ∃ i j : Fin 3, i ≠ j ∧ f i j (Ss n) = Ss ((n : ℕ) + 1)) :=
by
  rcases putnam_1993_b6_reaches_zero (f := f) hf S Spos with
    ⟨_, hreach, hzero⟩
  rcases putnam_1993_b6_sequence_of_reaches hreach with
    ⟨Ss, N, hSs0, hSsN, hsteps⟩
  refine ⟨Ss, N, hSs0, ?_, hsteps⟩
  rcases hzero with ⟨i, hi⟩
  exact ⟨i, by simpa [hSsN] using hi⟩
