import Mathlib

abbrev putnam_2013_b3_solution : Prop := True
-- True

private theorem putnam_2013_b3_exists_weights_of_top (n : ℕ) :
    ∀ k : ℕ,
      ∀ (P : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℝ)
        (U : Finset (Fin n)),
        U.card = k →
        U ∈ P →
        (∀ S ∈ P, S ⊆ U) →
        (∀ S ∈ P, ∀ S' ∈ P, S ∪ S' ∈ P ∧ S ∩ S' ∈ P) →
        (∀ S ∈ P, S ≠ ∅ →
          ∃ T ∈ P, T ⊂ S ∧ Finset.card T + 1 = Finset.card S) →
        f ∅ = 0 →
        (∀ S ∈ P, ∀ S' ∈ P,
          f (S ∪ S') = f S + f S' - f (S ∩ S')) →
        ∃ r : Fin n → ℝ, ∀ S ∈ P, f S = ∑ i ∈ S, r i := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro P f U hcard hU hTop hclosed hlower hfempty hfmod
      by_cases hUempty : U = ∅
      · refine ⟨fun _ => 0, ?_⟩
        intro S hSP
        have hSempty : S = ∅ := by
          apply Finset.eq_of_subset_of_card_le
            (by simpa [hUempty] using hTop S hSP)
          simp
        subst S
        simp [hfempty]
      · rcases hlower U hU hUempty with ⟨T, hTP, hTss, hTcard⟩
        have hTsubset : T ⊆ U := hTss.1
        have hTlt : T.card < k := by
          omega
        let Q : Finset (Finset (Fin n)) := P.filter fun S => S ⊆ T
        have hTQ : T ∈ Q := by
          simp [Q, hTP]
        have hTopQ : ∀ S ∈ Q, S ⊆ T := by
          intro S hSQ
          exact (Finset.mem_filter.mp hSQ).2
        have hclosedQ :
            ∀ S ∈ Q, ∀ S' ∈ Q, S ∪ S' ∈ Q ∧ S ∩ S' ∈ Q := by
          intro S hSQ S' hS'Q
          have hSP : S ∈ P := (Finset.mem_filter.mp hSQ).1
          have hST : S ⊆ T := (Finset.mem_filter.mp hSQ).2
          have hS'P : S' ∈ P := (Finset.mem_filter.mp hS'Q).1
          have hS'T : S' ⊆ T := (Finset.mem_filter.mp hS'Q).2
          rcases hclosed S hSP S' hS'P with ⟨hUnionP, hInterP⟩
          constructor
          · exact Finset.mem_filter.mpr
              ⟨hUnionP, Finset.union_subset hST hS'T⟩
          · exact Finset.mem_filter.mpr
              ⟨hInterP,
                fun x hx => hST (Finset.mem_of_mem_inter_left hx)⟩
        have hlowerQ :
            ∀ S ∈ Q, S ≠ ∅ →
              ∃ R ∈ Q, R ⊂ S ∧ Finset.card R + 1 = Finset.card S := by
          intro S hSQ hSempty
          have hSP : S ∈ P := (Finset.mem_filter.mp hSQ).1
          have hST : S ⊆ T := (Finset.mem_filter.mp hSQ).2
          rcases hlower S hSP hSempty with ⟨R, hRP, hRss, hRcard⟩
          refine ⟨R, ?_, hRss, hRcard⟩
          exact Finset.mem_filter.mpr ⟨hRP, subset_trans hRss.1 hST⟩
        have hfmodQ :
            ∀ S ∈ Q, ∀ S' ∈ Q,
              f (S ∪ S') = f S + f S' - f (S ∩ S') := by
          intro S hSQ S' hS'Q
          exact hfmod S (Finset.mem_filter.mp hSQ).1
            S' (Finset.mem_filter.mp hS'Q).1
        rcases ih T.card hTlt Q f T rfl hTQ hTopQ hclosedQ hlowerQ
            hfempty hfmodQ with ⟨r0, hr0⟩
        rcases Finset.exists_of_ssubset hTss with ⟨x, hxU, hxT⟩
        have hInsertSub : insert x T ⊆ U := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyT
          · exact hxU
          · exact hTsubset hyT
        have hInsertCard : (insert x T).card = U.card := by
          rw [Finset.card_insert_of_notMem hxT, hTcard]
        have hInsertEq : insert x T = U := by
          apply Finset.eq_of_subset_of_card_le hInsertSub
          simp [hInsertCard]
        let r : Fin n → ℝ := fun i => if i = x then f U - f T else r0 i
        refine ⟨r, ?_⟩
        intro S hSP
        by_cases hxS : x ∈ S
        · have hInterP : S ∩ T ∈ P := (hclosed S hSP T hTP).2
          have hInterQ : S ∩ T ∈ Q := by
            exact Finset.mem_filter.mpr
              ⟨hInterP, fun y hy => Finset.mem_of_mem_inter_right hy⟩
          have hUnion : S ∪ T = U := by
            rw [← hInsertEq]
            apply Finset.Subset.antisymm
            · intro y hy
              rcases Finset.mem_union.mp hy with hyS | hyT
              · have hyU : y ∈ U := hTop S hSP hyS
                simpa [hInsertEq] using hyU
              · exact Finset.mem_insert.mpr (Or.inr hyT)
            · intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hyT
              · exact Finset.mem_union.mpr (Or.inl hxS)
              · exact Finset.mem_union.mpr (Or.inr hyT)
          have hSinsert : S = insert x (S ∩ T) := by
            apply Finset.Subset.antisymm
            · intro y hyS
              by_cases hyx : y = x
              · exact Finset.mem_insert.mpr (Or.inl hyx)
              · have hyU : y ∈ U := hTop S hSP hyS
                have hyInsert : y ∈ insert x T := by
                  simpa [hInsertEq] using hyU
                rcases Finset.mem_insert.mp hyInsert with hyx' | hyT
                · exact False.elim (hyx hyx')
                · exact Finset.mem_insert.mpr
                    (Or.inr (Finset.mem_inter.mpr ⟨hyS, hyT⟩))
            · intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hyInter
              · exact hxS
              · exact (Finset.mem_inter.mp hyInter).1
          have hxNotInter : x ∉ S ∩ T := by
            intro hxInter
            exact hxT ((Finset.mem_inter.mp hxInter).2)
          have hfS : f S = f (S ∩ T) + (f U - f T) := by
            have hmod := hfmod S hSP T hTP
            rw [hUnion] at hmod
            linarith
          have hsum :
              (∑ i ∈ S, r i) =
                (f U - f T) + ∑ i ∈ S ∩ T, r0 i := by
            calc
              (∑ i ∈ S, r i) =
                  ∑ i ∈ insert x (S ∩ T), r i := by
                exact congrArg (fun A : Finset (Fin n) => ∑ i ∈ A, r i) hSinsert
              _ = r x + ∑ i ∈ S ∩ T, r i := by
                rw [Finset.sum_insert hxNotInter]
              _ = (f U - f T) + ∑ i ∈ S ∩ T, r0 i := by
                congr 1
                · simp [r]
                · apply Finset.sum_congr rfl
                  intro i hi
                  have hix : i ≠ x := by
                    intro hix
                    subst i
                    exact hxNotInter hi
                  simp [r, hix]
          calc
            f S = f (S ∩ T) + (f U - f T) := hfS
            _ = (∑ i ∈ S ∩ T, r0 i) + (f U - f T) := by
              rw [hr0 (S ∩ T) hInterQ]
            _ = (f U - f T) + ∑ i ∈ S ∩ T, r0 i := by ring
            _ = ∑ i ∈ S, r i := hsum.symm
        · have hST : S ⊆ T := by
            intro y hyS
            have hyU : y ∈ U := hTop S hSP hyS
            have hyInsert : y ∈ insert x T := by
              simpa [hInsertEq] using hyU
            rcases Finset.mem_insert.mp hyInsert with hyx | hyT
            · exfalso
              exact hxS (by simpa [hyx] using hyS)
            · exact hyT
          have hSQ : S ∈ Q := Finset.mem_filter.mpr ⟨hSP, hST⟩
          calc
            f S = ∑ i ∈ S, r0 i := hr0 S hSQ
            _ = ∑ i ∈ S, r i := by
              apply Finset.sum_congr rfl
              intro i hi
              have hix : i ≠ x := by
                intro hix
                exact hxS (by simpa [hix] using hi)
              simp [r, hix]
/--
Let $\mathcal{P}$ be a nonempty collection of subsets of $\{1,\dots, n\}$ such that: \begin{enumerate} \item[(i)] if $S, S' \in \mathcal{P}$, then $S \cup S' \in \mathcal{P}$ and $S \cap S' \in \mathcal{P}$, and \item[(ii)] if $S \in \mathcal{P}$ and $S \neq \emptyset$, then there is a subset $T \subset S$ such that $T \in \mathcal{P}$ and $T$ contains exactly one fewer element than $S$. \end{enumerate} Suppose that $f: \mathcal{P} \to \mathbb{R}$ is a function such that $f(\emptyset) = 0$ and \[f(S \cup S') = f(S) + f(S') - f(S \cap S') \mbox{ for all $S,S' \in \mathcal{P}$.} \] Must there exist real numbers $f_1,\dots,f_n$ such that\[f(S) = \sum_{i \in S} f_i\] \n for every $S \in \mathcal{P}$?
-/
theorem putnam_2013_b3
: (∀ (n : ℕ) (P : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℝ),
      P ≠ ⊥ → (∀ S ∈ P, ∀ S' ∈ P, S ∪ S' ∈ P ∧ S ∩ S' ∈ P) →
      (∀ S ∈ P, S ≠ ⊥ → ∃ T ∈ P, T ⊂ S ∧ Finset.card T + 1 = Finset.card S) →
      f ⊥ = 0 → (∀ S ∈ P, ∀ S' ∈ P, f (S ∪ S') = f S + f S' - f (S ∩ S')) →
      ∃ r : Fin n → ℝ, ∀ S ∈ P, f S = ∑ i ∈ S, r i)
      ↔ putnam_2013_b3_solution :=
by
  constructor
  · intro
    trivial
  · intro _ n P f hPne hclosed hlower hfempty hfmod
    have hPnonempty : P.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      simpa using hPne
    rcases Finset.exists_max_image P (fun S : Finset (Fin n) => S.card)
        hPnonempty with ⟨U, hU, hUmax⟩
    have hTop : ∀ S ∈ P, S ⊆ U := by
      intro S hSP
      have hUnionP : S ∪ U ∈ P := (hclosed S hSP U hU).1
      have hCardLe : (S ∪ U).card ≤ U.card := hUmax (S ∪ U) hUnionP
      have hUSubUnion : U ⊆ S ∪ U := by
        intro x hx
        exact Finset.mem_union.mpr (Or.inr hx)
      have hEq : U = S ∪ U :=
        Finset.eq_of_subset_of_card_le hUSubUnion hCardLe
      intro x hxS
      have hxUnion : x ∈ S ∪ U := Finset.mem_union.mpr (Or.inl hxS)
      simpa [← hEq] using hxUnion
    exact putnam_2013_b3_exists_weights_of_top n U.card P f U rfl
      hU hTop hclosed (by simpa using hlower) (by simpa using hfempty)
      (by simpa using hfmod)
