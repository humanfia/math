import Mathlib

open Function

/--
Let $S$ be a set of ordered triples $(a, b, c)$ of distinct elements of a finite set $A$. Suppose that \begin{enumerate} \item $(a,b,c) \in S$ if and only if $(b,c,a) \in S$; \item $(a,b,c) \in S$ if and only if $(c,b,a) \notin S$; \item $(a,b,c)$ and $(c,d,a)$ are both in $S$ if and only if $(b,c,d)$ and $(d,a,b)$ are both in $S$. \end{enumerate} Prove that there exists a one-to-one function $g$ from $A$ to $\R$ such that $g(a) < g(b) < g(c)$ implies $(a,b,c) \in S$.
-/
theorem putnam_1996_a4
(A : Type*)
[Finite A]
(S : Set (A × A × A))
(hSdistinct : ∀ a b c : A, ⟨a, b, c⟩ ∈ S → a ≠ b ∧ b ≠ c ∧ a ≠ c)
(hS1 : ∀ a b c : A, [a,b,c].Pairwise (· ≠ ·) → (⟨a, b, c⟩ ∈ S ↔ ⟨b, c, a⟩ ∈ S))
(hS2 : ∀ a b c : A, [a,b,c].Pairwise (· ≠ ·) → (⟨a, b, c⟩ ∈ S ↔ ⟨c, b, a⟩ ∉ S))
(hS3 : ∀ a b c d : A, [a,b,c,d].Pairwise (· ≠ ·) → ((⟨a, b, c⟩ ∈ S ∧ ⟨c, d, a⟩ ∈ S) ↔ (⟨b,c,d⟩ ∈ S ∧ ⟨d,a,b⟩ ∈ S)))
: ∃ g : A → ℝ, Injective g ∧ (∀ a b c : A, g a < g b ∧ g b < g c → ⟨a,b,c⟩ ∈ S) :=
by
  classical
  by_cases hA : Nonempty A
  · rcases hA with ⟨p⟩
    let Rest := {x : A // x ≠ p}
    let r : Rest → Rest → Prop := fun x y => ⟨p, x.1, y.1⟩ ∈ S
    have r_iff_not_rev : ∀ x y : Rest, x.1 ≠ y.1 → (r x y ↔ ¬ r y x) := by
      intro x y hxy
      have hpw_pxy : [p, x.1, y.1].Pairwise (· ≠ ·) := by
        simp [x.2.symm, y.2.symm, hxy]
      have hpw_yxp : [y.1, x.1, p].Pairwise (· ≠ ·) := by
        simp [hxy.symm, y.2, x.2]
      have hpw_xpy : [x.1, p, y.1].Pairwise (· ≠ ·) := by
        simp [x.2, hxy, y.2.symm]
      have hyxp_iff_pyx :
          (⟨y.1, x.1, p⟩ ∈ S) ↔ (⟨p, y.1, x.1⟩ ∈ S) :=
        (hS1 y.1 x.1 p hpw_yxp).trans (hS1 x.1 p y.1 hpw_xpy)
      exact (hS2 p x.1 y.1 hpw_pxy).trans (not_congr hyxp_iff_pyx)
    haveI : IsStrictTotalOrder Rest r := {
      trichotomous := by
        intro x y
        by_cases hxy_eq : x = y
        · exact Or.inr (Or.inl hxy_eq)
        · have hxy : x.1 ≠ y.1 := by
            intro h
            exact hxy_eq (Subtype.ext h)
          by_cases h : r x y
          · exact Or.inl h
          · refine Or.inr (Or.inr ?_)
            by_contra hyx
            exact h ((r_iff_not_rev x y hxy).mpr hyx)
      irrefl := by
        intro x hx
        exact (hSdistinct p x.1 x.1 hx).2.1 rfl
      trans := by
        intro x y z hxy hyz
        have hxy_ne : x.1 ≠ y.1 := (hSdistinct p x.1 y.1 hxy).2.1
        have hyz_ne : y.1 ≠ z.1 := (hSdistinct p y.1 z.1 hyz).2.1
        have hxz_ne : x.1 ≠ z.1 := by
          intro hxz
          have hxz_sub : x = z := Subtype.ext hxz
          have hyx : r y x := by
            simpa [hxz_sub] using hyz
          exact ((r_iff_not_rev x y hxy_ne).mp hxy) hyx
        have hpw_pyz : [p, y.1, z.1].Pairwise (· ≠ ·) := by
          simp [y.2.symm, z.2.symm, hyz_ne]
        have hyzp : ⟨y.1, z.1, p⟩ ∈ S := (hS1 p y.1 z.1 hpw_pyz).1 hyz
        have hpw4 : [p, x.1, y.1, z.1].Pairwise (· ≠ ·) := by
          simp [x.2.symm, y.2.symm, z.2.symm, hxy_ne, hxz_ne, hyz_ne]
        have hzpx : ⟨z.1, p, x.1⟩ ∈ S :=
          ((hS3 p x.1 y.1 z.1 hpw4).1 ⟨hxy, hyzp⟩).2
        have hpw_zpx : [z.1, p, x.1].Pairwise (· ≠ ·) := by
          simp [z.2, hxz_ne.symm, x.2.symm]
        exact (hS1 z.1 p x.1 hpw_zpx).1 hzpx
    }
    letI : LinearOrder Rest := linearOrderOfSTO r
    haveI : Finite Rest := Finite.of_injective Subtype.val Subtype.val_injective
    haveI : Finite (WithTop Rest) := inferInstance
    let toWithTop : A → WithTop Rest := fun x =>
      if hx : x = p then ⊤ else (⟨x, hx⟩ : Rest)
    have h_toWithTop_inj : Injective toWithTop := by
      intro x y hxy
      by_cases hx : x = p
      · by_cases hy : y = p
        · exact hx.trans hy.symm
        · exfalso
          simp [toWithTop, hx, hy] at hxy
      · by_cases hy : y = p
        · exfalso
          simp [toWithTop, hx, hy] at hxy
        · have : (⟨x, hx⟩ : Rest) = ⟨y, hy⟩ := by
            simpa [toWithTop, hx, hy] using hxy
          exact congrArg Subtype.val this
    have triple_of_lt :
        ∀ a b c : A, toWithTop a < toWithTop b → toWithTop b < toWithTop c →
          ⟨a, b, c⟩ ∈ S := by
      intro a b c hab hbc
      by_cases ha : a = p
      · exfalso
        simp [toWithTop, ha] at hab
      by_cases hb : b = p
      · exfalso
        simp [toWithTop, hb] at hbc
      by_cases hc : c = p
      · subst c
        have hpab : ⟨p, a, b⟩ ∈ S := by
          simpa [toWithTop, ha, hb, r] using hab
        have hab_ne : a ≠ b := (hSdistinct p a b hpab).2.1
        have hpw_pab : [p, a, b].Pairwise (· ≠ ·) := by
          simp [Ne.symm ha, Ne.symm hb, hab_ne]
        exact (hS1 p a b hpw_pab).1 hpab
      · have hpab : ⟨p, a, b⟩ ∈ S := by
          simpa [toWithTop, ha, hb, r] using hab
        have hpbc : ⟨p, b, c⟩ ∈ S := by
          simpa [toWithTop, hb, hc, r] using hbc
        have hab_ne : a ≠ b := (hSdistinct p a b hpab).2.1
        have hbc_ne : b ≠ c := (hSdistinct p b c hpbc).2.1
        have hac_ne : a ≠ c := by
          intro hac
          have hpab_r : r ⟨a, ha⟩ ⟨b, hb⟩ := by
            simpa [r] using hpab
          have hba_r : r ⟨b, hb⟩ ⟨a, ha⟩ := by
            simpa [r, hac] using hpbc
          exact ((r_iff_not_rev ⟨a, ha⟩ ⟨b, hb⟩ hab_ne).mp hpab_r) hba_r
        have hpw_pbc : [p, b, c].Pairwise (· ≠ ·) := by
          simp [Ne.symm hb, Ne.symm hc, hbc_ne]
        have hbcp : ⟨b, c, p⟩ ∈ S := (hS1 p b c hpw_pbc).1 hpbc
        have hpw4 : [p, a, b, c].Pairwise (· ≠ ·) := by
          simp [Ne.symm ha, Ne.symm hb, Ne.symm hc, hab_ne, hac_ne, hbc_ne]
        exact ((hS3 p a b c hpw4).1 ⟨hpab, hbcp⟩).1
    obtain ⟨e⟩ := nonempty_orderEmbedding_of_finite_infinite (WithTop Rest) ℝ
    refine ⟨fun x => e (toWithTop x), ?_, ?_⟩
    · intro x y hxy
      exact h_toWithTop_inj (e.injective hxy)
    · intro a b c hlt
      exact triple_of_lt a b c ((e.lt_iff_lt).1 hlt.1) ((e.lt_iff_lt).1 hlt.2)
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro a _ _
      exact (hA ⟨a⟩).elim
    · intro a _ _ _
      exact (hA ⟨a⟩).elim
