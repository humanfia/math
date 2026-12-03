import Submission.Obl.hs304_bicomplex_acyclic_rows_total.Components

open CategoryTheory CategoryTheory.Limits

namespace Submission.Obl.hs304_bicomplex_acyclic_rows_total

variable (K : Bicomplex)

/-- Row acyclicity provides a horizontal preimage of every horizontal cycle. -/
lemma row_boundary
    (hK : ∀ s t : ℕ, Subsingleton ((K.flip.X t).homology s))
    (s t : ℕ) (x : (K.X s).X t)
    (hx : (K.d s ((ComplexShape.down ℕ).next s)).f t x = 0) :
    ∃ y : (K.X (s + 1)).X t, (K.d (s + 1) s).f t y = x := by
  have hex : (K.flip.X t).ExactAt s :=
    ((K.flip.X t).exactAt_iff_isZero_homology s).mpr
      (ModuleCat.isZero_iff_subsingleton.mpr (hK s t))
  have hsc : ((K.flip.X t).sc' (s + 1) s ((ComplexShape.down ℕ).next s)).Exact :=
    ((K.flip.X t).exactAt_iff' (s + 1) s ((ComplexShape.down ℕ).next s) (ChainComplex.prev ℕ s) rfl).mp hex
  exact (ShortComplex.moduleCat_exact_iff _).mp hsc x hx

/-- The highest row of a total cycle is itself a horizontal cycle. -/
lemma row_cycle_of_top (n s t : ℕ) (hst : s + t = n)
    (x : (K.total (ComplexShape.down ℕ)).X n)
    (hx : (K.total (ComplexShape.down ℕ)).d n ((ComplexShape.down ℕ).next n) x = 0)
    (htop : ∀ a b, a + b = n → t < b → component K n a b x = 0) :
    (K.d s ((ComplexShape.down ℕ).next s)).f t (component K n s t x) = 0 := by
  cases s with
  | zero =>
    rw [K.shape_f 0 ((ComplexShape.down ℕ).next 0) (by
      simp [ChainComplex.next_nat_zero]) t]
    rfl
  | succ s =>
    have hn : n = (s + t) + 1 := by omega
    clear hst
    subst n
    have hx' : (K.total (ComplexShape.down ℕ)).d ((s + t) + 1) (s + t) x = 0 := by
      rw [ChainComplex.next_nat_succ] at hx
      exact hx
    have hc := congrArg (fun y => component K (s + t) s t y) hx'
    rw [component_d_apply K (s + t) s t rfl x] at hc
    have hz : component K ((s + t) + 1) s (t + 1) x = 0 :=
      htop s (t + 1) (by omega) (by omega)
    simp only [hz, map_zero, smul_zero, add_zero] at hc
    rw [ChainComplex.next_nat_succ]
    exact hc

/-- A horizontal lift contributes its prescribed horizontal boundary in its own row. -/
lemma component_boundary_self (n s t : ℕ) (hst : s + t = n)
    (y : (K.X (s + 1)).X t) :
    component K n s t ((K.total (ComplexShape.down ℕ)).d (n + 1) n
      (K.ιTotal (ComplexShape.down ℕ) (s + 1) t (n + 1) (by change (s + 1) + t = n + 1; omega) y)) =
        (K.d (s + 1) s).f t y := by
  rw [component_d_apply K n s t hst]
  have h₁ : component K (n + 1) (s + 1) t
      (K.ιTotal (ComplexShape.down ℕ) (s + 1) t (n + 1) (by change (s + 1) + t = n + 1; omega) y) = y := by
    change (K.ιTotal (ComplexShape.down ℕ) (s + 1) t (n + 1) _ ≫
      component K (n + 1) (s + 1) t) y = y
    rw [ι_component_self]
    rfl
  have h₂ : component K (n + 1) s (t + 1)
      (K.ιTotal (ComplexShape.down ℕ) (s + 1) t (n + 1) (by change (s + 1) + t = n + 1; omega) y) = 0 := by
    change (K.ιTotal (ComplexShape.down ℕ) (s + 1) t (n + 1) _ ≫
      component K (n + 1) s (t + 1)) y = 0
    rw [ι_component_ne K (s + 1) t s (t + 1) (n + 1) _ (Or.inl (by omega))]
    rfl
  rw [h₁, h₂]
  simp

/-- Such a lift contributes nothing in higher rows. -/
lemma component_boundary_above (n s t : ℕ) (hst : s + t = n)
    (y : (K.X (s + 1)).X t) (a b : ℕ) (hab : a + b = n) (htb : t < b) :
    component K n a b ((K.total (ComplexShape.down ℕ)).d (n + 1) n
      (K.ιTotal (ComplexShape.down ℕ) (s + 1) t (n + 1) (by change (s + 1) + t = n + 1; omega) y)) = 0 := by
  rw [component_d_apply K n a b hab]
  have h₁ : component K (n + 1) (a + 1) b
      (K.ιTotal (ComplexShape.down ℕ) (s + 1) t (n + 1) (by change (s + 1) + t = n + 1; omega) y) = 0 := by
    change (K.ιTotal (ComplexShape.down ℕ) (s + 1) t (n + 1) _ ≫
      component K (n + 1) (a + 1) b) y = 0
    rw [ι_component_ne K (s + 1) t (a + 1) b (n + 1) _ (Or.inr (by omega))]
    rfl
  have h₂ : component K (n + 1) a (b + 1)
      (K.ιTotal (ComplexShape.down ℕ) (s + 1) t (n + 1) (by change (s + 1) + t = n + 1; omega) y) = 0 := by
    change (K.ιTotal (ComplexShape.down ℕ) (s + 1) t (n + 1) _ ≫
      component K (n + 1) a (b + 1)) y = 0
    rw [ι_component_ne K (s + 1) t a (b + 1) (n + 1) _ (Or.inr (by omega))]
    rfl
  rw [h₁, h₂]
  simp

/-- Finite staircase: remove the top row of a cycle, then descend. -/
lemma exists_boundary_of_support
    (hK : ∀ s t : ℕ, Subsingleton ((K.flip.X t).homology s))
    (n m : ℕ) (x : (K.total (ComplexShape.down ℕ)).X n)
    (hx : (K.total (ComplexShape.down ℕ)).d n ((ComplexShape.down ℕ).next n) x = 0)
    (hsupp : ∀ a b, a + b = n → m ≤ b → component K n a b x = 0) :
    ∃ y : (K.total (ComplexShape.down ℕ)).X (n + 1),
      (K.total (ComplexShape.down ℕ)).d (n + 1) n y = x := by
  induction m generalizing x with
  | zero =>
    have hx0 : x = 0 := component_ext K (fun a b hab => by
      simpa only [map_zero] using hsupp a b hab (Nat.zero_le b))
    exact ⟨0, by simp [hx0]⟩
  | succ m ih =>
    by_cases hm : m ≤ n
    · let s := n - m
      have hsm : s + m = n := Nat.sub_add_cancel hm
      have htop : ∀ a b, a + b = n → m < b → component K n a b x = 0 :=
        fun a b hab hmb => hsupp a b hab (by omega)
      obtain ⟨y, hy⟩ := row_boundary K hK s m (component K n s m x)
        (row_cycle_of_top K n s m hsm x hx htop)
      let ytot := K.ιTotal (ComplexShape.down ℕ) (s + 1) m (n + 1) (by change (s + 1) + m = n + 1; omega) y
      let z := x - (K.total (ComplexShape.down ℕ)).d (n + 1) n ytot
      have hz : (K.total (ComplexShape.down ℕ)).d n ((ComplexShape.down ℕ).next n) z = 0 := by
        dsimp only [z]
        rw [map_sub, hx, sub_eq_zero]
        change 0 = ((K.total (ComplexShape.down ℕ)).d (n + 1) n ≫
          (K.total (ComplexShape.down ℕ)).d n ((ComplexShape.down ℕ).next n)) ytot
        rw [HomologicalComplex.d_comp_d]
        rfl
      have hzsupport : ∀ a b, a + b = n → m ≤ b → component K n a b z = 0 := by
        intro a b hab hmb
        dsimp only [z]
        rw [map_sub]
        rcases eq_or_lt_of_le hmb with hb | hb
        · subst b
          have ha : a = s := by omega
          subst a
          dsimp only [ytot]
          rw [component_boundary_self K n s m hsm y]
          exact sub_eq_zero.mpr hy.symm
        · rw [hsupp a b hab (by omega)]
          dsimp only [ytot]
          rw [component_boundary_above K n s m hsm y a b hab hb]
          simp
      obtain ⟨w, hw⟩ := ih z hz hzsupport
      refine ⟨w + ytot, ?_⟩
      rw [map_add, hw]
      dsimp only [z]
      abel
    · apply ih x hx
      intro a b hab hmb
      exact hsupp a b hab (by omega)

/-- Exactness of the first-quadrant total complex with exact horizontal rows. -/
lemma total_exactAt
    (hK : ∀ s t : ℕ, Subsingleton ((K.flip.X t).homology s)) (n : ℕ) :
    (K.total (ComplexShape.down ℕ)).ExactAt n := by
  rw [(K.total (ComplexShape.down ℕ)).exactAt_iff' (n + 1) n ((ComplexShape.down ℕ).next n) (ChainComplex.prev ℕ n) rfl,
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact exists_boundary_of_support K hK n (n + 1) x hx (by
    intro a b hab hnb
    omega)

end Submission.Obl.hs304_bicomplex_acyclic_rows_total
