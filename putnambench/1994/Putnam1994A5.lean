import Mathlib

open Filter Topology

/--
Let $(r_n)_{n \geq 0}$ be a sequence of positive real numbers such that $\lim_{n \to \infty} r_n=0$. Let $S$ be the set of numbers representable as a sum $r_{i_1}+r_{i_2}+\cdots+r_{i_{1994}}$, with $i_1< i_2<\cdots< i_{1994}$. Show that every nonempty interval $(a,b)$ contains a nonempty subinterval $(c,d)$ that does not intersect $S$.
-/
theorem putnam_1994_a5
  (r : ℕ → ℝ)
  (S : Set ℝ)
  (rpos : ∀ n, r n > 0)
  (rlim : Tendsto r atTop (𝓝 0))
  (hS : S = {x | ∃ i : Fin 1994 → ℕ, (∀ j k : Fin 1994, j < k → i j < i k) ∧ (x = ∑ j : Fin 1994, r (i j))}) :
  ∀ a b : ℝ, a < b → (∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ (Set.Ioo c d) ∩ S = ∅) :=
by
  classical
  have _ : 0 < r 0 := rpos 0
  intro a b hab
  let K : Set ℝ := insert 0 (Set.range r)
  let P : Set (Fin 1994 → ℝ) := {f | ∀ j, f j ∈ K}
  let sumFun : (Fin 1994 → ℝ) → ℝ := fun f => ∑ j : Fin 1994, f j
  let C : Set ℝ := sumFun '' P
  have hK_compact : IsCompact K := by
    simpa [K] using rlim.isCompact_insert_range
  have hK_countable : K.Countable := by
    simpa [K] using (Set.countable_range r).insert 0
  have hP_compact : IsCompact P := by
    dsimp [P]
    convert (isCompact_univ_pi (s := fun _ : Fin 1994 => K) (fun _ => hK_compact)) using 1
    ext f
    simp [Set.pi]
  have hP_countable : P.Countable := by
    dsimp [P]
    exact (Set.countable_pi (α := Fin 1994) (π := fun _ => ℝ) (s := fun _ => K)
      (fun _ => hK_countable))
  have hsum_cont : Continuous sumFun := by
    dsimp [sumFun]
    simpa using
      (continuous_finset_sum (Finset.univ : Finset (Fin 1994))
        (fun j _ => continuous_apply j))
  have hC_compact : IsCompact C := by
    dsimp [C]
    exact hP_compact.image hsum_cont
  have hC_closed : IsClosed C := hC_compact.isClosed
  have hC_countable : C.Countable := by
    dsimp [C]
    exact hP_countable.image sumFun
  have hS_subset_C : S ⊆ C := by
    intro x hx
    rw [hS] at hx
    rcases hx with ⟨i, _hi, hxsum⟩
    refine ⟨(fun j : Fin 1994 => r (i j)), ?_, ?_⟩
    · intro j
      exact Set.mem_insert_of_mem 0 (Set.mem_range_self (i j))
    · simpa [sumFun] using hxsum.symm
  have hIoo_not_subset : ¬ Set.Ioo a b ⊆ C := by
    intro hsub
    have hIoo_countable : (Set.Ioo a b).Countable := hC_countable.mono hsub
    have hle : b ≤ a := (Cardinal.Real.Ioo_countable_iff).mp hIoo_countable
    exact (not_le_of_gt hab) hle
  rcases Set.not_subset.mp hIoo_not_subset with ⟨x, hxI, hxnotC⟩
  have hxCcompl : x ∈ Cᶜ := by
    simpa using hxnotC
  have hU_mem : (Set.Ioo a b ∩ Cᶜ) ∈ 𝓝 x := by
    exact inter_mem (Ioo_mem_nhds hxI.1 hxI.2) (hC_closed.isOpen_compl.mem_nhds hxCcompl)
  rcases mem_nhds_iff_exists_Ioo_subset.mp hU_mem with ⟨l, u, hxlu, hlu_subset⟩
  refine ⟨max a l, min b u, le_max_left _ _, ?_, min_le_left _ _, ?_⟩
  · exact lt_trans (max_lt hxI.1 hxlu.1) (lt_min hxI.2 hxlu.2)
  · apply Set.eq_empty_iff_forall_notMem.2
    rintro y ⟨hycd, hyS⟩
    have hylu : y ∈ Set.Ioo l u := by
      exact ⟨lt_of_le_of_lt (le_max_right a l) hycd.1,
        lt_of_lt_of_le hycd.2 (min_le_right b u)⟩
    have hyU := hlu_subset hylu
    have hynotC : y ∉ C := by
      simpa using hyU.2
    exact hynotC (hS_subset_C hyS)
