import Submission.Obl.k4_profile_adapted_degree_reduction.FiniteSlackSchedule

/-! A single positive path slack and a single eventual index suffice for
all finitely many preassigned atlas stages. The stage alpha choices are
made backwards and extended by a constant tail. -/

noncomputable section

namespace Submission.Obl.k4_profile_adapted_degree_reduction.CoherentStageSchedule

/-- Normalize the actual backwards choices to a globally monotone alpha
schedule, and take one positive path slack and one cutoff for all stages. -/
theorem exists_schedule (P : ℕ → ℝ → ℝ → ℕ → Prop)
    (chooseStage : ∀ n, ∀ bound : ℝ, 0 < bound → ∃ a σ : ℝ, ∃ k : ℕ,
      0 < a ∧ a ≤ bound ∧ 0 < σ ∧ P n a σ k)
    {bound : ℝ} (hbound : 0 < bound) (count : ℕ) :
    ∃ a σStage : ℕ → ℝ, ∃ kStage : ℕ → ℕ, ∃ σ : ℝ, ∃ k₀ : ℕ,
      Monotone a ∧ (∀ n, 0 < a n ∧ a n ≤ bound) ∧ 0 < σ ∧
      (∀ n, n ≤ count → 0 < σStage n ∧ σ ≤ σStage n ∧ kStage n ≤ k₀ ∧
        P n (a n) (σStage n) (kStage n)) ∧
      (∀ n, n < count → 64*a n ≤ a (n+1)) ∧
      (∀ n, count ≤ n → a n = a count) := by
  classical
  obtain ⟨a0,σStage,kStage,hdata,hgrowth⟩ := exists_finite_slack_schedule P chooseStage
    (by norm_num : (0 : ℝ) < 64) hbound count
  let a : ℕ → ℝ := fun n => a0 (min n count)
  let I : Finset ℝ := Finset.univ.image (fun n : Fin (count+1) => σStage n)
  have hI : I.Nonempty := by
    exact Finset.Nonempty.image Finset.univ_nonempty _
  let σ : ℝ := I.min' hI
  have hσ : 0 < σ := by
    have hm : σ ∈ I := Finset.min'_mem I hI
    obtain ⟨n,_,hn⟩ := Finset.mem_image.mp hm
    rw [← hn]
    exact (hdata n (by omega)).2.2.1
  let k₀ := Finset.univ.sup (fun n : Fin (count+1) => kStage n)
  have ha (n : ℕ) : 0 < a n ∧ a n ≤ bound := by
    exact ⟨(hdata (min n count) (min_le_right _ _)).1,
      (hdata (min n count) (min_le_right _ _)).2.1⟩
  have hamono : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases hn : n < count
    · have hh := hgrowth n hn
      have h0 := (hdata n (by omega)).1
      dsimp only [a]
      rw [min_eq_left (by omega : n ≤ count),min_eq_left (by omega : n+1 ≤ count)]
      linarith
    · have hn' : count ≤ n := by omega
      simp only [a,min_eq_right hn',min_eq_right (by omega : count ≤ n+1)]
      exact le_rfl
  refine ⟨a,σStage,kStage,σ,k₀,hamono,ha,hσ,?_,?_,?_⟩
  · intro n hn
    refine ⟨(hdata n hn).2.2.1,?_,?_,?_⟩
    · apply Finset.min'_le I _
      exact Finset.mem_image.mpr ⟨⟨n,by omega⟩,Finset.mem_univ _,rfl⟩
    · exact Finset.le_sup (f := fun i : Fin (count+1) => kStage i) (Finset.mem_univ ⟨n,by omega⟩)
    · simpa only [a,min_eq_left hn] using (hdata n hn).2.2.2
  · intro n hn
    simpa only [a,min_eq_left (by omega : n ≤ count),min_eq_left (by omega : n+1 ≤ count)] using hgrowth n hn
  · intro n hn
    simp only [a,min_eq_right hn,min_self]

/-- Choose the final alpha ceiling after the requested loss and quadratic
slack. Every backwards stage choice lies below this one ceiling. -/
theorem exists_final_bound {τ α2 g : ℝ} (hτ : 0 < τ) (hα2 : 0 < α2) (hg : 0 < g) :
    ∃ bound : ℝ, 0 < bound ∧ bound ≤ 1 ∧ 2*bound < τ ∧ 2*bound < α2 ∧ 18*bound < g := by
  let bound := min (1 : ℝ) (min (τ/4) (min (α2/4) (g/100)))
  have hb : 0 < bound := by dsimp [bound]; positivity
  have hb1 : bound ≤ 1 := min_le_left _ _
  have hbt : bound ≤ τ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hba : bound ≤ α2/4 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hbg : bound ≤ g/100 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨bound,hb,hb1,by linarith,by linarith,by linarith⟩

end Submission.Obl.k4_profile_adapted_degree_reduction.CoherentStageSchedule
