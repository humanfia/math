import Submission.Obl.br3_scalar_cap_partition.Greedy

/-!
Adapted from this LOT tree, obligation o039, session x0144, branch x0144,
commit debd4227cfb5eaa8fc2c1b2e04b6c0fe6c9266f2, file
Submission/Obl/br3_finite_cap_regularization/Root.lean.
The source was written in this workspace; only its namespace and imports changed.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_scalar_cap_partition

open Finset

/-- Make a partition subordinate to a finite cover. Empty cells are allowed. -/
theorem exists_cover_partition {α ι : Type*} [DecidableEq α] [Fintype ι]
    (T : Finset α) (d : ι → Finset α) (hcover : ∀ i, ∃ j, i ∈ d j) :
    ∃ C : ι → Finset α,
      (∀ j, C j ⊆ d j ∩ T) ∧
      Pairwise (fun j k => Disjoint (C j) (C k)) ∧
      Finset.univ.biUnion C = T := by
  classical
  let tag : α → ι := fun i => Classical.choose (hcover i)
  have htag : ∀ i, i ∈ d (tag i) := fun i => Classical.choose_spec (hcover i)
  let C : ι → Finset α := fun j => T.filter fun i => tag i = j
  refine ⟨C, ?_, ?_, ?_⟩
  · intro j i hi
    obtain ⟨hiT, hij⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_inter.mpr ⟨by simpa [← hij] using htag i, hiT⟩
  · intro j k hjk
    apply Finset.disjoint_left.mpr
    intro i hij hik
    exact hjk ((Finset.mem_filter.mp hij).2.symm.trans (Finset.mem_filter.mp hik).2)
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact (Finset.mem_filter.mp hj).1
    · intro hi
      exact ⟨tag i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩

/-- The stochastic root hypothesis applies, in particular, to a deterministic
assignment to an arbitrary finite partition by caps. -/
theorem deterministic_root_bound {n : ℕ} (μ : Fin n → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (R : Finset (Fin n) → ℝ → Prop)
    (hdown : ∀ S T v, T ⊆ S → R S v → R T v) (t h : ℝ)
    (hroot : ∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ) (v : Fin k → ℝ),
      (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = μ i) →
      (∀ j, R (Finset.univ.filter (fun i => 0 < q i j)) (v j)) →
      (∑ i, ∑ j, q i j *
        (v j - Real.log (q i j / (μ i * ∑ l, q l j)) / t)) ≤ h)
    {ι : Type*} [Fintype ι] (S : ι → Finset (Fin n)) (v : ι → ℝ)
    (hdisj : Pairwise (fun j k => Disjoint (S j) (S k)))
    (hcover : ∀ i, ∃ j, i ∈ S j) (hcap : ∀ j, R (S j) (v j)) :
    (∑ j, mass μ (S j) * (v j + Real.log (mass μ (S j)) / t)) ≤ h := by
  classical
  let f := Fintype.equivFin ι
  let q : Fin n → Fin (Fintype.card ι) → ℝ :=
    fun i j => if i ∈ S (f.symm j) then μ i else 0
  have hq : ∀ i j, 0 ≤ q i j := by
    intro i j
    exact ite_nonneg (hμ i) le_rfl
  have hrows : ∀ i, ∑ j, q i j = μ i := by
    intro i
    obtain ⟨j, hj⟩ := hcover i
    rw [Finset.sum_eq_single (f j)]
    · simp [q, hj]
    · intro k _ hk
      have hkj : f.symm k ≠ j := fun h => hk (by simpa using congrArg f h)
      have hik : i ∉ S (f.symm k) := fun hik =>
        Finset.disjoint_left.mp (hdisj hkj) hik hj
      simp [q, hik]
    · simp
  have hcols : ∀ j, ∑ i, q i j = mass μ (S (f.symm j)) := by
    intro j
    simp [q, mass, Finset.sum_ite_mem]
  have hsupp : ∀ j, R (Finset.univ.filter (fun i => 0 < q i j)) (v (f.symm j)) := by
    intro j
    apply hdown _ _ _ _ (hcap (f.symm j))
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    by_contra h
    simp [q, h] at hi'
  have hscore : ∀ j,
      (∑ i, q i j * (v (f.symm j) -
        Real.log (q i j / (μ i * ∑ l, q l j)) / t)) =
      mass μ (S (f.symm j)) *
        (v (f.symm j) + Real.log (mass μ (S (f.symm j))) / t) := by
    intro j
    rw [hcols]
    have hterm : ∀ i, q i j * (v (f.symm j) -
          Real.log (q i j / (μ i * mass μ (S (f.symm j)))) / t) =
        if i ∈ S (f.symm j) then
          μ i * (v (f.symm j) + Real.log (mass μ (S (f.symm j))) / t) else 0 := by
      intro i
      by_cases hi : i ∈ S (f.symm j)
      · by_cases hμi : μ i = 0
        · simp [q, hi, hμi]
        · have hμpos : 0 < μ i := lt_of_le_of_ne (hμ i) (Ne.symm hμi)
          have hmass : 0 < mass μ (S (f.symm j)) :=
            hμpos.trans_le (Finset.single_le_sum (fun i _ => hμ i) hi)
          have hdiv : μ i / (μ i * mass μ (S (f.symm j))) =
              (mass μ (S (f.symm j)))⁻¹ := by field_simp
          simp only [q, ite_eq_left hi, hdiv, Real.log_inv]
          ring
      · simp [q, hi]
    simp_rw [hterm]
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
    exact (Finset.sum_mul _ _ _).symm
  have hh := hroot (Fintype.card ι) q (fun j => v (f.symm j)) hq hrows hsupp
  rw [Finset.sum_comm] at hh
  simp_rw [hscore] at hh
  exact (f.symm.sum_comp (fun j =>
    mass μ (S j) * (v j + Real.log (mass μ (S j)) / t))).symm.trans_le hh

/-- The fine pieces in a sweep have total root cost at most `h + N/t`.
The residual mass is assigned to the zero-weight cover, with one crude
`x log x ≥ -1` estimate per covering cap. -/
theorem sweep_root_cost {n N k : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (R : Finset (Fin n) → ℝ → Prop)
    (hdown : ∀ S T v, T ⊆ S → R S v → R T v)
    {t : ℝ} (ht : 0 < t) (h a ξ : ℝ)
    (hroot : ∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ) (v : Fin k → ℝ),
      (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = μ i) →
      (∀ j, R (Finset.univ.filter (fun i => 0 < q i j)) (v j)) →
      (∑ i, ∑ j, q i j *
        (v j - Real.log (q i j / (μ i * ∑ l, q l j)) / t)) ≤ h)
    (d : Fin N → Finset (Fin n)) (hd : ∀ j, R (d j) 0)
    (hcover : ∀ i, ∃ j, i ∈ d j) (D : Sweep μ R t a ξ k Finset.univ) :
    (∑ S ∈ D.fine, mass μ S * (D.weight S + Real.log (mass μ S) / t)) ≤
      h + (N : ℝ) / t := by
  classical
  obtain ⟨C, hC, hCdisj, hCcover⟩ := exists_cover_partition D.tail d hcover
  let S : (D.fine : Type) ⊕ Fin N → Finset (Fin n) :=
    Sum.elim (fun A => A.val) C
  let v : (D.fine : Type) ⊕ Fin N → ℝ :=
    Sum.elim (fun A => D.weight A.val) (fun _ => 0)
  have hSdisj : Pairwise (fun j k => Disjoint (S j) (S k)) := by
    intro j l hjl
    rcases j with A | j <;> rcases l with B | l
    · exact D.fine_disjoint A.property B.property
        (fun h => hjl (congrArg Sum.inl (Subtype.ext h)))
    · exact (D.fine_spec A.val A.property).2.2.1.mono_right
        (fun i hi => (Finset.mem_inter.mp (hC l hi)).2)
    · exact ((D.fine_spec B.val B.property).2.2.1.mono_right
        (fun i hi => (Finset.mem_inter.mp (hC j hi)).2)).symm
    · exact hCdisj (fun h => hjl (congrArg Sum.inr h))
  have hScover : ∀ i, ∃ j, i ∈ S j := by
    intro i
    have hi : i ∈ D.tail ∪ D.fine.biUnion id := by rw [D.fine_cover]; simp
    rcases Finset.mem_union.mp hi with hi | hi
    · rw [← hCcover] at hi
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
      exact ⟨Sum.inr j, hj⟩
    · obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hi
      exact ⟨Sum.inl ⟨A, hA⟩, hiA⟩
  have hScap : ∀ j, R (S j) (v j) := by
    rintro (A | j)
    · exact (D.fine_spec A.val A.property).2.2.2
    · exact hdown (d j) (C j) 0
        (fun i hi => (Finset.mem_inter.mp (hC j hi)).1) (hd j)
  have hh := deterministic_root_bound μ hμ R hdown t h hroot S v hSdisj hScover hScap
  rw [Fintype.sum_sum_type] at hh
  change (∑ A : D.fine, mass μ A.val *
      (D.weight A.val + Real.log (mass μ A.val) / t)) +
    (∑ j : Fin N, mass μ (C j) * (0 + Real.log (mass μ (C j)) / t)) ≤ h at hh
  rw [← Finset.sum_subtype D.fine (fun _ => Iff.rfl)
    (fun S => mass μ S * (D.weight S + Real.log (mass μ S) / t))] at hh
  have htail : -(N : ℝ) / t ≤
      ∑ j : Fin N, mass μ (C j) * (0 + Real.log (mass μ (C j)) / t) := by
    calc
      -(N : ℝ) / t = ∑ j : Fin N, -1 / t := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have hx := Real.self_sub_one_le_mul_log (mass_nonneg μ hμ (C j))
        have hneg : -1 ≤ mass μ (C j) * Real.log (mass μ (C j)) := by
          linarith [mass_nonneg μ hμ (C j)]
        have := div_le_div_of_nonneg_right hneg ht.le
        simpa only [zero_add, mul_div_assoc] using this
  have hout := add_le_add hh (neg_le_neg htail)
  simpa only [add_neg_cancel_right, neg_div, neg_neg] using hout

/-- A remainder bounded at level `a` has mass at most `N exp(t*a)`
when `N` zero-weight caps cover all rows. -/
theorem mass_le_zero_cover {α : Type*} [DecidableEq α] {N : ℕ}
    (μ : α → ℝ) (hμ : ∀ i, 0 ≤ μ i) (R : Finset α → ℝ → Prop)
    (t a : ℝ) (U : Finset α) (hU : CapBound μ R t U a)
    (d : Fin N → Finset α) (hd : ∀ j, R (d j) 0)
    (hcover : ∀ i, ∃ j, i ∈ d j) :
    mass μ U ≤ (N : ℝ) * Real.exp (t * a) := by
  classical
  obtain ⟨C, hC, hCdisj, hCcover⟩ := exists_cover_partition U d hcover
  have hm : mass μ U = ∑ j : Fin N, mass μ (C j) := by
    rw [← hCcover]
    exact Finset.sum_biUnion (fun j _ l _ hjl => hCdisj hjl)
  rw [hm]
  calc
    (∑ j : Fin N, mass μ (C j)) ≤ ∑ j : Fin N, Real.exp (t * a) := by
      apply Finset.sum_le_sum
      intro j _
      exact (mass_mono μ hμ (hC j)).trans (by simpa using hU (d j) 0 (hd j))
    _ = _ := by simp

end Submission.Obl.br3_scalar_cap_partition
