import Mathlib

open Set MeasureTheory
open scoped NNReal

namespace Submission.Obl.Root

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A map with a noncritical derivative within a measurable set admits a
countable measurable partition into injective restrictions. -/
theorem noncritical_injective_partition {f : E → E} {J : E → E →L[ℝ] E}
    {s : Set E} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (J x) s x)
    (hJ : ∀ x ∈ s, (J x).det ≠ 0) :
    ∃ t : ℕ → Set E, (∀ n, MeasurableSet (t n)) ∧
      Pairwise (fun i j => Disjoint (t i) (t j)) ∧
      (⋃ n, t n) = s ∧ (∀ n, t n ⊆ s) ∧ ∀ n, InjOn f (t n) := by
  classical
  rcases s.eq_empty_or_nonempty with he|hne
  · subst s
    exact ⟨fun _ => ∅,fun _ => MeasurableSet.empty,by intro i j hij; simp,by simp,by simp,by simp⟩
  let r : (E →L[ℝ] E) → ℝ≥0 := fun A => (2*(‖A.inverse‖₊+1))⁻¹
  have hr (A : E →L[ℝ] E) : r A ≠ 0 := by dsimp [r]; positivity
  obtain ⟨t,A,htdis,htmeas,hcover,happrox,hAval⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s J hd r hr
  refine ⟨fun n => s ∩ t n, fun n => hs.inter (htmeas n), ?_, ?_,
    fun _ => inter_subset_left, ?_⟩
  · intro i j hij
    exact (htdis hij).mono inter_subset_right inter_subset_right
  · rw [← inter_iUnion]
    exact inter_eq_left.mpr hcover
  · intro n
    obtain ⟨y,hy,he⟩ := hAval hne n
    let e : E ≃L[ℝ] E :=
      ((J y).toLinearMap.equivOfDetNeZero (hJ y hy)).toContinuousLinearEquiv
    have hec : (e : E →L[ℝ] E) = A n := by
      rw [he]
      rfl
    have hh : ApproximatesLinearOn f (e : E →L[ℝ] E) (s ∩ t n) (r (A n)) := by
      rw [hec]
      exact happrox n
    apply hh.injOn
    rcases subsingleton_or_nontrivial E with hsub|hnon
    · exact Or.inl hsub
    · right
      have hN : (0:ℝ≥0) < ‖(e.symm : E →L[ℝ] E)‖₊ := by
        exact_mod_cast e.symm.norm_pos
      rw [← hec]
      dsimp only [r]
      rw [ContinuousLinearMap.inverse_equiv]
      exact NNReal.inv_lt_inv hN.ne' (by nlinarith)

end Submission.Obl.Root
