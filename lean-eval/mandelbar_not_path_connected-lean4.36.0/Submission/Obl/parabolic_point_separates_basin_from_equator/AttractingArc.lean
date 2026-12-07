import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_point_separates_basin_from_equator.AttractingRay

open Set Filter Topology Function
open scoped unitInterval

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

noncomputable def attractingArcFunction (ρ : ℝ → ℂ) (z : ℂ) (A t : ℝ) : ℂ := by
  classical
  exact if t = 0 then z else ρ (A - Real.log t)

lemma attractingArcFunction_continuousOn {ρ : ℝ → ℂ} {z : ℂ} {A : ℝ}
    (hρc : ContinuousOn ρ (Ici A)) (hρt : Tendsto ρ atTop (𝓝 z)) :
    ContinuousOn (attractingArcFunction ρ z A) (Icc 0 1) := by
  classical
  have hparam {t : ℝ} (ht : t ∈ Icc 0 1) : A ≤ A - Real.log t := by
    linarith [Real.log_nonpos ht.1 ht.2]
  intro t htI
  by_cases ht0 : t = 0
  · subst t
    rw [← continuousWithinAt_sdiff_self]
    have hlog : Tendsto Real.log (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) atBot :=
      Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ (sdiff_subset_compl _ _))
    have hparamt : Tendsto (fun t : ℝ => A - Real.log t)
        (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) atTop := by
      simpa only [sub_eq_add_neg, Function.comp_def] using
        tendsto_atTop_add_const_left _ A (tendsto_neg_atBot_atTop.comp hlog)
    change Tendsto (attractingArcFunction ρ z A) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0)
      (𝓝 (attractingArcFunction ρ z A 0))
    simp only [attractingArcFunction, ↓reduceIte]
    apply (hρt.comp hparamt).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ite_eq_right ht.2).symm
  · have hraw : ContinuousWithinAt (fun t : ℝ => ρ (A - Real.log t)) (Icc 0 1) t :=
      (hρc _ (hparam htI)).comp (f := fun u : ℝ => A - Real.log u) (x := t)
        (continuousAt_const.sub (Real.continuousAt_log ht0)).continuousWithinAt
        (fun _ ht => hparam ht)
    apply hraw.congr_of_eventuallyEq
    · have hne : ∀ᶠ u in 𝓝 t, u ≠ 0 := isClosed_singleton.compl_mem_nhds ht0
      filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with u hu
      exact ite_eq_right hu
    · exact ite_eq_right ht0

lemma exists_attracting_arc {ρ : ℝ → ℂ} {z : ℂ} {A : ℝ}
    (hρc : ContinuousOn ρ (Ici A)) (hρi : InjOn ρ (Ici A))
    (hρne : ∀ x : ℝ, A ≤ x → ρ x ≠ z)
    (hρt : Tendsto ρ atTop (𝓝 z)) :
    ∃ γ : C(I, ℂ), Injective γ ∧ γ 0 = z ∧ γ 1 = ρ A ∧
      range γ = insert z (ρ '' Ici A) := by
  classical
  let γ : C(I, ℂ) := ⟨fun t => attractingArcFunction ρ z A t,
    (attractingArcFunction_continuousOn hρc hρt).domRestrict⟩
  have hzero : γ 0 = z := by simp [γ, attractingArcFunction]
  have hone : γ 1 = ρ A := by simp [γ, attractingArcFunction]
  have hparam (t : I) : A ≤ A - Real.log t := by
    linarith [Real.log_nonpos t.property.1 t.property.2]
  have hvalue (t : I) (ht0 : (t : ℝ) ≠ 0) : γ t = ρ (A - Real.log t) :=
    ite_eq_right ht0
  refine ⟨γ, ?_, hzero, hone, ?_⟩
  · intro s t heq
    by_cases hs0 : (s : ℝ) = 0
    · have hs : s = 0 := Subtype.ext hs0
      rw [hs, hzero] at heq
      by_cases ht0 : (t : ℝ) = 0
      · exact hs.trans (Subtype.ext ht0).symm
      · rw [hvalue t ht0] at heq
        exact (hρne _ (hparam t) heq.symm).elim
    · by_cases ht0 : (t : ℝ) = 0
      · have ht : t = 0 := Subtype.ext ht0
        rw [ht, hzero, hvalue s hs0] at heq
        exact (hρne _ (hparam s) heq).elim
      · rw [hvalue s hs0, hvalue t ht0] at heq
        have he := hρi (hparam s) (hparam t) heq
        have hlog : Real.log (s : ℝ) = Real.log (t : ℝ) := by linarith
        apply Subtype.ext
        simpa only [Real.exp_log (lt_of_le_of_ne s.property.1 (Ne.symm hs0)),
          Real.exp_log (lt_of_le_of_ne t.property.1 (Ne.symm ht0))]
          using congrArg Real.exp hlog
  · ext w
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht0 : (t : ℝ) = 0
      · left
        have htz : t = 0 := Subtype.ext ht0
        exact htz ▸ hzero
      · exact Or.inr ⟨A - Real.log t, hparam t, (hvalue t ht0).symm⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨0, hzero⟩
      · let t : I := ⟨Real.exp (A - x), (Real.exp_pos _).le,
          Real.exp_le_one_iff.mpr (sub_nonpos.mpr hx)⟩
        refine ⟨t, ?_⟩
        rw [hvalue t (Real.exp_pos _).ne']
        change ρ (A - Real.log (Real.exp (A - x))) = ρ x
        rw [Real.log_exp, sub_sub_cancel]

end Submission.Obl.parabolic_point_separates_basin_from_equator
