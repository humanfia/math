import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_point_separates_basin_from_equator.Repelling

open Set Filter Topology Function
open scoped unitInterval

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

noncomputable def arcFunction (Ψ : ℂ → ℂ) (z : ℂ) (x t : ℝ) : ℂ := by
  classical
  exact if t = 0 then z else Ψ ((x + Real.log t : ℝ) : ℂ)

lemma arcFunction_continuousOn {Ψ : ℂ → ℂ} {z : ℂ} {R x : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hx : x < -R) : ContinuousOn (arcFunction Ψ z x) (Icc 0 1) := by
  classical
  intro t htI
  by_cases ht0 : t = 0
  · subst t
    rw [← continuousWithinAt_sdiff_self]
    have hlog : Tendsto Real.log (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) atBot :=
      Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ (sdiff_subset_compl _ _))
    have hlim := (repelling_real_tendsto ht).comp
      (tendsto_atBot_add_const_left _ x hlog)
    change Tendsto (arcFunction Ψ z x) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0)
      (𝓝 (arcFunction Ψ z x 0))
    simp only [arcFunction, ↓reduceIte]
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply]
    exact (ite_eq_right ht.2).symm
  · have hparam : x + Real.log t < -R :=
      (add_le_of_nonpos_right (Real.log_nonpos htI.1 htI.2)).trans_lt hx
    have hΨ := hd.continuousOn.continuousAt
      ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (x := ((x + Real.log t : ℝ) : ℂ)) hparam)
    have hp : ContinuousAt (fun u : ℝ => ((x + Real.log u : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.add (Real.continuousAt_log ht0))
    have hraw : ContinuousAt (fun u : ℝ => Ψ ((x + Real.log u : ℝ) : ℂ)) t :=
      hΨ.tendsto.comp hp.tendsto
    apply hraw.continuousWithinAt.congr_of_eventuallyEq
    · have hne : ∀ᶠ u in 𝓝 t, u ≠ 0 := isClosed_singleton.compl_mem_nhds ht0
      filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with u hu
      exact ite_eq_right hu
    · exact ite_eq_right ht0

lemma exists_equator_arc {Ψ : ℂ → ℂ} {z : ℂ} {R x : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hx : x < -R) :
    ∃ γ : C(I, ℂ), Injective γ ∧ γ 0 = z ∧ γ 1 = Ψ (x : ℂ) ∧
      Set.range γ = insert z ((fun y : ℝ => Ψ (y : ℂ)) '' Iic x) := by
  classical
  let γ : C(I, ℂ) := ⟨fun t => arcFunction Ψ z x t,
    (arcFunction_continuousOn hd ht hx).domRestrict⟩
  have hzero : γ 0 = z := by simp [γ, arcFunction]
  have hone : γ 1 = Ψ (x : ℂ) := by simp [γ, arcFunction]
  have hparam (t : I) : x + Real.log t < -R :=
    (add_le_of_nonpos_right (Real.log_nonpos t.property.1 t.property.2)).trans_lt hx
  have hvalue (t : I) (ht0 : (t : ℝ) ≠ 0) :
      γ t = Ψ ((x + Real.log t : ℝ) : ℂ) := by
    change (if (t : ℝ) = 0 then z else Ψ ((x + Real.log t : ℝ) : ℂ)) = _
    exact ite_eq_right ht0
  refine ⟨γ, ?_, hzero, hone, ?_⟩
  · intro s t heq
    by_cases hs0 : (s : ℝ) = 0
    · have hs : s = 0 := Subtype.ext hs0
      rw [hs, hzero] at heq
      by_cases ht0 : (t : ℝ) = 0
      · exact hs.trans (Subtype.ext ht0).symm
      · rw [hvalue t ht0] at heq
        exact (repelling_ne_limit hd hi ht (hparam t) heq.symm).elim
    · by_cases ht0 : (t : ℝ) = 0
      · have htz : t = 0 := Subtype.ext ht0
        rw [htz, hzero, hvalue s hs0] at heq
        exact (repelling_ne_limit hd hi ht (hparam s) heq).elim
      · rw [hvalue s hs0, hvalue t ht0] at heq
        have hp := congrArg Complex.re (hi (hparam s) (hparam t) heq)
        simp only [Complex.ofReal_re, add_right_inj] at hp
        have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (fun he => hs0 he.symm)
        have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun he => ht0 he.symm)
        apply Subtype.ext
        simpa only [Real.exp_log hspos, Real.exp_log htpos] using congrArg Real.exp hp
  · ext w
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht0 : (t : ℝ) = 0
      · left
        have htz : t = 0 := Subtype.ext ht0
        exact htz ▸ hzero
      · right
        exact ⟨x + Real.log t, add_le_of_nonpos_right
          (Real.log_nonpos t.property.1 t.property.2), (hvalue t ht0).symm⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨0, hzero⟩
      · let t : I := ⟨Real.exp (y - x), (Real.exp_pos _).le,
          Real.exp_le_one_iff.mpr (sub_nonpos.mpr hy)⟩
        refine ⟨t, ?_⟩
        rw [hvalue t (Real.exp_pos _).ne']
        change Ψ ((x + Real.log (Real.exp (y - x)) : ℝ) : ℂ) = Ψ (y : ℂ)
        rw [Real.log_exp, add_sub_cancel]

/-- Every injective parametrization of a closed equator tail has a germ at its
parabolic endpoint preserved by the odd return. Compactness keeps a small
initial arc away from the terminal fundamental interval. -/
lemma equator_arc_eventually_invariant {c z : ℂ} {Ψ : ℂ → ℂ} {R x : ℝ}
    (hz : (LeanEval.ComplexAnalysis.Tantibar c)^[5] z = z)
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (heq : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (LeanEval.ComplexAnalysis.Tantibar c)^[5] (Ψ ξ) =
        Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hx : x < -R) {γ : C(I, ℂ)} (hγ0 : γ 0 = z)
    (hγr : range γ = insert z ((fun y : ℝ => Ψ (y : ℂ)) '' Iic x)) :
    ∀ᶠ t : I in 𝓝 0,
      (LeanEval.ComplexAnalysis.Tantibar c)^[5] (γ t) ∈ range γ := by
  let B := (fun y : ℝ => Ψ (y : ℂ)) '' Icc (x - 1) x
  have hBc : IsCompact B := isCompact_Icc.image_of_continuousOn
    (hd.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun y hy => lt_of_le_of_lt hy.2 hx))
  have hzB : z ∉ B := by
    rintro ⟨y, hy, hyz⟩
    exact repelling_ne_limit hd hi ht (hy.2.trans_lt hx) hyz
  have hnear : ∀ᶠ t : I in 𝓝 0, γ t ∉ B := by
    have hlim := γ.continuous.tendsto (0 : I)
    rw [hγ0] at hlim
    exact hlim.eventually (hBc.isClosed.isOpen_compl.mem_nhds hzB)
  filter_upwards [hnear] with t htB
  have hmem : γ t ∈ insert z ((fun y : ℝ => Ψ (y : ℂ)) '' Iic x) :=
    hγr ▸ mem_range_self t
  rcases hmem with htz | ⟨y, hy, hyt⟩
  · rw [htz, hz]
    exact ⟨0, hγ0⟩
  · have hy' : y < x - 1 := by
      by_contra h
      exact htB ⟨y, ⟨le_of_not_gt h, hy⟩, hyt⟩
    have hstep : (LeanEval.ComplexAnalysis.Tantibar c)^[5] (Ψ (y : ℂ)) =
        Ψ ((y + 1 / 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_re, Complex.conj_ofReal, Complex.ofReal_add,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        using heq (y : ℂ) (by simpa only [Complex.ofReal_re] using
          (show y < -R - 1 by linarith))
    rw [← hyt, hstep, hγr]
    exact Or.inr ⟨y + 1 / 2, by change y + 1 / 2 ≤ x; linarith, rfl⟩

lemma exists_invariant_equator_arc {c z : ℂ} {Ψ : ℂ → ℂ} {R x : ℝ}
    (hz : (LeanEval.ComplexAnalysis.Tantibar c)^[5] z = z)
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (heq : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (LeanEval.ComplexAnalysis.Tantibar c)^[5] (Ψ ξ) =
        Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hx : x < -R) :
    ∃ γ : C(I, ℂ), Injective γ ∧ γ 0 = z ∧ γ 1 = Ψ (x : ℂ) ∧
      range γ = insert z ((fun y : ℝ => Ψ (y : ℂ)) '' Iic x) ∧
      ∀ᶠ t : I in 𝓝 0,
        (LeanEval.ComplexAnalysis.Tantibar c)^[5] (γ t) ∈ range γ := by
  obtain ⟨γ, hγi, hγ0, hγ1, hγr⟩ := exists_equator_arc hd hi ht hx
  exact ⟨γ, hγi, hγ0, hγ1, hγr,
    equator_arc_eventually_invariant hz hd hi ht heq hx hγ0 hγr⟩

end Submission.Obl.parabolic_point_separates_basin_from_equator
