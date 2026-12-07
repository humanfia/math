import Submission.Port.RealIrreducible
import Mathlib

open Complex Set Filter Topology Function Metric

namespace Submission.Obl.repelling_equator_orbit_meets_basin

/-- Uniform radial Cauchy control and separation from the boundary force every
boundary point to be the landing point of a radial access. -/
lemma exists_radial_limit_at_frontier {K : Set ℂ} {F : ℂ → ℂ}
    (hK : IsClosed K) (hFc : ContinuousOn F {ζ : ℂ | 1 < ‖ζ‖})
    (hFs : SurjOn F {ζ : ℂ | 1 < ‖ζ‖} Kᶜ)
    (hfar : ∀ τ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ ζ : ℂ, 1 + τ ≤ ‖ζ‖ →
      ε ≤ infDist (F ζ) K)
    (hland : ∀ ε > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ∀ s ∈ Ioo (1 : ℝ) (1 + τ), ∀ s' ∈ Ioo (1 : ℝ) (1 + τ),
        dist (F ((s : ℂ) * ξ)) (F ((s' : ℂ) * ξ)) < ε)
    {p : ℂ} (hp : p ∈ frontier K) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧
      Tendsto (fun s : ℝ => F ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 p) := by
  classical
  have hpK : p ∈ K := hK.frontier_subset hp
  have hpcl : p ∈ closure Kᶜ := by
    exact frontier_subset_closure ((frontier_compl K).symm ▸ hp)
  obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.mp hpcl
  choose ζ hζ hζw using fun n => hFs (hw n)
  obtain ⟨θ, hθ, k, hk, hkt⟩ := isCompact_Icc.tendsto_subseq
    (fun n => show Complex.arg (ζ n) ∈ Icc (-Real.pi) Real.pi from
      ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)
  let ξ := Complex.exp (θ * Complex.I)
  have hξ : ‖ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hsmall (τ : ℝ) (hτ : 0 < τ) : ∀ᶠ n in atTop, ‖ζ n‖ < 1 + τ := by
    obtain ⟨ε, hε, hsep⟩ := hfar τ hτ
    have hd := (hwt.dist tendsto_const_nhds).eventually
      (eventually_lt_nhds (show dist p p < ε by simpa using hε))
    filter_upwards [hd] with n hn
    by_contra h
    have hlow := hsep (ζ n) (le_of_not_gt h)
    have hu : infDist (F (ζ n)) K ≤ dist (w n) p := by
      rw [hζw n]
      exact infDist_le_dist_of_mem hpK
    linarith
  refine ⟨ξ, hξ, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨τ, hτ, hτland⟩ := hland (ε / 2) (half_pos hε)
  have hbound (s : ℝ) (hs : s ∈ Ioo (1 : ℝ) (1 + τ)) :
      dist (F ((s : ℂ) * ξ)) p ≤ ε / 2 := by
    have hn (u : ℝ) : ‖(s : ℂ) * Complex.exp (u * Complex.I)‖ = s := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith [hs.1])]
    have hFt : Tendsto (fun n => F ((s : ℂ) * Complex.exp (Complex.arg (ζ (k n)) * Complex.I)))
        atTop (𝓝 (F ((s : ℂ) * ξ))) := by
      have hct : ContinuousAt F ((s : ℂ) * ξ) := hFc.continuousAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (by
          change 1 < ‖(s : ℂ) * Complex.exp (θ * Complex.I)‖
          rw [hn]
          exact hs.1))
      exact hct.tendsto.comp (by
        change Tendsto (fun n => (s : ℂ) * Complex.exp ((Complex.arg (ζ (k n)) : ℂ) * Complex.I))
          atTop (𝓝 ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        exact tendsto_const_nhds.mul (Complex.continuous_exp.tendsto _ |>.comp
          ((continuous_ofReal.tendsto θ |>.comp hkt).mul_const Complex.I)))
    apply le_of_tendsto (hFt.dist (hwt.comp hk.tendsto_atTop))
    filter_upwards [hk.tendsto_atTop.eventually (hsmall τ hτ)] with n hnζ
    have hh := hτland (Complex.exp (Complex.arg (ζ (k n)) * Complex.I))
      (Complex.norm_exp_ofReal_mul_I _) s hs ‖ζ (k n)‖ ⟨hζ (k n), hnζ⟩
    rw [Complex.norm_mul_exp_arg_mul_I, hζw] at hh
    exact hh.le
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ s : ℝ in 𝓝[>] 1, s < 1 + τ from
      (eventually_lt_nhds (by linarith : (1 : ℝ) < 1 + τ)).filter_mono nhdsWithin_le_nhds)] with s hs hsτ
  exact lt_of_le_of_lt (hbound s ⟨hs, hsτ⟩) (by linarith)

/-- A landed radial access is a compact continuum meeting the closed set only
at its landing point. -/
lemma compact_access_of_radial_limit {K : Set ℂ} {F : ℂ → ℂ} {ξ p : ℂ}
    (hFc : ContinuousOn F {ζ : ℂ | 1 < ‖ζ‖})
    (hFK : MapsTo F {ζ : ℂ | 1 < ‖ζ‖} Kᶜ) (hξ : ‖ξ‖ = 1)
    (ht : Tendsto (fun s : ℝ => F ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 p)) :
    ∃ A : Set ℂ, IsCompact A ∧ IsConnected A ∧ p ∈ A ∧
      (∃ q ∈ A, q ∉ K) ∧ A ∩ K ⊆ {p} := by
  classical
  let f : ℝ → ℂ := fun s => F ((s : ℂ) * ξ)
  let g := Function.update f 1 p
  have hn (s : ℝ) (hs : 1 < s) : 1 < ‖(s : ℂ) * ξ‖ := by
    simpa only [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < s)] using hs
  have hgc : ContinuousOn g (Icc (1 : ℝ) 2) := by
    rw [continuousOn_update_iff, Icc_sdiff_left]
    refine ⟨hFc.comp (by fun_prop) (fun s hs => hn s hs.1), fun _ => ?_⟩
    exact ht.mono_left (nhdsWithin_mono 1 (fun s hs => hs.1))
  have hpA : p ∈ g '' Icc (1 : ℝ) 2 := ⟨1, by norm_num, by simp [g]⟩
  refine ⟨g '' Icc (1 : ℝ) 2, isCompact_Icc.image_of_continuousOn hgc,
    ⟨⟨p, hpA⟩, isPreconnected_Icc.image _ hgc⟩, hpA, ?_, ?_⟩
  · refine ⟨f 2, ⟨2, by norm_num, by simp [g]⟩, hFK (hn 2 (by norm_num))⟩
  · rintro w ⟨⟨t, htI, rfl⟩, hwK⟩
    by_cases ht1 : t = 1
    · subst t
      simp [g]
    · have hgt : g t = f t := Function.update_of_ne ht1 _ _
      exact False.elim (hFK (hn t (lt_of_le_of_ne htI.1 (Ne.symm ht1))) (show f t ∈ K from hgt ▸ hwK))

end Submission.Obl.repelling_equator_orbit_meets_basin
