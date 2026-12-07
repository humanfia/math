import Submission.Port.RealIrreducible
import Mathlib

namespace Submission.Obl.equator_julia_point_separates_forward_image

open Set Filter Topology Function Metric

lemma real_tendsto_cocompact_atBot :
    Tendsto (fun t : ℝ => (t : ℂ)) atBot (cocompact ℂ) :=
  Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left atBot_le_cocompact

lemma repelling_real_tendsto {Ψ : ℂ → ℂ} {z : ℂ} {R : ℝ}
    (hlim : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)) :
    Tendsto (fun t : ℝ => Ψ (t : ℂ)) atBot (𝓝 z) := by
  apply hlim.comp
  apply tendsto_inf.mpr
  refine ⟨real_tendsto_cocompact_atBot, tendsto_principal.mpr ?_⟩
  simpa only [mem_ofPred_eq, Complex.ofReal_re] using eventually_lt_atBot (-R)

/-- A univalent holomorphic half-plane parametrization cannot attain its limit at
infinity. This does not require a dynamical functional equation. -/
lemma repelling_ne_limit {Ψ : ℂ → ℂ} {z : ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hlim : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    {ξ : ℂ} (hξ : ξ.re < -R) : Ψ ξ ≠ z := by
  intro heq
  have hHo : IsOpen {ξ : ℂ | ξ.re < -R} := isOpen_lt Complex.continuous_re continuous_const
  have ha := hd.analyticAt (hHo.mem_nhds hξ)
  have hopen : 𝓝 (Ψ ξ) ≤ map Ψ (𝓝 ξ) := by
    apply ha.eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro hc
    have he : ∀ᶠ η in 𝓝 ξ, η = ξ := by
      filter_upwards [hc, hHo.mem_nhds hξ] with η hη hηH
      exact hi hηH hξ hη
    have he' := he.filter_mono (nhdsWithin_le_nhds (s := {ξ}ᶜ))
    obtain ⟨η, hηeq, hηne⟩ := (he'.and self_mem_nhdsWithin).exists
    exact hηne hηeq
  have him : Ψ '' ({η : ℂ | η.re < -R} ∩ ball ξ 1) ∈ 𝓝 z := by
    rw [← heq]
    apply hopen
    exact image_mem_map (inter_mem (hHo.mem_nhds hξ) (ball_mem_nhds ξ zero_lt_one))
  have hev := (repelling_real_tendsto hlim).eventually him
  have hreal : ∀ᶠ t : ℝ in atBot, t < -R ∧ t < ξ.re - 1 :=
    (eventually_lt_atBot (-R)).and (eventually_lt_atBot (ξ.re - 1))
  obtain ⟨t, ht, ⟨η, hη, hηeq⟩⟩ := (hreal.and hev).exists
  have hηt : η = (t : ℂ) := hi hη.1 ht.1 hηeq
  have hdist : |t - ξ.re| < 1 := by
    have habs := Complex.abs_re_le_norm ((t : ℂ) - ξ)
    have hb := hη.2
    rw [hηt, mem_ball, dist_eq_norm] at hb
    simpa only [Complex.sub_re, Complex.ofReal_re] using lt_of_le_of_lt habs hb
  have hneg := (abs_lt.mp hdist).1
  linarith

/-- The real equator is a connected curve on every interval contained in its
half-plane of definition. -/
lemma repelling_real_continuousOn {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) :
    ContinuousOn (fun t : ℝ => Ψ (t : ℂ)) (Iio (-R)) := by
  apply hd.continuousOn.comp Complex.continuous_ofReal.continuousOn
  exact fun t ht => ht

/-- Compactify the left real ray by its limit point. -/
noncomputable def equatorArc (Ψ : ℂ → ℂ) (z : ℂ) (a : ℝ) : ℝ → ℂ :=
  Function.update (fun t : ℝ => Ψ ((a + 1 - t⁻¹ : ℝ) : ℂ)) 0 z

lemma equatorArc_zero (Ψ : ℂ → ℂ) (z : ℂ) (a : ℝ) :
    equatorArc Ψ z a 0 = z := by simp [equatorArc]

lemma equatorArc_of_ne {Ψ : ℂ → ℂ} {z : ℂ} {a t : ℝ} (ht : t ≠ 0) :
    equatorArc Ψ z a t = Ψ ((a + 1 - t⁻¹ : ℝ) : ℂ) := by
  simp only [equatorArc, Function.update_of_ne ht]

lemma equatorArc_one (Ψ : ℂ → ℂ) (z : ℂ) (a : ℝ) :
    equatorArc Ψ z a 1 = Ψ (a : ℂ) := by simp [equatorArc]

lemma ray_parameter_le {a t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht0 : t ≠ 0) :
    a + 1 - t⁻¹ ≤ a := by
  have htpos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
  have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ htpos).mpr ht.2
  linarith

lemma continuousOn_equatorArc {Ψ : ℂ → ℂ} {z : ℂ} {R a : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hlim : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (ha : a < -R) : ContinuousOn (equatorArc Ψ z a) (Icc 0 1) := by
  classical
  rw [equatorArc, continuousOn_update_iff]
  constructor
  · intro t ht
    have htp : ContinuousAt (fun s : ℝ => a + 1 - s⁻¹) t := by
      exact continuousAt_const.sub (continuousAt_id.inv₀ ht.2)
    apply (hd.continuousOn.continuousAt ?_).comp_continuousWithinAt
      (Complex.continuous_ofReal.continuousAt.comp htp).continuousWithinAt
    apply (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
    exact (ray_parameter_le ht.1 ht.2).trans_lt ha
  · intro _
    have ht : Tendsto (fun t : ℝ => a + 1 - t⁻¹) (𝓝[>] 0) atBot := by
      simpa only [sub_eq_add_neg, Function.comp_def] using
        tendsto_atBot_add_const_left (𝓝[>] (0 : ℝ)) (a + 1)
          (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
    apply ((repelling_real_tendsto hlim).comp ht).mono_left
    apply nhdsWithin_mono
    rintro t ⟨ht, ht0⟩
    exact lt_of_le_of_ne ht.1 (show t ≠ 0 from ht0).symm

lemma injOn_equatorArc {Ψ : ℂ → ℂ} {z : ℂ} {R a : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hlim : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (ha : a < -R) : InjOn (equatorArc Ψ z a) (Icc 0 1) := by
  intro s hs t ht heq
  by_cases hs0 : s = 0
  · subst s
    by_contra ht0
    rw [equatorArc_zero, equatorArc_of_ne (Ne.symm ht0)] at heq
    exact repelling_ne_limit hd hi hlim ((ray_parameter_le ht (Ne.symm ht0)).trans_lt ha)
      heq.symm
  · by_cases ht0 : t = 0
    · subst t
      rw [equatorArc_of_ne hs0, equatorArc_zero] at heq
      exact (repelling_ne_limit hd hi hlim ((ray_parameter_le hs hs0).trans_lt ha) heq).elim
    · rw [equatorArc_of_ne hs0, equatorArc_of_ne ht0] at heq
      have hst := hi ((ray_parameter_le hs hs0).trans_lt ha)
        ((ray_parameter_le ht ht0).trans_lt ha) heq
      exact inv_injective (sub_right_injective (Complex.ofReal_injective hst))

lemma equatorArc_image {Ψ : ℂ → ℂ} {z : ℂ} {a : ℝ} :
    equatorArc Ψ z a '' Icc 0 1 = insert z ((fun t : ℝ => Ψ (t : ℂ)) '' Iic a) := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases ht0 : t = 0
    · simp [ht0, equatorArc_zero]
    · exact Or.inr ⟨a + 1 - t⁻¹, ray_parameter_le ht ht0, (equatorArc_of_ne ht0).symm⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, equatorArc_zero _ _ _⟩
    · have hden : 1 ≤ a + 1 - t := by
        have ht' : t ≤ a := ht
        linarith
      have hdenpos : 0 < a + 1 - t := zero_lt_one.trans_le hden
      have hu : (a + 1 - t)⁻¹ ∈ Icc (0 : ℝ) 1 :=
        ⟨(inv_pos.mpr hdenpos).le, (inv_le_one₀ hdenpos).mpr hden⟩
      refine ⟨(a + 1 - t)⁻¹, hu, ?_⟩
      rw [equatorArc_of_ne (inv_pos.mpr hdenpos).ne', inv_inv]
      congr 2
      ring

end Submission.Obl.equator_julia_point_separates_forward_image
