import Submission.Port.RealIrreducible
import Submission.Obl.transit_repelling_asymptotics.Package
import Submission.Obl.continued_equator_contains_critical_tail.Extension

/-!
# The supplied repelling parametrization against the canonical coordinate

`S ξ = -kap a z (Ψ ξ)` is the supplied parametrization in the flipped coordinate. Deep in the
left half-plane, `Gr (S ξ) = S (conj ξ - 1/2)` and `S (ξ - 1) = Gr (Gr (S ξ))`. Backward orbits
`S (ξ - n)` are absorbed by the petal `P` of the Fatou coordinate `φ` of `Gr`, so
`ξ ↦ φ (S (ξ - n)) - n` (o030's `orbitCoordinate` for `ξ ↦ ξ - 1`) is a univalent holomorphic map
on a left half-plane commuting with the unit translation, hence `-ξ + b` (o030's
`halfplane_translation`). Consequently `S ξ` is the point `v ∈ P` with `φ v = -ξ + b`.
-/

open Complex Metric Set Filter Topology Function
open scoped ComplexConjugate

namespace Submission.Obl.transit_repelling_asymptotics

open Submission.Obl.normalized_fatou_coordinates_five
open Submission.Obl.continued_equator_contains_critical_tail

/-- Points of a left half-plane far from the origin: `Ψ` is close to `z` there. -/
theorem exists_close {Ψ : ℂ → ℂ} {z : ℂ} {R : ℝ}
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, R + 2 ≤ T ∧ ∀ ξ : ℂ, ξ.re < -T → ‖Ψ ξ - z‖ < ε := by
  have h1 := hΨt.eventually (Metric.ball_mem_nhds z hε)
  rw [eventually_inf_principal, ← Metric.cobounded_eq_cocompact] at h1
  obtain ⟨r, -, hr⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp h1
  refine ⟨max (R + 2) r, le_max_left _ _, fun ξ hξ => ?_⟩
  have hξR : ξ.re < -R := lt_of_lt_of_le hξ (by linarith [le_max_left (R + 2) r])
  have hξr : ξ ∈ (closedBall (0 : ℂ) r)ᶜ := by
    intro hmem
    rw [mem_closedBall, dist_zero_right] at hmem
    have h2 : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
    have h3 := neg_abs_le ξ.re
    have h4 : r ≤ max (R + 2) r := le_max_right _ _
    linarith
  have := hr hξr hξR
  rwa [dist_eq_norm] at this

/-- The matching of the supplied parametrization with the Fatou coordinate. -/
theorem orbit_matching {g Ψ Gr φ : ℂ → ℂ} {P : Set ℂ} {z a : ℂ} {R R2 δ : ℝ}
    (ha0 : a ≠ 0) (hR2 : 0 < R2) (hδ : 0 < δ) (hgz : g z = z)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨeq : ∀ ξ : ℂ, ξ.re < -R - 1 → g (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hGri : ∀ u₁ u₂ : ℂ, R2 ≤ ‖u₁‖ → R2 ≤ ‖u₂‖ → Gr u₁ = Gr u₂ → u₁ = u₂)
    (hGrg : ∀ y y' : ℂ, y ≠ z → ‖y' - z‖ < δ → g y' = y → Gr (-kap a z y) = -kap a z y')
    (hPo : IsOpen P) (hPn : ∀ v ∈ P, R2 < ‖v‖) (hPm : MapsTo Gr P P)
    (hPabs : ∀ s : ℕ → ℂ, (∀ᶠ n in atTop, s (n + 1) = Gr (Gr (s n))) →
      Tendsto s atTop (cocompact ℂ) → ∀ᶠ n in atTop, s n ∈ P)
    (hφd : DifferentiableOn ℂ φ P) (hφi : InjOn φ P)
    (hφF : ∀ v ∈ P, φ (Gr (Gr v)) = φ v + 1) :
    ∃ (R₃ : ℝ) (b : ℂ), R + 2 ≤ R₃ ∧
      ∀ ξ : ℂ, ξ.re < -R₃ → ∀ v ∈ P, φ v = -ξ + b → -kap a z (Ψ ξ) = v := by
  set H : Set ℂ := {ξ : ℂ | ξ.re < -R} with hH
  have hHo : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  -- `Ψ` avoids `z`
  have hΨne : ∀ ξ : ℂ, ξ.re < -R - 1 → Ψ ξ ≠ z := by
    intro ξ hξ he
    have h1 : ξ ∈ H := by
      show ξ.re < -R
      linarith
    have h2 : conj ξ + 1 / 2 ∈ H := by
      show (conj ξ + 1 / 2).re < -R
      simp only [Complex.add_re, Complex.conj_re]
      norm_num
      linarith
    have h3 := hΨi h2 h1 (by rw [← hΨeq ξ hξ, he, hgz])
    have h4 := congrArg Complex.re h3
    simp only [Complex.add_re, Complex.conj_re] at h4
    norm_num at h4
  -- thresholds
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  set δ₀ := min δ (1 / (‖a‖ * R2)) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min hδ (by positivity)
  obtain ⟨T, hTR, hT⟩ := exists_close hΨt hδ₀pos
  set R₃ := T + 2 with hR₃
  set U₀ : Set ℂ := {ξ : ℂ | ξ.re < -R₃} with hU₀
  have hU₀o : IsOpen U₀ := isOpen_lt Complex.continuous_re continuous_const
  set S : ℂ → ℂ := fun ξ => -kap a z (Ψ ξ) with hS
  -- norms
  have hSn : ∀ ξ : ℂ, ξ.re < -T → R2 < ‖S ξ‖ := by
    intro ξ hξ
    have hne := hΨne ξ (by linarith)
    have h1 := hT ξ hξ
    have h2 : ‖Ψ ξ - z‖ < 1 / (‖a‖ * R2) := lt_of_lt_of_le h1 (min_le_right _ _)
    have hpos : 0 < ‖Ψ ξ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    simp only [hS, norm_neg, norm_kap]
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith
  -- the half step and the full step
  have hconj : ∀ ξ : ℂ, conj (conj ξ - 1 / 2) + 1 / 2 = ξ := by
    intro ξ
    simp only [map_sub, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  have hhalf : ∀ ξ : ℂ, ξ.re < -T - 1 → Gr (S ξ) = S (conj ξ - 1 / 2) := by
    intro ξ hξ
    have hre : (conj ξ - 1 / 2).re = ξ.re - 1 / 2 := by
      simp only [Complex.sub_re, Complex.conj_re]
      norm_num
    apply hGrg (Ψ ξ) (Ψ (conj ξ - 1 / 2)) (hΨne ξ (by linarith))
    · exact lt_of_lt_of_le (hT _ (by rw [hre]; linarith)) (min_le_left _ _)
    · rw [hΨeq _ (by rw [hre]; linarith), hconj]
  have hstep : ∀ ξ : ℂ, ξ.re < -T - 1 → S (ξ - 1) = Gr (Gr (S ξ)) := by
    intro ξ hξ
    have hre : (conj ξ - 1 / 2).re = ξ.re - 1 / 2 := by
      simp only [Complex.sub_re, Complex.conj_re]
      norm_num
    rw [hhalf ξ hξ, hhalf _ (by rw [hre]; linarith)]
    congr 1
    simp only [map_sub, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  have hU₀T : ∀ ξ ∈ U₀, ξ.re < -T - 1 := by
    intro ξ hξ
    have : ξ.re < -R₃ := hξ
    linarith
  have hsubU : ∀ (ξ : ℂ) (n : ℕ), ξ ∈ U₀ → ξ - n ∈ U₀ := by
    intro ξ n hξ
    show (ξ - n).re < -R₃
    have : ξ.re < -R₃ := hξ
    simp only [Complex.sub_re, Complex.natCast_re]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  -- absorption of the backward orbits
  have habs : ∀ ξ ∈ U₀, ∃ n : ℕ, S (ξ - n) ∈ P := by
    intro ξ hξ
    have hrec : ∀ n : ℕ, S (ξ - (n + 1 : ℕ)) = Gr (Gr (S (ξ - n))) := by
      intro n
      rw [← hstep _ (hU₀T _ (hsubU ξ n hξ))]
      congr 1
      push_cast
      ring
    have hseq : Tendsto (fun n : ℕ => ξ - n) atTop (cocompact ℂ ⊓ 𝓟 H) := by
      refine tendsto_inf.mpr ⟨?_, ?_⟩
      · apply tendsto_cocompact_of_norm
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) - ‖ξ‖) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        refine tendsto_atTop_mono (fun n => ?_) h1
        have := norm_sub_norm_le (n : ℂ) ξ
        rw [Complex.norm_natCast, norm_sub_rev] at this
        linarith
      · apply tendsto_principal.mpr
        refine Eventually.of_forall (fun n => ?_)
        have h1 := hsubU ξ n hξ
        show (ξ - n).re < -R
        have : (ξ - n).re < -R₃ := h1
        linarith
    have hΨseq : Tendsto (fun n : ℕ => Ψ (ξ - n)) atTop (𝓝[≠] z) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hΨt.comp hseq, Eventually.of_forall (fun n => ?_)⟩
      have h1 := hsubU ξ n hξ
      exact hΨne _ (by have : (ξ - n).re < -R₃ := h1; linarith)
    have hSseq : Tendsto (fun n : ℕ => S (ξ - n)) atTop (cocompact ℂ) :=
      tendsto_cocompact_neg ((tendsto_kap ha0).comp hΨseq)
    obtain ⟨n, hn⟩ := (hPabs (fun n => S (ξ - n)) (Eventually.of_forall hrec) hSseq).exists
    exact ⟨n, hn⟩
  -- the orbit coordinate on the `ξ`-plane
  set F₀ : ℂ → ℂ := fun ξ => ξ - 1 with hF₀
  have hF₀it : ∀ (n : ℕ) (ξ : ℂ), F₀^[n] ξ = ξ - n := by
    intro n
    induction n with
    | zero => intro ξ; simp
    | succ n ih =>
      intro ξ
      rw [iterate_succ_apply', ih]
      simp only [hF₀]
      push_cast
      ring
  have hF₀d : Differentiable ℂ F₀ := differentiable_id.sub_const 1
  set P₀ : Set ℂ := U₀ ∩ S ⁻¹' P with hP₀
  set φ₀ : ℂ → ℂ := fun ξ => φ (S ξ) with hφ₀
  have hSd : ∀ ξ ∈ U₀, DifferentiableAt ℂ S ξ := by
    intro ξ hξ
    have hξH : ξ ∈ H := by
      show ξ.re < -R
      have : ξ.re < -R₃ := hξ
      linarith
    have h1 : DifferentiableAt ℂ Ψ ξ := hΨd.differentiableAt (hHo.mem_nhds hξH)
    have h2 := differentiableAt_kap ha0 (hΨne ξ (by have := hU₀T ξ hξ; linarith))
    exact (h2.comp ξ h1).neg
  have hP₀o : IsOpen P₀ :=
    ContinuousOn.isOpen_inter_preimage (fun ξ hξ => (hSd ξ hξ).continuousAt.continuousWithinAt)
      hU₀o hPo
  have hφ₀d : DifferentiableOn ℂ φ₀ P₀ := by
    intro ξ hξ
    have h1 : DifferentiableAt ℂ φ (S ξ) := hφd.differentiableAt (hPo.mem_nhds hξ.2)
    exact (h1.comp ξ (hSd ξ hξ.1)).differentiableWithinAt
  have hm₀ : MapsTo F₀ P₀ P₀ := by
    intro ξ hξ
    refine ⟨?_, ?_⟩
    · simpa [hF₀] using hsubU ξ 1 hξ.1
    · show S (ξ - 1) ∈ P
      rw [hstep ξ (hU₀T ξ hξ.1)]
      exact hPm (hPm hξ.2)
  have he₀ : ∀ ξ ∈ P₀, φ₀ (F₀ ξ) = φ₀ ξ + 1 := by
    intro ξ hξ
    show φ (S (ξ - 1)) = φ (S ξ) + 1
    rw [hstep ξ (hU₀T ξ hξ.1)]
    exact hφF _ hξ.2
  have hi₀ : InjOn φ₀ P₀ := by
    intro ξ₁ h₁ ξ₂ h₂ heq
    have h3 : S ξ₁ = S ξ₂ := hφi h₁.2 h₂.2 heq
    have h4 : kap a z (Ψ ξ₁) = kap a z (Ψ ξ₂) := neg_inj.mp h3
    have hne₁ := hΨne ξ₁ (by have := hU₀T ξ₁ h₁.1; linarith)
    have hne₂ := hΨne ξ₂ (by have := hU₀T ξ₂ h₂.1; linarith)
    have h5 : Ψ ξ₁ = Ψ ξ₂ := kap_injOn ha0 hne₁ hne₂ h4
    have hH₁ : ξ₁ ∈ H := by
      show ξ₁.re < -R
      have : ξ₁.re < -R₃ := h₁.1
      linarith
    have hH₂ : ξ₂ ∈ H := by
      show ξ₂.re < -R
      have : ξ₂.re < -R₃ := h₂.1
      linarith
    exact hΨi hH₁ hH₂ h5
  have ha₀ : ∀ ξ ∈ U₀, ∃ n : ℕ, F₀^[n] ξ ∈ P₀ := by
    intro ξ hξ
    obtain ⟨n, hn⟩ := habs ξ hξ
    exact ⟨n, by rw [hF₀it]; exact ⟨hsubU ξ n hξ, hn⟩⟩
  set T₀ := orbitCoordinate F₀ φ₀ P₀ with hT₀
  -- `T₀` is a translation
  have hmU : MapsTo F₀ U₀ U₀ := fun ξ hξ => by simpa [hF₀] using hsubU ξ 1 hξ
  have hneg : ∀ ζ : ℂ, R₃ < ζ.re → -ζ ∈ U₀ := by
    intro ζ hζ
    show (-ζ).re < -R₃
    rw [Complex.neg_re]
    linarith
  have htd : DifferentiableOn ℂ (fun ζ => T₀ (-ζ)) {ζ : ℂ | R₃ < ζ.re} := by
    intro ζ hζ
    have h1 := orbitCoordinate_analytic hF₀d hP₀o hφ₀d hm₀ he₀ (ha₀ _ (hneg ζ hζ))
    exact (h1.differentiableAt.comp ζ differentiableAt_id.neg).differentiableWithinAt
  have hTi : InjOn T₀ U₀ :=
    orbitCoordinate_injOn (Φ := fun ξ => -ξ) hm₀ he₀ hi₀ hmU
      (fun ξ _ => by simp only [hF₀]; ring) (fun ξ₁ _ ξ₂ _ h => neg_inj.mp h) ha₀
  have hti : InjOn (fun ζ => T₀ (-ζ)) {ζ : ℂ | R₃ < ζ.re} := by
    intro ζ₁ h₁ ζ₂ h₂ heq
    exact neg_inj.mp (hTi (hneg ζ₁ h₁) (hneg ζ₂ h₂) heq)
  have hts : ∀ ζ : ℂ, R₃ < ζ.re → T₀ (-(ζ + 1)) = T₀ (-ζ) + 1 := by
    intro ζ hζ
    have h1 := orbitCoordinate_step hm₀ he₀ (ha₀ _ (hneg ζ hζ))
    have h2 : F₀ (-ζ) = -(ζ + 1) := by simp only [hF₀]; ring
    rw [h2] at h1
    exact h1
  obtain ⟨b, hb⟩ := halfplane_translation htd hti hts
  have hT₀eq : ∀ ξ ∈ U₀, T₀ ξ = -ξ + b := by
    intro ξ hξ
    have hξ' : R₃ < (-ξ).re := by
      have : ξ.re < -R₃ := hξ
      rw [Complex.neg_re]
      linarith
    have := hb (-ξ) hξ'
    simpa only [neg_neg] using this
  -- iterates of `Gr ∘ Gr` on the petal
  have hGGit : ∀ (n : ℕ), ∀ v ∈ P,
      (fun v => Gr (Gr v))^[n] v ∈ P ∧ φ ((fun v => Gr (Gr v))^[n] v) = φ v + n := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      obtain ⟨h1, h2⟩ := ih v hv
      rw [iterate_succ_apply']
      refine ⟨hPm (hPm h1), ?_⟩
      rw [hφF _ h1, h2]
      push_cast
      ring
  -- backward uniqueness
  have hback : ∀ (n : ℕ), ∀ ξ ∈ U₀, ∀ v ∈ P,
      S (ξ - n) = (fun v => Gr (Gr v))^[n] v → S ξ = v := by
    intro n
    induction n with
    | zero => intro ξ hξ v hv h; simpa using h
    | succ n ih =>
      intro ξ hξ v hv h
      have h1 : S ((ξ - 1) - n) = (fun v => Gr (Gr v))^[n] (Gr (Gr v)) := by
        rw [← iterate_succ_apply]
        rw [← h]
        congr 1
        push_cast
        ring
      have h2 := ih (ξ - 1) (by simpa using hsubU ξ 1 hξ) (Gr (Gr v)) (hPm (hPm hv)) h1
      rw [hstep ξ (hU₀T ξ hξ)] at h2
      have hSξ : R2 ≤ ‖S ξ‖ := (hSn ξ (by have := hU₀T ξ hξ; linarith)).le
      have hGSξ : R2 ≤ ‖Gr (S ξ)‖ := by
        rw [hhalf ξ (hU₀T ξ hξ)]
        refine (hSn _ ?_).le
        simp only [Complex.sub_re, Complex.conj_re]
        have := hU₀T ξ hξ
        norm_num
        linarith
      have hv' : R2 ≤ ‖v‖ := (hPn v hv).le
      have hGv : R2 ≤ ‖Gr v‖ := (hPn _ (hPm hv)).le
      exact hGri _ _ hSξ hv' (hGri _ _ hGSξ hGv h2)
  refine ⟨R₃, b, by linarith, fun ξ hξ v hv hφv => ?_⟩
  obtain ⟨n, hn⟩ := ha₀ ξ hξ
  have h1 : T₀ ξ = φ₀ (F₀^[n] ξ) - n := orbitCoordinate_eq hm₀ he₀ hn
  rw [hT₀eq ξ hξ, hF₀it] at h1
  have h2 : φ (S (ξ - n)) = φ ((fun v => Gr (Gr v))^[n] v) := by
    rw [(hGGit n v hv).2, hφv]
    have : φ₀ (ξ - n) = φ (S (ξ - n)) := rfl
    rw [← this]
    linear_combination -h1
  have hn' : ξ - n ∈ P₀ := by rw [← hF₀it]; exact hn
  have h3 := hφi hn'.2 (hGGit n v hv).1 h2
  exact hback n ξ hξ v hv h3

end Submission.Obl.transit_repelling_asymptotics
