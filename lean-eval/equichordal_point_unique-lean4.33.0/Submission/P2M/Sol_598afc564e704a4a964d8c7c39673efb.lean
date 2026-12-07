import Submission.P2M.Context_c2b3705f2ea841ed96de6a27e17e5f61
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_equivariant_quotient_pullback
import Submission.Theorems.Thm_Geometry_Equichordal_complex_scaling_quotient_analytic_inversion
import Submission.Theorems.Thm_Geometry_Equichordal_complex_scaling_quotient_geometry
import Mathlib.Topology.Maps.Proper.Basic
                                                                               
                                                                                    
                                                                          
                                         

open Geometry.Equichordal Topology Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_598afc564e704a4a964d8c7c39673efb.solution {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] [AddAction ℤ X]
    (q : X → Q) (hq : IsAddQuotientCoveringMap q ℤ)
    (hact : ∀ n : ℤ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : X => n +ᵥ x))
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (s u : X → ℂˣ)
    (hsa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s)
    (hua : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u)
    (hscale : ∀ (n : ℤ) x,
      (s (n +ᵥ x) : ℂ) = (μ : ℂ)^n * (s x : ℂ) ∧
      (u (n +ᵥ x) : ℂ) = (μ : ℂ)^(-n) * (u x : ℂ)) :
    letI : ChartedSpace ℂ Q :=
      hq.isCoveringMap.isLocalHomeomorph.chartedSpace hq.surjective
    letI : AddAction ℤ ℂˣ := complexScalingAction μ hμ0.ne'
    let T := ComplexScalingQuotient μ hμ0.ne'
    let ρ : ℂˣ → T := complexScalingProjection μ hμ0.ne'
    ∃ hρ : IsAddQuotientCoveringMap ρ ℤ,
      T2Space T ∧ CompactSpace T ∧ ConnectedSpace T ∧ SecondCountableTopology T ∧
      letI : ChartedSpace ℂ T :=
        hρ.isCoveringMap.isLocalHomeomorph.chartedSpace hρ.surjective
      IsManifold 𝓘(ℂ, ℂ) ω Q ∧ IsManifold 𝓘(ℂ, ℂ) ω T ∧
      ∃ (J : T ≃ₜ T) (τs τu : Q → T),
        Involutive J ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω J ∧
        (∀ z : ℂˣ, J (ρ z) = ρ z⁻¹) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τs ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τu ∧
        (∀ x, τs (q x) = ρ (s x) ∧ τu (q x) = ρ (u x)) ∧
        (IsLocalHomeomorph τs ↔ IsLocalHomeomorph s) ∧
        (IsLocalHomeomorph τu ↔ IsLocalHomeomorph u) ∧
        (IsProperMap τs ↔ CompactSpace Q) ∧
        (IsProperMap τu ↔ CompactSpace Q) ∧
        (∃ e : X ≃ₜ {v : Q × ℂˣ // τs v.1 = ρ v.2},
          ∀ x, (e x).val = (q x, s x)) ∧
        (∃ e : X ≃ₜ {v : Q × ℂˣ // J (τu v.1) = ρ v.2},
          ∀ x, (e x).val = (q x, (u x)⁻¹)) ∧
        (∀ (R : X → X) (r : Q → Q),
          (∀ x, r (q x) = q (R x)) →
          (∀ x, s (R x) = u x ∧ u (R x) = s x) →
          ∀ y, τs (r y) = τu y ∧ τu (r y) = τs y) ∧
        ∀ f g : Q → T,
          (∀ x, f (q x) = ρ (s x) ∧ g (q x) = ρ (u x)) →
          f = τs ∧ g = τu := by
  letI : ChartedSpace ℂ Q :=
    hq.isCoveringMap.isLocalHomeomorph.chartedSpace hq.surjective
  letI : AddAction ℤ ℂˣ := complexScalingAction μ hμ0.ne'
  let T := ComplexScalingQuotient μ hμ0.ne'
  let ρ : ℂˣ → T := complexScalingProjection μ hμ0.ne'
  obtain ⟨hρ, hT2, hcompact, hconnected, hcount, hTman, hρa, _,
    J, ⟨hJi, hJa, hJρ⟩, _⟩ := complex_scaling_quotient_analytic_inversion μ hμ0 hμ1
  letI : T2Space T := hT2
  letI : CompactSpace T := hcompact
  letI : ChartedSpace ℂ T :=
    hρ.isCoveringMap.isLocalHomeomorph.chartedSpace hρ.surjective
  letI : IsManifold 𝓘(ℂ, ℂ) ω T := hTman
  obtain ⟨hUact, _, _, _, _, _⟩ := complex_scaling_quotient_geometry μ hμ0 hμ1
  have hseq (n : ℤ) (x : X) : s (n +ᵥ x) = n +ᵥ s x := by
    apply Units.ext
    change (s (n +ᵥ x) : ℂ) =
      ((Units.mk0 (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ0.ne')) ^ n * s x : ℂˣ).val
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0] using (hscale n x).1
  let v : X → ℂˣ := fun x => (u x)⁻¹
  have hva : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω v :=
    (contMDiff_inv 𝓘(ℂ, ℂ) ω).comp hua
  have hveq (n : ℤ) (x : X) : v (n +ᵥ x) = n +ᵥ v x := by
    apply Units.ext
    change ((u (n +ᵥ x))⁻¹ : ℂˣ).val =
      ((Units.mk0 (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ0.ne')) ^ n * (u x)⁻¹ : ℂˣ).val
    simp only [v, Units.val_inv_eq_inv_val]
    rw [(hscale n x).2]
    simp [Units.val_zpow_eq_zpow_val, mul_inv_rev, zpow_neg, mul_comm]
  obtain ⟨hQman, _, τs, ⟨hτsa, hτsq, hτsL, hEs⟩, _⟩ :=
    analytic_equivariant_quotient_pullback q hq ρ hρ hact hUact s hsa hseq
  letI : IsManifold 𝓘(ℂ, ℂ) ω Q := hQman
  obtain ⟨_, _, V, ⟨hVa, hVq, hVL, hEv⟩, _⟩ :=
    analytic_equivariant_quotient_pullback q hq ρ hρ hact hUact v hva hveq
  let τu : Q → T := J ∘ V
  have hτua : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τu := hJa.comp hVa
  have hτuq (x : X) : τu (q x) = ρ (u x) := by
    change J (V (q x)) = ρ (u x)
    rw [hVq, hJρ]
    simp only [v, inv_inv, ρ]
  have hτuL : IsLocalHomeomorph τu ↔ IsLocalHomeomorph u := by
    constructor
    · intro h
      have hV : IsLocalHomeomorph V := h.of_comp J.isLocalHomeomorph hVa.continuous
      have hv : IsLocalHomeomorph v := hVL.mp hV
      exact hv.of_comp (Homeomorph.inv ℂˣ).isLocalHomeomorph hua.continuous
    · intro h
      have hv : IsLocalHomeomorph v := (Homeomorph.inv ℂˣ).isLocalHomeomorph.comp h
      exact J.isLocalHomeomorph.comp (hVL.mpr hv)
  have hproper (F : Q → T) (hF : Continuous F) : IsProperMap F ↔ CompactSpace Q := by
    constructor
    · intro h
      exact ⟨by simpa only [preimage_univ] using h.isCompact_preimage isCompact_univ⟩
    · intro h
      letI : CompactSpace Q := h
      exact hF.isProperMap
  have hEu : ∃ e : X ≃ₜ {v : Q × ℂˣ // J (τu v.1) = ρ v.2},
      ∀ x, (e x).val = (q x, (u x)⁻¹) := by
    have hJτ : (J ∘ τu) = V := funext (fun y => hJi (V y))
    change ∃ e : X ≃ₜ {w : Q × ℂˣ // (J ∘ τu) w.1 = ρ w.2},
      ∀ x, (e x).val = (q x, v x)
    rw [hJτ]
    exact hEv
  refine ⟨hρ, hT2, hcompact, hconnected, hcount, hQman, hTman,
    J, τs, τu, hJi, hJa, hJρ, hτsa, hτua, (fun x => ⟨hτsq x, hτuq x⟩),
    hτsL, hτuL, hproper τs hτsa.continuous, hproper τu hτua.continuous,
    hEs, hEu, ?_, ?_⟩
  · intro R r hr hR y
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [hr, hτsq, hτuq, hτsq, hτuq, (hR x).1, (hR x).2]
    exact ⟨rfl, rfl⟩
  · intro f g hfg
    constructor
    · funext y
      obtain ⟨x, rfl⟩ := hq.surjective y
      exact (hfg x).1.trans (hτsq x).symm
    · funext y
      obtain ⟨x, rfl⟩ := hq.surjective y
      exact (hfg x).2.trans (hτuq x).symm

