import Submission.P2M.Context_7ed65190907c4a51a6cd30a7b17f48ab
import Submission.Theorems.Thm_Geometry_Equichordal_complex_scaling_quotient_geometry
import Submission.Theorems.Thm_Geometry_Equichordal_exists_unique_integer_rescaling_in_band
import Submission.Theorems.Thm_Geometry_Equichordal_pullback_localHomeomorph_normalized_filter_lift
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Instances.Nat
                                                                          
                                                                                
                                                                                        
                             
                                               
                                     

open Geometry.Equichordal Filter Topology Set Function Metric

theorem _root_.P2M_Sol_c331a6a9f1cd4389a833199bdd34f2e4.solution {X Q : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Q]
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (q : X → Q) (s u : X → ℂ) (hs0 : ∀ x, s x ≠ 0)
    (τ : Q → ComplexScalingQuotient μ hμ0.ne') (hτ : Continuous τ)
    (e : X ≃ₜ {v : Q × ℂˣ // τ v.1 = complexScalingProjection μ hμ0.ne' v.2})
    (he : ∀ x, (e x).val = (q x, Units.mk0 (s x) (hs0 x)))
    (g : Q → ℂ) (hprod : ∀ x, g (q x) = s x * u x)
    (F : ℝ → Q) (c : ℂ) (hc : Tendsto (g ∘ F) atTop (𝓝 c))
    (huncountable : ¬ {z | ClusterPt z (Filter.map (τ ∘ F) atTop)}.Countable)
    (R : ℝ) (hR : 0 < R) :
    ∃ K : Set ℂ, ¬ K.Countable ∧ IsCompact (closure K) ∧
      (∀ z ∈ closure K, μ * (R / 2) ≤ ‖z‖ ∧ ‖z‖ ≤ R / 2) ∧
      ∀ z ∈ K, ∃ (t : ℕ → ℝ) (L : ℕ → X),
        Tendsto t atTop atTop ∧
        (∀ᶠ n in atTop, q (L n) = F (t n)) ∧
        Tendsto (s ∘ L) atTop (𝓝 z) ∧
        Tendsto (u ∘ L) atTop (𝓝 (c / z)) := by
  classical
  let E := ComplexScalingQuotient μ hμ0.ne'
  let ρ : ℂˣ → E := complexScalingProjection μ hμ0.ne'
  let : AddAction ℤ ℂˣ := complexScalingAction μ hμ0.ne'
  obtain ⟨-, hρ, hE2, hEc, -, hρeq⟩ := complex_scaling_quotient_geometry μ hμ0 hμ1
  let _ := hE2
  let _ := hEc
  let : SecondCountableTopology ℂˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let : SecondCountableTopology E := hρ.toIsQuotientMap.secondCountableTopology
    hρ.isCoveringMap.isOpenMap
  let C : Set E := {z | ClusterPt z (Filter.map (τ ∘ F) atTop)}
  let A : Set ℂˣ := {z | μ * (R / 2) ≤ ‖(z : ℂ)‖ ∧
    ‖(z : ℂ)‖ ≤ R / 2 ∧ ρ z ∈ C}
  have hcover : C ⊆ ρ '' A := by
    intro y hy
    obtain ⟨v, hv⟩ := hρ.surjective y
    obtain ⟨n, hn, -⟩ := exists_unique_integer_rescaling_in_band μ ‖(v : ℂ)‖
      (μ * (R / 2)) hμ0 hμ1 (norm_pos_iff.mpr (Units.ne_zero v)) (by positivity)
    let w : ℂˣ := (Units.mk0 (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ0.ne')) ^ n * v
    have hw : (w : ℂ) = (μ : ℂ)^n * (v : ℂ) := by simp [w]
    have hwn : ‖(w : ℂ)‖ = μ^n * ‖(v : ℂ)‖ := by
      rw [hw, norm_mul, norm_zpow]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ0]
    have hwy : ρ w = y := (hρeq v w).mpr ⟨n, hw⟩ |>.symm.trans hv
    refine ⟨w, ⟨by rw [hwn]; exact hn.1, ?_, by rw [hwy]; exact hy⟩, hwy⟩
    rw [hwn]
    have hdiv : μ * (R / 2) / μ = R / 2 := mul_div_cancel_left₀ _ hμ0.ne'
    exact hn.2.le.trans_eq hdiv
  have hA : ¬ A.Countable := fun h => huncountable ((h.image ρ).mono hcover)
  let K : Set ℂ := (fun z : ℂˣ => (z : ℂ)) '' A
  have hK : ¬ K.Countable := fun h => hA
    (countable_of_injective_of_countable_image Units.val_injective.injOn h)
  let B : Set ℂ := {z | μ * (R / 2) ≤ ‖z‖ ∧ ‖z‖ ≤ R / 2}
  have hBc : IsClosed B := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hKB : K ⊆ B := by rintro _ ⟨z, hz, rfl⟩; exact ⟨hz.1, hz.2.1⟩
  have hcl : closure K ⊆ B := closure_minimal hKB hBc
  have hBK : IsCompact B := (isCompact_closedBall (0 : ℂ) (R / 2)).of_isClosed_subset hBc
    (fun z hz => by simpa only [mem_closedBall, dist_zero_right] using hz.2)
  refine ⟨K, hK, hBK.of_isClosed_subset isClosed_closure hcl, hcl, ?_⟩
  rintro z ⟨w, hw, rfl⟩
  obtain ⟨t, htτ, ht⟩ := MapClusterPt.exists_seq_tendsto hw.2.2
  obtain ⟨L, hL, hsL⟩ := pullback_localHomeomorph_normalized_filter_lift
    q (fun x => Units.mk0 (s x) (hs0 x)) τ ρ hτ hρ.isCoveringMap.isLocalHomeomorph
    e he (F ∘ t) atTop (Eventually.of_forall (fun _ => continuous_of_discreteTopology.continuousAt))
    w htτ
  have hs : Tendsto (s ∘ L) atTop (𝓝 (w : ℂ)) :=
    (Units.continuous_val.tendsto w).comp hsL
  refine ⟨t, L, ht, hL.mono (fun _ h => h.2), hs, ?_⟩
  apply ((hc.comp ht).div hs (Units.ne_zero w)).congr'
  filter_upwards [hL] with n hn
  change ContinuousAt L n ∧ q (L n) = F (t n) at hn
  change g (F (t n)) / s (L n) = u (L n)
  rw [← hn.2, hprod, mul_div_cancel_left₀ _ (hs0 _)]

