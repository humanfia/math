import Submission.P2M.Context_cd4eac6fd7484e1a8af28132a527c80a
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts
import Submission.Definitions.Def_Geometry_Equichordal_ComplexScaling
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_pullback_quotient_ray_limit
import Submission.Theorems.Thm_Geometry_Equichordal_scaling_quotient_uncountable_cluster_sequences
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_matched_sequence_uniform_endpoint_histories
import Submission.Theorems.Thm_Geometry_Equichordal_countable_cluster_set_limit
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_uncountable_endpoint_limit_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_fanCharacteristicSet_semigroup
                                                              
                                                               
                                                          
                                                                   
                                          
                                      
                                               
                     
                                                                                          
                                                                                       
                                                                                                          
                                                                    
                                                                                         
                                                                       

open Geometry.Equichordal Filter Topology Set Function

theorem _root_.P2M_Sol_6481c761a99246029d73384a97f2d104.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X Q : Type*} [TopologicalSpace X] [T3Space X] [Nonempty X]
    [TopologicalSpace Q] [T2Space Q]
    [T2Space (ComplexScalingQuotient D.B.μ D.B.μ_mem.1.ne')]
    [CompactSpace (ComplexScalingQuotient D.B.μ D.B.μ_mem.1.ne')]
    [SecondCountableTopology (ComplexScalingQuotient D.B.μ D.B.μ_mem.1.ne')]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hfiber : ∀ v : Fin 2 → ℂ, IsDiscrete {x | ∀ i, T.parameter (P x i) = v i})
    (J : CP2 → CP2) (hJ : ∀ w : ℂ × ℂ, J (affineToCP2 w) = affineToCP2 (-w))
    (hmatch : ∀ x, T.phase (P x 1) = J (T.phase (P x 0)))
    (hs0 : ∀ x, T.parameter (P x 0) ≠ 0)
    (q : X → Q) (hq : Continuous q)
    (τ : Q → ComplexScalingQuotient D.B.μ D.B.μ_mem.1.ne') (hτ : Continuous τ)
    (hρ : IsLocalHomeomorph (complexScalingProjection D.B.μ D.B.μ_mem.1.ne'))
    (hρsurj : Surjective (complexScalingProjection D.B.μ D.B.μ_mem.1.ne'))
    (e : X ≃ₜ {v : Q × ℂˣ // τ v.1 = complexScalingProjection D.B.μ D.B.μ_mem.1.ne' v.2})
    (he : ∀ x, (e x).val = (q x, Units.mk0 (T.parameter (P x 0)) (hs0 x)))
    (g : Q → ℂ) (hg : Continuous g)
    (hprod : ∀ x, g (q x) = T.parameter (P x 0) * T.parameter (P x 1))
    (F : ℝ → Q) (hF : ∀ᶠ t in atTop, ContinuousAt F t)
    (c : ℂ) (hc : Tendsto (g ∘ F) atTop (𝓝 c))
    (hno : ∀ y : Q, ¬ Tendsto F atTop (𝓝 y)) :
    ∀ R : ℝ, 0 < R → ∃ (N : ℕ) (a : ℝ) (U V : List Bool),
      0 < N ∧ a ∈ fanCharacteristicSet cfg.b ∧ 0 < a ∧ a ≤ 1 ∧
      ¬ {z : ℂ | z ≠ 0 ∧ ‖z‖ < R ∧
        ‖(D.B.μ : ℂ)^N * (a : ℂ) * c / z‖ < R ∧
        ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
          H.val 0 = affineToCP2 (-boundaryFanPhase D U z) ∧
          H.val (Fin.last N) = affineToCP2
            (boundaryFanPhase D V ((D.B.μ : ℂ)^N * (a : ℂ) * c / z))}.Countable := by
  classical
  let E := ComplexScalingQuotient D.B.μ D.B.μ_mem.1.ne'
  have hunc : ¬ {z : E | ClusterPt z (Filter.map (τ ∘ F) atTop)}.Countable := by
    intro hcount
    have hconnected : ∀ U ∈ Filter.map (τ ∘ F) atTop,
        ∃ V ∈ Filter.map (τ ∘ F) atTop, V ⊆ U ∧ IsPreconnected V := by
      intro U hU
      obtain ⟨a, -, ha⟩ := (atTop_basis (α := ℝ)).mem_iff.mp (inter_mem hU hF)
      refine ⟨(τ ∘ F) '' Ici a, image_mem_map (Ici_mem_atTop a), ?_,
        isPreconnected_Ici.image (τ ∘ F) ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact (ha ht).1
      · intro t ht
        exact (hτ.continuousAt.comp (ha ht).2).continuousWithinAt
    obtain ⟨z, hz, -⟩ := countable_cluster_set_limit _ hconnected hcount
    obtain ⟨w, rfl⟩ := hρsurj z
    obtain ⟨y, hy, -⟩ := rawBoundaryTrajectory_pullback_quotient_ray_limit cfg D T
      P hP hfiber hs0 q hq τ hτ _ hρ e he g hg hprod F hF w c hz hc
    exact hno y hy.2.2
  intro R hR
  obtain ⟨d, hd, hdR, -, hlim⟩ := boundaryFanData_uncountable_endpoint_limit_fiber cfg D R hR
  obtain ⟨r, hr, hrd, -, hraw⟩ :=
    rawBoundaryTrajectory_matched_sequence_uniform_endpoint_histories cfg D T J hJ d hd
  obtain ⟨N, hN, hseq⟩ := hraw (D.B.μ * (r / 2))
    (mul_pos D.B.μ_mem.1 (half_pos hr)) c
  obtain ⟨K, hK, -, hKnorm, hKseq⟩ :=
    scaling_quotient_uncountable_cluster_sequences D.B.μ D.B.μ_mem.1 D.B.μ_mem.2
      q (fun x => T.parameter (P x 0)) (fun x => T.parameter (P x 1)) hs0
      τ hτ e he g hprod F c hc hunc r hr
  choose ts ls hts hls hsls huls using (fun z : K => hKseq z.val z.property)
  have hhistseq (z : K) :=
    hseq (fun n => P (ls z n) 0) (fun n => P (ls z n) 1) z.val
      (hKnorm z.val (subset_closure z.property)).1
      (hKnorm z.val (subset_closure z.property)).2 (hsls z) (huls z)
      (fun n => hmatch (ls z n))
  choose ks us vs ps hps hplim hhist using hhistseq
  have hI : ¬ (univ : Set K).Countable := by
    intro hh
    exact hK (countable_coe_iff.mp (countable_univ_iff.mp hh))
  obtain ⟨U, V, cu, cv, hcu, hcv, hcu0, hcu1, hcv0, hcv1, hZ⟩ :=
    hlim (univ : Set K) hI N us vs ps
      (fun z : K => (z.val, (D.B.μ : ℂ)^N * c / z.val))
      (fun z _ n => ⟨(hhist z n).2.2.1.le.trans hrd.le,
        (hhist z n).2.2.2.1.le.trans hrd.le⟩)
      (fun z _ => hplim z)
      (by
        intro z _ n
        obtain ⟨H, hH0, hHN, -⟩ := (hhist z n).2.2.2.2.2.2
        exact ⟨H, hH0, hHN⟩)
  have hcuC : (cu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcu0.ne'
  have hprodchar : cu * cv ∈ fanCharacteristicSet cfg.b :=
    (fanCharacteristicSet_semigroup cfg.b cfg.b_pos cfg.b_lt_half).2.2.1 cu hcu cv hcv
  refine ⟨N, cu * cv, U, V, hN, hprodchar, mul_pos hcu0 hcv0,
    (mul_le_mul hcu1 hcv1 hcv0.le (by norm_num)).trans_eq (one_mul 1), ?_⟩
  intro hcount
  apply hZ
  apply Set.MapsTo.countable_of_injOn (f := fun z : K => (cu : ℂ) * z.val) ?_ ?_ hcount
  · rintro z ⟨-, H, hH0, hHN⟩
    have hz0 : z.val ≠ 0 := norm_pos_iff.mp
      ((mul_pos D.B.μ_mem.1 (half_pos hr)).trans_le
        (hKnorm z.val (subset_closure z.property)).1)
    have heq : (D.B.μ : ℂ)^N * ((cu * cv : ℝ) : ℂ) * c / ((cu : ℂ) * z.val) =
        (cv : ℂ) * ((D.B.μ : ℂ)^N * c / z.val) := by
      push_cast
      field_simp [hz0, hcuC]
    have hzbound : ‖z.val‖ < R :=
      (hKnorm z.val (subset_closure z.property)).2.trans_lt
        ((half_lt_self hr).trans (hrd.trans hdR))
    have hvbound : ‖(D.B.μ : ℂ)^N * c / z.val‖ ≤ r :=
      le_of_tendsto (tendsto_norm.comp ((continuous_snd.tendsto _).comp (hplim z)))
        (Eventually.of_forall (fun n => (hhist z n).2.2.2.1.le))
    refine ⟨mul_ne_zero hcuC hz0, ?_, ?_, H, hH0, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcu0]
      exact (mul_le_mul_of_nonneg_right hcu1 (norm_nonneg z.val)).trans_lt
        (by simpa only [one_mul] using hzbound)
    · rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcv0]
      exact ((mul_le_mul_of_nonneg_right hcv1 (norm_nonneg _)).trans
        (by simpa only [one_mul] using hvbound)).trans_lt (hrd.trans hdR)
    · rw [heq]
      exact hHN
  · intro z hz w hw heq
    exact Subtype.ext (mul_left_cancel₀ hcuC heq)

