import Submission.P2M.Context_d56896df076b4f1e8c4d77f19d880c94
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.LocallyConstant.Basic
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_specified_quotient_ray_incidence
import Submission.Theorems.Thm_Geometry_Equichordal_reciprocal_action_quotient_covering
import Submission.Theorems.Thm_Geometry_Equichordal_reciprocal_scaling_quotient_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_invariant_analytic_function_descends
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_manifold_quotient_of_analytic_action
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_countable_reciprocal_incidence_exceptions
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_locallyConstant_of_bounded_reciprocal_and_countable_asymptotic_values
                                                                   
                                                
                                                      
                                                   
                                      
                                             
                                                                                               
                                                                            
                                                                                
                                                                             
                                                                                      
                                                                                                  
                                                                                                                          

open Geometry.Equichordal Filter Topology Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_34df4373b0a942dea3468c4eae3e2301.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type*} [TopologicalSpace X] [Nonempty X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [AddAction ℤ X]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hfiber : ∀ v : Fin 2 → ℂ, IsDiscrete {x | ∀ i, T.parameter (P x i) = v i})
    (J : CP2 → CP2) (hJ : ∀ w : ℂ × ℂ, J (affineToCP2 w) = affineToCP2 (-w))
    (hmatch : ∀ x, T.phase (P x 1) = J (T.phase (P x 0)))
    (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 0)))
    (hu : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 1)))
    (hact : ∀ n : ℤ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : X => n +ᵥ x))
    (hscale : ∀ (n : ℤ) x,
      T.parameter (P (n +ᵥ x) 0) = (D.B.μ : ℂ)^n * T.parameter (P x 0) ∧
      T.parameter (P (n +ᵥ x) 1) = (D.B.μ : ℂ)^(-n) * T.parameter (P x 1))
    (hbound : ∃ η : ℝ, 0 < η ∧ ∀ x, η ≤ ‖T.parameter (P x 0) * T.parameter (P x 1)‖) :
    IsLocallyConstant (fun x => T.parameter (P x 0) * T.parameter (P x 1)) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  let : ContinuousConstVAdd ℤ X := ⟨fun n => (hact n).continuous⟩
  let s : X → ℂ := fun x => T.parameter (P x 0)
  let u : X → ℂ := fun x => T.parameter (P x 1)
  obtain ⟨η, hη, hbound⟩ := hbound
  have hsu0 (x : X) : s x * u x ≠ 0 :=
    norm_pos_iff.mp (hη.trans_le (hbound x))
  have hs0 (x : X) : s x ≠ 0 := (mul_ne_zero_iff.mp (hsu0 x)).1
  have hu0 (x : X) : u x ≠ 0 := (mul_ne_zero_iff.mp (hsu0 x)).2
  have hsep (x : X) : min 1 η ≤ max ‖s x‖ ‖u x‖ := by
    by_contra hh
    have hm := lt_of_not_ge hh
    have hs1 : ‖s x‖ < 1 := (le_max_left _ _).trans_lt (hm.trans_le (min_le_left _ _))
    have huη : ‖u x‖ < η := (le_max_right _ _).trans_lt (hm.trans_le (min_le_right _ _))
    have hb : η ≤ ‖s x‖ * ‖u x‖ := by
      rw [← norm_mul]
      exact hbound x
    have hlt := mul_lt_mul_of_pos_right hs1 (norm_pos_iff.mpr (hu0 x))
    simp only [one_mul] at hlt
    exact (not_lt_of_ge hb) (hlt.trans huη)
  have hprod (n : ℤ) (x : X) : s (n +ᵥ x) * u (n +ᵥ x) = s x * u x := by
    change T.parameter (P (n +ᵥ x) 0) * T.parameter (P (n +ᵥ x) 1) = _
    rw [(hscale n x).1, (hscale n x).2, mul_mul_mul_comm, ← zpow_add₀
      (Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne'), add_neg_cancel, zpow_zero, one_mul]
  let Q := AddAction.orbitRel.Quotient ℤ X
  let q : X → Q := Quotient.mk (AddAction.orbitRel ℤ X)
  obtain ⟨hq, hQ2⟩ := reciprocal_action_quotient_covering s u hs.continuous D.B.μ
    (min 1 η) D.B.μ_mem.1 D.B.μ_mem.2 (lt_min zero_lt_one hη)
    (fun x => by simpa only [zpow_one] using (hscale (1 : ℤ) x).1)
    (fun x => by simpa only [zpow_neg_one] using (hscale (1 : ℤ) x).2) hsep
  let _ := hQ2
  let : SecondCountableTopology Q := hq.toIsQuotientMap.secondCountableTopology
    hq.isCoveringMap.isOpenMap
  let : ChartedSpace ℂ Q := hq.isCoveringMap.isLocalHomeomorph.chartedSpace hq.surjective
  obtain ⟨hQa, hqa, -⟩ := analytic_manifold_quotient_of_analytic_action q hq hact
  let _ := hQa
  let sU : X → ℂˣ := fun x => Units.mk0 (s x) (hs0 x)
  let uU : X → ℂˣ := fun x => Units.mk0 (u x) (hu0 x)
  have hsU : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω sU :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hs
  have huU : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω uU :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hu
  let : AddAction ℤ ℂˣ := complexScalingAction D.B.μ D.B.μ_mem.1.ne'
  let E := ComplexScalingQuotient D.B.μ D.B.μ_mem.1.ne'
  let ρ : ℂˣ → E := complexScalingProjection D.B.μ D.B.μ_mem.1.ne'
  obtain ⟨hρ, hE2, hEc, hEconn, hEcount, -, hEa,
    Jtor, τ, τu, -, -, -, hτ, -, -, -, -, -, -, ⟨e, he⟩, -⟩ :=
    reciprocal_scaling_quotient_coordinates q hq hact D.B.μ D.B.μ_mem.1 D.B.μ_mem.2
      sU uU hsU huU hscale
  let _ := hE2
  let _ := hEc
  let _ := hEcount
  let : ChartedSpace ℂ E := hρ.isCoveringMap.isLocalHomeomorph.chartedSpace hρ.surjective
  let _ := hEa
  obtain ⟨g, ⟨hg, hgp⟩, -⟩ := invariant_analytic_function_descends q hq hact
    (fun x => s x * u x) (hs.mul hu) hprod
  have hg0 (y : Q) : g y ≠ 0 := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [hgp]
    exact hsu0 x
  obtain ⟨r, A, hr, -, hA, hA0, hexcept⟩ :=
    boundaryFanData_countable_reciprocal_incidence_exceptions cfg D
  have hgconst : IsLocallyConstant g :=
    holomorphic_locallyConstant_of_bounded_reciprocal_and_countable_asymptotic_values
      g hg hg0 ⟨η⁻¹, by
        intro y
        obtain ⟨x, rfl⟩ := hq.surjective y
        rw [hgp, norm_inv]
        exact inv_anti₀ hη (hbound x)⟩ A hA (by
          intro F hF c hc hno
          by_cases hc0 : c = 0
          · simpa only [hc0] using hA0
          obtain ⟨N, a, U, V, -, ha, ha0, -, hunc⟩ :=
            rawBoundaryTrajectory_specified_quotient_ray_incidence cfg D T P hP hfiber
              J hJ hmatch hs0 q hqa.continuous τ hτ.continuous
              hρ.isCoveringMap.isLocalHomeomorph hρ.surjective e he
              g hg.continuous hgp F (Eventually.of_forall (fun _ => hF.continuousAt))
              c hc hno r hr
          exact hexcept N a U V c ha ha0.ne' hc0 (fun hh => hunc (hh.mono (fun z hz => hz.2))))
  simpa only [Function.comp_def, hgp] using hgconst.comp_continuous hqa.continuous

