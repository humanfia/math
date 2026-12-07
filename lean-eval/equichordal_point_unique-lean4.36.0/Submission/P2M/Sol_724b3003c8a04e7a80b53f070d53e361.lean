import Submission.P2M.Context_7382f19405044f99ab064a6ddddef845
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_product_precompact_iff
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_precompact_component_finite_branched_covering
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic
                                                                                            
                                                                                                  
                                             
                     

open Geometry.Equichordal Set Filter Topology Metric Function TopologicalSpace
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_724b3003c8a04e7a80b53f070d53e361.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 0)))
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (P y 0) = T.parameter (P x 0))
    (hprod : IsLocallyConstant (fun x => T.parameter (P x 0) * T.parameter (P x 1)))
    (U : Opens ℂ) (hU : IsConnected (U : Set ℂ))
    (a B : ℝ) (ha : 0 < a) (hUa : ∀ z ∈ U, a ≤ ‖z‖)
    (hUB : ∀ z ∈ U, ‖z‖ ≤ B)
    (x : X) (hx : T.parameter (P x 0) ∈ U) :
    ∃ V : Opens X,
      (V : Set X) = connectedComponentIn ((fun x => T.parameter (P x 0)) ⁻¹' U) x ∧
      IsConnected (V : Set X) ∧ IsCompact (closure (V : Set X)) ∧
      (∀ y : V, T.parameter (P y.val 0) * T.parameter (P y.val 1) =
        T.parameter (P x 0) * T.parameter (P x 1)) ∧
      ∃ q : V → U, (∀ y, (q y).val = T.parameter (P y.val 0)) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧ IsProperMap q ∧ IsOpenMap q ∧
        Surjective q ∧ ∀ z : U, (q ⁻¹' {z}).Finite := by
  let s : X → ℂ := fun y => T.parameter (P y 0)
  let u : X → ℂ := fun y => T.parameter (P y 1)
  let C : Set X := connectedComponentIn (s ⁻¹' U) x
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCc (y : X) (hy : y ∈ C) : s y * u y = s x * u x :=
    hprod.apply_eq_of_isPreconnected hC hy hxC
  have hcompact : IsCompact (closure C) := by
    apply (rawBoundaryTrajectory_proper_product_precompact_iff cfg D T P hP C hC).mpr
    intro i
    apply (isBounded_iff_forall_norm_le).mpr
    fin_cases i
    · refine ⟨B, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      exact hUB _ (connectedComponentIn_subset (s ⁻¹' U) x hy)
    · refine ⟨‖s x * u x‖ / a, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      change ‖u y‖ ≤ ‖s x * u x‖ / a
      apply (le_div_iff₀ ha).mpr
      have hnorm := congrArg norm (hCc y hy)
      rw [norm_mul] at hnorm
      calc
        ‖u y‖ * a ≤ ‖u y‖ * ‖s y‖ :=
          mul_le_mul_of_nonneg_left (hUa _ (connectedComponentIn_subset (s ⁻¹' U) x hy)) (norm_nonneg _)
        _ = ‖s x * u x‖ := by rw [mul_comm]; exact hnorm
  obtain ⟨V, hV, hVc, q, hq, hqa, hqp, hqo, hqs, -, -, -, -, d, hd, hdf, -⟩ :=
    holomorphic_precompact_component_finite_branched_covering s hs hn U hU x hx hcompact
  refine ⟨V, hV, hVc, hV.symm ▸ hcompact, ?_, q, hq, hqa, hqp, hqo, hqs, ?_⟩
  · intro y
    apply hCc y.val
    change y.val ∈ connectedComponentIn (s ⁻¹' U) x
    rw [← hV]
    exact y.property
  · intro z
    exact (hdf z).1

