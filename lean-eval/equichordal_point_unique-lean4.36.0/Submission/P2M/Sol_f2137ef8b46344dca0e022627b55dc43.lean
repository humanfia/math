import Submission.P2M.Context_4ff3a89611174b53ad904ba265d143a1
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.DiscreteSubset
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_open_product_fiber_band_noncompact
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_product_band_compact_of_finite_scalar_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_isOpenMap_and_discrete_fibers
                                                                   
                                                                      
                                                
                                                      
                                             
                                      
                                                                                                 
                                                                                                          
                                                                                      

open Geometry.Equichordal Set Topology Filter Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_f2137ef8b46344dca0e022627b55dc43.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (fun x => T.phase (P x 0)))
    (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 0)))
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (P y 0) = T.parameter (P x 0))
    (hprod : IsLocallyConstant (fun x => T.parameter (P x 0) * T.parameter (P x 1)))
    (S : X ≃ₜ X) (hshift : ∀ x, P (S x) 0 = T.shift (P x 0))
    (hinv : ∀ x, T.parameter (P (S x) 0) * T.parameter (P (S x) 1) =
      T.parameter (P x 0) * T.parameter (P x 1))
    (J : CP2 → CP2)
    (hJ : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v))
    (hmatch : ∀ x, T.phase (P x 0) = J (T.phase (P x 1)))
    (A z : ℂ) (hA : A ≠ 0) (hz : z ≠ 0)
    (hmem : A ∈ range (fun x => T.parameter (P x 0) * T.parameter (P x 1))) :
    {x | T.parameter (P x 0) * T.parameter (P x 1) = A ∧
      T.parameter (P x 0) = z}.Infinite ∧
      ∃ x : ℕ → X, Injective x ∧
        (∀ n, T.parameter (P (x n) 0) = z ∧ T.parameter (P (x n) 1) = A / z) ∧
        Tendsto x atTop (cocompact X) ∧
        Tendsto (P ∘ x) atTop (cocompact (Fin 2 →
          DirectLimit (BoundaryAnchoredHistory D) T.transition)) := by
  classical
  let F : Set X := {x | T.parameter (P x 0) * T.parameter (P x 1) = A ∧
    T.parameter (P x 0) = z}
  have hF : F.Infinite := by
    intro hfinite
    have hcompact := rawBoundaryTrajectory_product_band_compact_of_finite_scalar_fiber
      cfg D T P hP hs hn hprod A z hz hfinite 1 (1 / D.B.μ) (by norm_num)
    exact rawBoundaryTrajectory_open_product_fiber_band_noncompact cfg D T
      (fun x => P x 0) (fun x => P x 1)
      ((continuous_apply 0).comp hP.continuous)
      ((continuous_apply 1).comp hP.continuous) hphase hs hn S hshift hinv J hJ hmatch
      A hA hmem (hprod.isOpen_fiber A) 1 (by norm_num) hcompact
  refine ⟨hF, ?_⟩
  have hFc : IsClosed F := (hprod.isClosed_fiber A).inter
    (isClosed_eq hs.continuous continuous_const)
  have hFd : IsDiscrete F :=
    ((mdifferentiable_isOpenMap_and_discrete_fibers
      (fun x => T.parameter (P x 0)) (hs.mdifferentiable (by simp)) hn).2 z).mono
      (fun x hx => hx.2)
  let e : ℕ ↪ F := hF.natEmbedding F
  let x : ℕ → X := fun n => (e n).val
  have hx : Tendsto x atTop (cocompact X) :=
    (hFc.tendsto_coe_cofinite_of_isDiscrete hFd).comp
      (e.injective.tendsto_cofinite.mono_left atTop_le_cofinite)
  have hPc : Tendsto P (cocompact X)
      (cocompact (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition)) := by
    apply hasBasis_cocompact.tendsto_right_iff.mpr
    intro K hK
    exact (hP.isCompact_preimage hK).compl_mem_cocompact
  refine ⟨x, Subtype.val_injective.comp e.injective, ?_, hx, hPc.comp hx⟩
  intro n
  have he := (e n).property
  refine ⟨he.2, ?_⟩
  apply (eq_div_iff hz).mpr
  simpa only [← he.2, mul_comm] using he.1

