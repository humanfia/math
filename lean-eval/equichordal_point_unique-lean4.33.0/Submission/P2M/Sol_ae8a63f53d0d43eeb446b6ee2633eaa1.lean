import Submission.P2M.Context_e338e0d7bc7840fb8f8916e057982f62
import Submission.Theorems.Thm_Geometry_Equichordal_pullback_localHomeomorph_normalized_filter_lift
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_product_ray_limit
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.GroupWithZero
                                                                                        
                                                                                       
                                     
                                             

open Geometry.Equichordal Filter Topology Set Function

theorem _root_.P2M_Sol_ae8a63f53d0d43eeb446b6ee2633eaa1.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X Q E : Type*} [TopologicalSpace X] [T3Space X] [Nonempty X]
    [TopologicalSpace Q] [T2Space Q] [TopologicalSpace E] [T2Space E]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hfiber : ∀ v : Fin 2 → ℂ, IsDiscrete {x | ∀ i, T.parameter (P x i) = v i})
    (hs0 : ∀ x, T.parameter (P x 0) ≠ 0)
    (q : X → Q) (hq : Continuous q)
    (τ : Q → E) (hτ : Continuous τ)
    (ρ : ℂˣ → E) (hρ : IsLocalHomeomorph ρ)
    (e : X ≃ₜ {v : Q × ℂˣ // τ v.1 = ρ v.2})
    (he : ∀ x, (e x).val = (q x, Units.mk0 (T.parameter (P x 0)) (hs0 x)))
    (g : Q → ℂ) (hg : Continuous g)
    (hprod : ∀ x, g (q x) = T.parameter (P x 0) * T.parameter (P x 1))
    (F : ℝ → Q) (hF : ∀ᶠ t in atTop, ContinuousAt F t)
    (z : ℂˣ) (c : ℂ)
    (hτlim : Tendsto (τ ∘ F) atTop (𝓝 (ρ z)))
    (hglim : Tendsto (g ∘ F) atTop (𝓝 c)) :
    ∃! y : Q, τ y = ρ z ∧ g y = c ∧ Tendsto F atTop (𝓝 y) := by
  obtain ⟨L, hL, hsL⟩ := pullback_localHomeomorph_normalized_filter_lift
    q (fun x => Units.mk0 (T.parameter (P x 0)) (hs0 x)) τ ρ hτ hρ e he
    F atTop hF z hτlim
  have hs : Tendsto (fun t => T.parameter (P (L t) 0)) atTop (𝓝 (z : ℂ)) := by
    exact (Units.continuous_val.tendsto z).comp hsL
  have hu : Tendsto (fun t => T.parameter (P (L t) 1)) atTop
      (𝓝 (c / (z : ℂ))) := by
    apply (hglim.div hs (Units.ne_zero z)).congr'
    filter_upwards [hL] with t ht
    change g (F t) / T.parameter (P (L t) 0) = T.parameter (P (L t) 1)
    rw [← ht.2, hprod, mul_div_cancel_left₀ _ (hs0 _)]
  let v : Fin 2 → ℂ := ![(z : ℂ), c / (z : ℂ)]
  obtain ⟨x, hx, -⟩ := rawBoundaryTrajectory_proper_product_ray_limit cfg D T
    P hP L (hL.mono (fun _ h => h.1)) v (hfiber v) (by
      intro i
      fin_cases i
      · exact hs
      · exact hu)
  have hlim : Tendsto F atTop (𝓝 (q x)) :=
    ((hq.tendsto x).comp hx.2).congr' (hL.mono (fun _ h => h.2))
  refine ⟨q x, ⟨tendsto_nhds_unique ((hτ.tendsto _).comp hlim) hτlim,
    tendsto_nhds_unique ((hg.tendsto _).comp hlim) hglim, hlim⟩, ?_⟩
  intro y hy
  exact tendsto_nhds_unique hy.2.2 hlim

