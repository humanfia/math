import Submission.P2M.Context_d4fbcadd6903403198494e7bdbff87d0
import Submission.Theorems.Thm_Geometry_Equichordal_map_nhds_eq_of_continuous_locally_injective_real
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic
                                                                                         
                                                        
                                     
                     

open Topology Filter Set Function
open Geometry.Equichordal

theorem _root_.P2M_Sol_070a5c0775c641c1940c5713852369e5.solution {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph ℝ X) (φ : ℝ → X)
    (hφ : Continuous φ) (hinj : Injective φ) (t : ℝ)
    (ht : φ t ∈ e.target) :
    Filter.map φ (𝓝 t) = 𝓝 (φ t) := by
  let V := φ ⁻¹' e.target
  have hV : V ∈ 𝓝 t := hφ.continuousAt.eventually (e.open_target.mem_nhds ht)
  obtain ⟨a, b, ⟨hat, htb⟩, hI, hIV⟩ := exists_Icc_mem_subset_of_mem_nhds hV
  have hab : a ≤ b := hat.trans htb
  let ψ : ℝ → ℝ := e.symm ∘ φ
  have hψ : ContinuousOn ψ (Icc a b) :=
    e.symm.continuousOn.comp hφ.continuousOn hIV
  let ψext : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict ψ)
  have hext : Continuous ψext := hψ.domRestrict.Icc_extend'
  have hext_eq (s : ℝ) (hs : s ∈ Icc a b) : ψext s = ψ s := by
    simp only [ψext, IccExtend, Function.comp_apply, projIcc_of_mem hab hs]
    rfl
  have hψinj : InjOn ψext (Icc a b) := by
    intro s hs u hu heq
    rw [hext_eq s hs, hext_eq u hu] at heq
    exact hinj (e.symm.injOn (hIV hs) (hIV hu) heq)
  have hψmap : Filter.map ψ (𝓝 t) = 𝓝 (ψ t) := by
    have heq : ψext =ᶠ[𝓝 t] ψ := by
      filter_upwards [hI] with s hs
      exact hext_eq s hs
    rw [← Filter.map_congr heq, ← heq.self_of_nhds]
    exact map_nhds_eq_of_continuous_locally_injective_real hext ⟨Icc a b, hI, hψinj⟩
  have heq : e ∘ ψ =ᶠ[𝓝 t] φ := by
    filter_upwards [hV] with s hs
    exact e.right_inv hs
  rw [← Filter.map_congr heq, ← Filter.map_map, hψmap]
  change Filter.map e (𝓝 (e.symm (φ t))) = 𝓝 (φ t)
  rw [e.map_nhds_eq (e.map_target ht), e.right_inv ht]

