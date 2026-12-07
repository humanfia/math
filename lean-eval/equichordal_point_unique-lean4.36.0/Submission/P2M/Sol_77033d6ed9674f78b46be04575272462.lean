import Submission.P2M.Context_8fd5019d30674176921c27b867da137f
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_manifold_quotient_of_analytic_action
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic
                                                                                      
                                                
                     

open Geometry.Equichordal Topology Filter Set ChartedSpace IsManifold
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_77033d6ed9674f78b46be04575272462.solution {M Q N G : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [AddGroup G] [AddAction G M]
    (f : M → Q) (hf : IsAddQuotientCoveringMap f G)
    (hact : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : M => g +ᵥ x))
    (F : M → N) (hF : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F)
    (hFinv : ∀ (g : G) (x : M), F (g +ᵥ x) = F x) :
    letI : ChartedSpace ℂ Q :=
      hf.isCoveringMap.isLocalHomeomorph.chartedSpace hf.surjective
    ∃! H : Q → N, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H ∧
      ∀ x, H (f x) = F x := by
  classical
  letI : ChartedSpace ℂ Q :=
    hf.isCoveringMap.isLocalHomeomorph.chartedSpace hf.surjective
  obtain ⟨hQ, _, hinv⟩ := analytic_manifold_quotient_of_analytic_action f hf hact
  haveI : IsManifold 𝓘(ℂ, ℂ) ω Q := hQ
  let l : Q → M := hf.surjective.hasRightInverse.choose
  have hl : Function.RightInverse l f := hf.surjective.hasRightInverse.choose_spec
  let H : Q → N := fun y => F (l y)
  have hval (x : M) : H (f x) = F x := by
    obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.mp (hl (f x))
    change g +ᵥ x = l (f x) at hg
    change F (l (f x)) = F x
    rw [← hg, hFinv]
  have hH : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H := by
    intro y
    let e := hf.isCoveringMap.isLocalHomeomorph.localInverseAt (l y)
    have he : (e.symm : M → Q) = f :=
      hf.isCoveringMap.isLocalHomeomorph.localInverseAt_symm (l y)
    have hy : y ∈ e.source := by
      simpa only [hl y] using
        hf.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := l y)
    have hes : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e y :=
      (hinv e he).contMDiffAt (e.open_source.mem_nhds hy)
    apply ((hF (e y)).comp y hes).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    have hleft : f (e z) = z := by simpa only [he] using e.left_inv hz
    change H z = F (e z)
    calc
      H z = H (f (e z)) := congrArg H hleft.symm
      _ = F (e z) := hval _
  refine ⟨H, ⟨hH, hval⟩, ?_⟩
  intro H' hH'
  funext y
  obtain ⟨x, rfl⟩ := hf.surjective y
  exact (hH'.2 x).trans (hval x).symm

