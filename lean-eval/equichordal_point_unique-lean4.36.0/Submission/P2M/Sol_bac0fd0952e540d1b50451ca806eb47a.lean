import Submission.P2M.Context_50ec701a97a6449bb0cea4e4a856ac6a
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_no_constant_germ_iff_on_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                                      
                                                                          
                                                      

open Geometry.Equichordal Filter Set Topology
open scoped Manifold

theorem _root_.P2M_Sol_bac0fd0952e540d1b50451ca806eb47a.solution {M B : Type*}
    [TopologicalSpace M] [TopologicalSpace B] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [PreconnectedSpace B]
    (q : M → B) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (P : M → Fin 3 → ℂ) (s : M → CP2) (hs : Continuous s)
    (hsource : ∀ x (h : P x ≠ 0), s x = projectivizeVector 2 (P x) h)
    (hheight : ∀ x, ¬ ∀ᶠ y in 𝓝 x, P y 2 = 0)
    (F : ℂ × ℂ → ℂ) (hF : Continuous F) (G : (Fin 3 → ℂ) → ℂ)
    (d : ℕ)
    (hhom : ∀ v, v 2 ≠ 0 → G v = v 2 ^ d * F (v 0 / v 2, v 1 / v 2))
    (hG : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x => G (P x)))
    (b : B) (havoid : ∀ x, q x = b → ∃ p : ℂ × ℂ,
      s x = affineToCP2 p ∧ F p ≠ 0) :
    ∀ x, ¬ ∀ᶠ y in 𝓝 x, G (P y) = 0 := by
  apply (mdifferentiable_no_constant_germ_iff_on_fiber q hclosed hopen
    (fun x => G (P x)) hG b 0).mpr
  intro x hx hgerm
  obtain ⟨p, hsp, hp⟩ := havoid x hx
  obtain ⟨haff, hcoord, _⟩ := cartesian_projective_affine_chart 0
  have hU : IsOpen {p : ℂ × ℂ | F p ≠ 0} := isOpen_ne.preimage hF
  have hnb : ∀ᶠ y in 𝓝 x,
      s y ∈ affineToCP2 '' {p : ℂ × ℂ | F p ≠ 0} :=
    hs.continuousAt.eventually ((haff.isOpenMap _ hU).mem_nhds ⟨p, hp, hsp.symm⟩)
  apply hheight x
  filter_upwards [hgerm, hnb] with y hy hz
  by_contra h2
  have hP0 : P y ≠ 0 := fun h => h2 (congrFun h 2)
  obtain ⟨v, hv, heq⟩ := hz
  have hrat : (P y 0 / P y 2, P y 1 / P y 2) = v := by
    apply haff.injective
    exact (hcoord (P y) hP0 h2).symm.trans ((hsource y hP0).symm.trans heq.symm)
  have hnon : G (P y) ≠ 0 := by
    rw [hhom _ h2, hrat]
    exact mul_ne_zero (pow_ne_zero _ h2) hv
  exact hnon hy

