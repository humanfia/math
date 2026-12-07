import Submission.P2M.Context_b3d4479de67e48d6ab328fa9cdf71aaa
import Submission.Theorems.Thm_Geometry_Equichordal_continuous_open_map_precompact_component_proper
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_isOpenMap_and_discrete_fibers
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_ramificationLocus_closed_discrete
import Submission.Theorems.Thm_Geometry_Equichordal_proper_mdifferentiable_finite_branched_covering
import Submission.Theorems.Thm_Geometry_Equichordal_proper_mdifferentiable_weighted_fiber_degree
import Mathlib.Geometry.Manifold.ContMDiff.Basic
                                                                                        
                                                                                      
                                                                                          
                                                                                        
                                                                                     
                                                

open Geometry.Equichordal Topology TopologicalSpace Filter Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_56df505b95504d278132a97eea8a26d7.solution {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (f : X → ℂ) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x)
    (U : Opens ℂ) (hU : IsConnected (U : Set ℂ))
    (x : X) (hx : f x ∈ U)
    (hcompact : IsCompact (closure (connectedComponentIn (f ⁻¹' U) x))) :
    ∃ V : Opens X, (V : Set X) = connectedComponentIn (f ⁻¹' U) x ∧
      IsConnected (V : Set X) ∧
      ∃ g : V → U, (∀ y, (g y : ℂ) = f y) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g ∧
        IsProperMap g ∧ IsOpenMap g ∧ Surjective g ∧
        (∀ y, y ∈ ramificationLocus g ↔ y.val ∈ ramificationLocus f) ∧
        (ramificationLocus g).Finite ∧ (branchLocus g).Finite ∧
        IsCoveringMapOn g (branchLocus g)ᶜ ∧
        ∃ d : ℕ, 0 < d ∧
          (∀ y : U, (g ⁻¹' {y}).Finite ∧ curveFiberDegree g y = d) ∧
          (∀ y : U, (g ⁻¹' {y}).ncard ≤ d) ∧
          (∀ y : U, y ∈ branchLocus g ↔ (g ⁻¹' {y}).ncard < d) ∧
          ∀ y ∉ branchLocus g, (g ⁻¹' {y}).ncard = d := by
  classical
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hfd := hf.mdifferentiable (by simp)
  have hfo := (mdifferentiable_isOpenMap_and_discrete_fibers f hfd hn).1
  obtain ⟨V, hV, hVc, g, hgv, hgp, hgo, hgs⟩ :=
    continuous_open_map_precompact_component_proper f hf.continuous hfo U hU x hx hcompact
  have hxV : x ∈ V := by
    change x ∈ (V : Set X)
    rw [hV]
    exact mem_connectedComponentIn (show x ∈ f ⁻¹' U from hx)
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hU
  have hval := V.isOpenEmbedding'
  have hga : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g := by
    have hv : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Subtype.val ∘ g) := by
      convert hf.comp (contMDiff_subtype_val (U := V)) using 1
      exact funext hgv
    intro y
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff g univ y).mp (hv y)
  have hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y := by
    intro y hy
    apply hn y.val
    rw [← hval.map_nhds_eq y]
    change ∀ᶠ z in 𝓝 y, f z.val = f y.val
    filter_upwards [hy] with z hz
    exact (hgv z).symm.trans ((congrArg Subtype.val hz).trans (hgv y))
  have hram (y : V) : y ∈ ramificationLocus g ↔ y.val ∈ ramificationLocus f := by
    have hreg : (∃ W ∈ 𝓝 y, InjOn g W) ↔
        ∃ W ∈ 𝓝 y.val, InjOn f W := by
      constructor
      · rintro ⟨W, hW, hWi⟩
        refine ⟨Subtype.val '' W, ?_, ?_⟩
        · rw [← hval.map_nhds_eq y]
          exact image_mem_map hW
        · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          have hg : g a = g b := Subtype.ext ((hgv a).trans (hab.trans (hgv b).symm))
          exact congrArg Subtype.val (hWi ha hb hg)
      · rintro ⟨W, hW, hWi⟩
        refine ⟨Subtype.val ⁻¹' W, hval.continuous.continuousAt.preimage_mem_nhds hW, ?_⟩
        intro a ha b hb hab
        apply Subtype.ext
        exact hWi ha hb ((hgv a).symm.trans ((congrArg Subtype.val hab).trans (hgv b)))
    exact not_congr hreg
  obtain ⟨hRc, hRd⟩ := mdifferentiable_ramificationLocus_closed_discrete f hfd hn
  have hRF : (closure (V : Set X) ∩ ramificationLocus f).Finite := by
    have hc : IsCompact (closure (V : Set X)) := by simpa only [hV] using hcompact
    exact (hc.inter_right hRc).finite (hRd.mono inter_subset_right)
  have hRg : (ramificationLocus g).Finite := by
    apply (hRF.preimage Subtype.val_injective.injOn).subset
    intro y hy
    exact ⟨subset_closure y.property, (hram y).mp hy⟩
  have hBg : (branchLocus g).Finite := hRg.image g
  have hgd := hga.mdifferentiable (by simp)
  obtain ⟨d, hd, _, hdeg, hregular⟩ :=
    proper_mdifferentiable_weighted_fiber_degree g hgd hgp hgn
  obtain ⟨_, _, _, _, _, _, _, hcover, hdense, _, e, he, hgener, hbound, hbranch, _⟩ :=
    proper_mdifferentiable_finite_branched_covering g hgd hgp hgn
  have hde : d = e := by
    obtain ⟨z, hz⟩ := hdense.nonempty
    exact (hregular z hz).symm.trans (hgener z hz)
  subst e
  exact ⟨V, hV, hVc, g, hgv, hga, hgp, hgo, hgs, hram, hRg, hBg, hcover,
    d, hd, hdeg, hbound, hbranch, hregular⟩

