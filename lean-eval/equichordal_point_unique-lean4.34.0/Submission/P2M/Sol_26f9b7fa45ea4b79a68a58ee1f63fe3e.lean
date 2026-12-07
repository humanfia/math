import Submission.P2M.Context_cfc9b5b78839480dbfdef817e65a39ca
import Submission.Theorems.Thm_Geometry_Equichordal_continuous_finite_branch_selection
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_map_germ_dichotomy
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.Filter.Finite
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
                                                                           
                                                                       
                                                     
                                               
                                  
                                                      

open Geometry.Equichordal Topology Filter Set Function Metric
open scoped Manifold ContDiff

private theorem connectedPuncturedBall (a : ℂ) (r : ℝ) (hr : 0 < r) :
    IsConnected (ball a r ∩ ({a}ᶜ : Set ℂ)) := by
  let e := OpenPartialHomeomorph.univBall a r
  have he0 : e 0 = a := OpenPartialHomeomorph.univBall_apply_zero a r
  have hes (z : ℂ) : z ∈ e.source := by simp [e]
  have het : e.target = ball a r := OpenPartialHomeomorph.univBall_target a hr
  have heq : e '' ({0}ᶜ : Set ℂ) = ball a r ∩ {a}ᶜ := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨het ▸ e.map_source (hes z), ?_⟩
      intro he
      exact hz (e.injOn (hes z) (hes 0) (he.trans he0.symm))
    · rintro ⟨hw, hwa⟩
      have hwt : w ∈ e.target := het ▸ hw
      refine ⟨e.symm w, ?_, e.right_inv hwt⟩
      intro hz
      have hwa' : w = a := (e.right_inv hwt).symm.trans (hz ▸ he0)
      exact hwa hwa'
  rw [← heq]
  exact (isConnected_compl_singleton_of_one_lt_rank
    (by simp [Complex.rank_real_complex]) (0 : ℂ)).image e
    (OpenPartialHomeomorph.continuous_univBall a r).continuousOn

theorem _root_.P2M_Sol_26f9b7fa45ea4b79a68a58ee1f63fe3e.solution {I Y E : Type*} [Finite I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f : ℂ → Y) (g : I → ℂ → Y) (a : ℂ)
    (hg : ∀ i, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (g i) a)
    (hf : ∀ᶠ z in 𝓝[≠] a, ContinuousAt f z)
    (hmem : ∀ᶠ z in 𝓝[≠] a, ∃ i, f z = g i z) :
    ∃ i, f =ᶠ[𝓝[≠] a] g i ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (Function.update f a (g i a)) a := by
  classical
  have hgc : ∀ᶠ z in 𝓝[≠] a, ∀ i, ContinuousAt (g i) z := by
    apply eventually_all.mpr
    intro i
    have h := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hg i)
    exact (h.mono fun z hz => hz.continuousAt).filter_mono nhdsWithin_le_nhds
  have hsep : ∀ᶠ z in 𝓝[≠] a, ∀ i j,
      (g i =ᶠ[𝓝 a] g j) ↔ g i z = g j z := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : g i =ᶠ[𝓝 a] g j
    · filter_upwards [hij.filter_mono nhdsWithin_le_nhds] with z hz
      exact ⟨fun _ => hz, fun _ => hij⟩
    · have hne := (holomorphic_map_germ_dichotomy (g i) (g j) a (hg i) (hg j)).resolve_left hij
      filter_upwards [hne] with z hz
      exact ⟨fun h => (hij h).elim, fun h => (hz h).elim⟩
  obtain ⟨r, hr, hgood⟩ := Metric.mem_nhdsWithin_iff.mp
    (hf.and (hgc.and (hsep.and hmem)))
  let U : Set ℂ := ball a r ∩ {a}ᶜ
  have hUc : IsConnected U := connectedPuncturedBall a r hr
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hUc
  have hfc : Continuous (fun z : U => f z.val) :=
    continuous_iff_continuousAt.mpr (fun z =>
      (hgood z.property).1.comp continuous_subtype_val.continuousAt)
  have hg' (i : I) : Continuous (fun z : U => g i z.val) :=
    continuous_iff_continuousAt.mpr (fun z =>
      ((hgood z.property).2.1 i).comp continuous_subtype_val.continuousAt)
  have hsep' (i j : I) :
      (fun z : U => g i z.val) = (fun z : U => g j z.val) ∨
        ∀ z : U, g i z.val ≠ g j z.val := by
    by_cases hij : g i =ᶠ[𝓝 a] g j
    · exact Or.inl (funext fun z => ((hgood z.property).2.2.1 i j).mp hij)
    · exact Or.inr (fun z h => hij (((hgood z.property).2.2.1 i j).mpr h))
  obtain ⟨i, hi⟩ := continuous_finite_branch_selection
    (fun z : U => f z.val) (fun i (z : U) => g i z.val)
    hfc hg' hsep' (fun z => (hgood z.property).2.2.2)
  have hfi : f =ᶠ[𝓝[≠] a] g i := by
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨r, hr, fun z hz => ?_⟩
    exact congrFun hi (⟨z, hz⟩ : U)
  refine ⟨i, hfi, (hg i).congr_of_eventuallyEq ?_⟩
  change ∀ᶠ z in 𝓝[≠] a, f z = g i z at hfi
  rw [eventually_nhdsWithin_iff] at hfi
  filter_upwards [hfi] with z hz
  by_cases hza : z = a
  · subst z
    simp only [Function.update_self]
  · simpa only [Function.update_of_ne hza] using hz hza

