import Submission.P2M.Context_1094b4c458384c9ba03737265404daa6
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Mathlib.Analysis.Analytic.Order
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.DenseEmbedding
                                                                                      
                                                                                  
                                                                            
                                      
                                                      
                                                
                                      

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

set_option maxHeartbeats 600000

theorem _root_.P2M_Sol_fb6ce909f43b42f78a892d16f8b56be4.solution {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] (n : ℕ) (H : M → Fin (n + 1) → ℂ)
    (hH : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω H)
    (hn : ∀ a, ¬ ∀ᶠ x in 𝓝 a, H x = 0) :
    ∃ C : ChartedSpace (Fin n → ℂ) (CP n), letI := C;
      IsManifold 𝓘(ℂ, Fin n → ℂ) ω (CP n) ∧ ∃ p : M → CP n,
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) ω p ∧
        HasLocalHolomorphicProjectiveLifts n p ∧
        (∀ x (hx : H x ≠ 0), p x = projectivizeVector n (H x) hx) ∧
        ∀ q : M → CP n, Continuous q →
          (∀ x (hx : H x ≠ 0), q x = projectivizeVector n (H x) hx) → q = p := by
  classical
  letI : T2Space (CP n) := (complexProjective_compact_hausdorff n).2.1
  have hv₀ : (fun _ : Fin (n + 1) => (1 : ℂ)) ≠ 0 := by
    intro h
    have hh := congrFun h 0
    simpa using hh
  let p₀ := projectivizeVector n (fun _ : Fin (n + 1) => (1 : ℂ)) hv₀
  let pr : (Fin (n + 1) → ℂ) → CP n :=
    fun v => if hv : v ≠ 0 then projectivizeVector n v hv else p₀
  have hpr (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
      pr v = projectivizeVector n v hv := by simp [pr, hv]
  have hprc (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) : ContinuousAt pr v := by
    have hc : ContinuousOn pr {v | v ≠ 0} := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have heq : ({v | v ≠ 0}.domRestrict pr) =
          (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} =>
            projectivizeVector n v.val v.property) := by
        funext v
        exact hpr v.val v.property
      rw [heq]
      exact (complexProjective_homogeneous_coordinates n).1
    exact (hc v hv).continuousAt (isOpen_ne.mem_nhds hv)
  let S : Set M := {x | H x ≠ 0}
  have hd : Dense S := by
    intro x
    apply mem_closure_iff_frequently.mpr
    simpa only [S, mem_setOf_eq, Filter.Frequently, not_not] using hn x
  let f : S → CP n := fun x => pr (H x.val)
  let p : M → CP n := hd.extend f
  have hpe (x : M) (hx : H x ≠ 0) : p x = projectivizeVector n (H x) hx := by
    have hh : ContinuousAt (fun y : S => H y.val) (⟨x, hx⟩ : S) :=
      (hH.continuous.comp continuous_subtype_val).continuousAt
    have hf : ContinuousAt f (⟨x, hx⟩ : S) :=
      ContinuousAt.comp (f := fun y : S => H y.val) (x := ⟨x, hx⟩) (hprc _ hx) hh
    exact (hd.extend_eq_at hf).trans (hpr _ hx)
  have hpl : HasLocalHolomorphicProjectiveLifts n p := by
    intro a
    let e := extChartAt 𝓘(ℂ, ℂ) a
    let z₀ : ℂ := e a
    let F : ℂ → Fin (n + 1) → ℂ := H ∘ e.symm
    have hFa : AnalyticAt ℂ F z₀ := by
      have h := contMDiffAt_iff_source.mp (hH a)
      have h' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω F z₀ := by
        apply contMDiffWithinAt_univ.mp
        simpa only [modelWithCornersSelf_coe, range_id] using h
      exact h'.contDiffAt.analyticAt
    have hFn : ¬ ∀ᶠ z in 𝓝 z₀, F z = 0 := by
      intro hh
      apply hn a
      have hh' := (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) a).tendsto.eventually hh
      filter_upwards [hh', extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) a] with x hx hxs
      change H (e.symm (e x)) = 0 at hx
      simpa only [e.left_inv hxs] using hx
    obtain ⟨k, G, hG, hG0, hFG⟩ :=
      hFa.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hFn
    obtain ⟨W, hW, hWo, hz₀⟩ := eventually_nhds_iff.mp
      (hFG.and ((hG.eventually_analyticAt.and
        (hG.continuousAt.eventually_ne hG0)).and
        (extChartAt_target_mem_nhds (I := 𝓘(ℂ, ℂ)) a)))
    let A : Set M := e.source ∩ e ⁻¹' W
    have hAo : IsOpen A := by
      exact (continuousOn_extChartAt (I := 𝓘(ℂ, ℂ)) a).isOpen_inter_preimage
        (isOpen_extChartAt_source a) hWo
    have hAx (x : M) (hx : x ∈ A) :
        p x = pr (G (e x)) := by
      let g : M → CP n := fun y => pr (G (e y))
      have hge : ContinuousAt (fun y : M => G (e y)) x :=
        (hW _ hx.2).2.1.1.continuousAt.comp
          (continuousAt_extChartAt' (I := 𝓘(ℂ, ℂ)) hx.1)
      have hgc : ContinuousAt g x :=
        ContinuousAt.comp (f := fun y : M => G (e y)) (x := x)
          (hprc _ (hW _ hx.2).2.1.2) hge
      apply hd.extend_unique_at (g := g) ?_ hgc
      apply Filter.mem_comap.mpr
      refine ⟨A, hAo.mem_nhds hx, ?_⟩
      intro y hy
      have hy0 : H y.val ≠ 0 := y.property
      have heq : H y.val = (e y.val - z₀) ^ k • G (e y.val) := by
        simpa only [F, Function.comp_apply, e.left_inv hy.1] using (hW _ hy.2).1
      have hc : (e y.val - z₀) ^ k ≠ 0 := by
        intro hc
        exact hy0 (by simpa only [hc, zero_smul] using heq)
      have hgy : G (e y.val) ≠ 0 := (hW _ hy.2).2.1.2
      change pr (G (e y.val)) = pr (H y.val)
      rw [hpr _ hgy, hpr _ hy0]
      exact ((complexProjective_homogeneous_coordinates n).2.2 _ _ hgy hy0).mpr
        ⟨_, hc, heq⟩
    refine ⟨G, hG, hG0, ?_⟩
    filter_upwards [hWo.mem_nhds hz₀] with z hz
    have hzt : z ∈ e.target := (hW z hz).2.2
    have hez : e (e.symm z) = z := e.right_inv hzt
    refine ⟨(hW z hz).2.1.2, ?_⟩
    have hh := hAx (e.symm z) ⟨e.map_target hzt, by
      change e (e.symm z) ∈ W
      simpa only [hez] using hz⟩
    simpa only [hez, hpr _ (hW z hz).2.1.2] using hh
  obtain ⟨C, hC, hiff⟩ := complexProjective_holomorphic_iff_local_lifts n
  letI := C
  refine ⟨C, hC, p, (hiff p).mpr hpl, hpl, hpe, ?_⟩
  intro q hqc hq
  exact (hd.extend_unique (fun x => (hq x.val x.property).trans (hpr _ x.property).symm) hqc).symm

