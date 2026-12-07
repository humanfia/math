import Submission.P2M.Context_ffb6e2bd843b4a9d902df2681a7d539b
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_affine_analytic_atlas
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                                
                                                                                  
                                                      

open Geometry.Equichordal Topology Filter Set IsManifold
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_2148864542614427925981177f0f18e4.solution (n : ℕ) :
    ∃ C : ChartedSpace (Fin n → ℂ) (CP n),
      letI := C
      IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ω (CP n) ∧
      ∀ (q : ℂ → CP n) (a : ℂ),
        ContMDiffAt 𝓘(ℂ, ℂ) (modelWithCornersSelf ℂ (Fin n → ℂ)) ω q a ↔
        ∃ V : ℂ → Fin (n + 1) → ℂ, AnalyticAt ℂ V a ∧ V a ≠ 0 ∧
          ∀ᶠ z in 𝓝 a, ∃ hz : V z ≠ 0, q z = projectivizeVector n (V z) hz := by
  obtain ⟨e, he, hcover, _, C, hM, hC⟩ := complexProjective_affine_analytic_atlas n
  let : ChartedSpace (Fin n → ℂ) (CP n) := C
  let : IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ω (CP n) := hM
  have hmax (i : Fin (n + 1)) :
      e i ∈ maximalAtlas (modelWithCornersSelf ℂ (Fin n → ℂ)) ω (CP n) := by
    apply IsManifold.subset_maximalAtlas
    change e i ∈ C.atlas
    rw [hC]
    exact ⟨i, rfl⟩
  refine ⟨C, hM, ?_⟩
  intro q a
  constructor
  · intro hq
    obtain ⟨i, hi⟩ := hcover (q a)
    have hcoord : AnalyticAt ℂ (fun z => e i (q z)) a :=
      ((contMDiffAt_of_mem_maximalAtlas (hmax i) hi).comp a hq).contDiffAt.analyticAt
    let V : ℂ → Fin (n + 1) → ℂ := fun z => projectiveAffineInsert n i (e i (q z))
    have hV : AnalyticAt ℂ V a := by
      apply analyticAt_pi_iff.mpr
      refine (Fin.forall_iff_succAbove (P := fun k => AnalyticAt ℂ (fun z => V z k) a) i).mpr ⟨?_, ?_⟩
      · simpa [V, projectiveAffineInsert] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) a)
      · intro j
        simpa [V, projectiveAffineInsert] using (analyticAt_pi_iff.mp hcoord) j
    have hV0 (z : ℂ) : V z ≠ 0 := by
      intro h
      have hh := congrFun h i
      simp [V, projectiveAffineInsert] at hh
    refine ⟨V, hV, hV0 a, ?_⟩
    filter_upwards [hq.continuousAt.eventually ((e i).open_source.mem_nhds hi)] with z hz
    refine ⟨hV0 z, ?_⟩
    have hzi := (e i).left_inv hz
    rw [(he i).2.2.2] at hzi
    exact hzi.symm
  · rintro ⟨V, hV, hV0, hqV⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), V a i ≠ 0 := by
      by_contra hh
      apply hV0
      funext i
      exact not_ne_iff.mp (fun h => hh ⟨i, h⟩)
    let f : ℂ → Fin n → ℂ := fun z j => V z (i.succAbove j) / V z i
    have hf : AnalyticAt ℂ f a := by
      apply analyticAt_pi_iff.mpr
      intro j
      exact ((analyticAt_pi_iff.mp hV) (i.succAbove j)).div ((analyticAt_pi_iff.mp hV) i) hi
    have htarget : f a ∈ (e i).target := by rw [(he i).2.1]; trivial
    have hproj : ContMDiffAt 𝓘(ℂ, ℂ) (modelWithCornersSelf ℂ (Fin n → ℂ)) ω
        (fun z => (e i).symm (f z)) a :=
      (contMDiffAt_symm_of_mem_maximalAtlas (hmax i) htarget).comp a hf.contDiffAt.contMDiffAt
    have heq : q =ᶠ[𝓝 a] (fun z => (e i).symm (f z)) := by
      filter_upwards [hqV, ((analyticAt_pi_iff.mp hV) i).continuousAt.eventually_ne hi] with z hz hzi
      obtain ⟨hVz, hqz⟩ := hz
      rw [hqz, (he i).2.2.2]
      apply ((complexProjective_homogeneous_coordinates n).2.2 _ _ _ _).mpr
      refine ⟨(V z i)⁻¹, inv_ne_zero hzi, ?_⟩
      apply funext
      refine (Fin.forall_iff_succAbove
        (P := fun k => projectiveAffineInsert n i (f z) k = ((V z i)⁻¹ • V z) k) i).mpr ⟨?_, ?_⟩
      · simp [projectiveAffineInsert, hzi]
      · intro j
        simp [projectiveAffineInsert, f, div_eq_inv_mul]
    exact heq.contMDiffAt_iff.mpr hproj

