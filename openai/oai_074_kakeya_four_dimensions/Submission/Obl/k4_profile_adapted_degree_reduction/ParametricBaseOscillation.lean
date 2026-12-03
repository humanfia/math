import Submission.Obl.k4_profile_adapted_degree_reduction.BaseCellOscillation

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set

noncomputable section

/-- Fine ORIGINAL base grids resolve a continuous test uniformly in all
parameters in a fixed compact set. The parameters may be chosen later
with the source, including its potential center and witness directions. -/
theorem exists_mesh_for_parametric_base_oscillation
    {Params : Type*} [MetricSpace Params] {Values : Type*} [MetricSpace Values]
    (f : (Fin 3 → ℝ) × Params → Values) (hf : Continuous f)
    (baseBound : ℝ) (K : Set Params) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∀ (z z' : Fin 3 → ℝ) (params : Params),
        (∀ i, |z i| ≤ baseBound) → (∀ i, |z' i| ≤ baseBound) → params ∈ K →
        (fun i => ⌊z i/mesh⌋) = (fun i => ⌊z' i/mesh⌋) →
        dist (f (z,params)) (f (z',params)) ≤ ε := by
  let box : Set ((Fin 3 → ℝ) × Params) :=
    Icc (fun _ => -baseBound) (fun _ => baseBound) ×ˢ K
  have hbox : IsCompact box := isCompact_Icc.prod hK
  have hUC := hbox.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨r,hr,hcont⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  refine ⟨r/2,by positivity,?_⟩
  intro mesh hm hsmall z z' params hz hz' hp hcode
  have hcoords i : |z i-z' i| ≤ mesh :=
    Submission.Lib.K4AffineMeshCaps.meshBox_coordinate_distance hm
      (show z ∈ Submission.Lib.K4AffineMeshCaps.meshBox mesh (fun i => ⌊z i/mesh⌋) from rfl)
      (show z' ∈ Submission.Lib.K4AffineMeshCaps.meshBox mesh (fun i => ⌊z i/mesh⌋) from hcode.symm) i
  have hdist : dist (z,params) (z',params) < r := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    apply lt_of_le_of_lt ((dist_pi_le_iff hm.le).mpr (fun i => by
      simpa only [Real.dist_eq] using hcoords i))
    linarith
  have hmem (v : Fin 3 → ℝ) (hv : ∀ i, |v i| ≤ baseBound) : (v,params) ∈ box :=
    ⟨⟨fun i => (abs_le.mp (hv i)).1,fun i => (abs_le.mp (hv i)).2⟩,hp⟩
  exact (hcont (z,params) (hmem z hz) (z',params) (hmem z' hz') hdist).le

end
end Submission.Obl.k4_profile_adapted_degree_reduction
