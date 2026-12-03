import Submission.Obl.k4_profile_adapted_degree_reduction.CompactGridCensus

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory

noncomputable section

/-- Arbitrarily fine original grids resolve a continuous base function
on a bounded box. The mesh may depend on the displayed function without
spending any conditioning power or source mass. -/
theorem exists_mesh_for_base_oscillation
    (f : (Fin 3 → ℝ) × ℝ → ℝ) (hf : Continuous f) (baseBound hiddenBound : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∀ (z z' : Fin 3 → ℝ) (w : ℝ),
        (∀ i, |z i| ≤ baseBound) → (∀ i, |z' i| ≤ baseBound) → |w| ≤ hiddenBound →
        (fun i => ⌊z i/mesh⌋) = (fun i => ⌊z' i/mesh⌋) →
        |f (z,w)-f (z',w)| ≤ ε := by
  let box : Set ((Fin 3 → ℝ) × ℝ) :=
    Icc (fun _ => -baseBound) (fun _ => baseBound) ×ˢ Icc (-hiddenBound) hiddenBound
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hUC := hbox.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨r,hr,hcont⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  refine ⟨r/2,by positivity,?_⟩
  intro mesh hm hsmall z z' w hz hz' hw hcode
  have hcoords i : |z i-z' i| ≤ mesh :=
    Submission.Lib.K4AffineMeshCaps.meshBox_coordinate_distance hm
      (show z ∈ Submission.Lib.K4AffineMeshCaps.meshBox mesh (fun i => ⌊z i/mesh⌋) from rfl)
      (show z' ∈ Submission.Lib.K4AffineMeshCaps.meshBox mesh (fun i => ⌊z i/mesh⌋) from hcode.symm) i
  have hdist : dist (z,w) (z',w) < r := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    apply lt_of_le_of_lt ((dist_pi_le_iff hm.le).mpr (fun i => by
      simpa only [Real.dist_eq] using hcoords i))
    linarith
  have hmem (v : Fin 3 → ℝ) (hv : ∀ i, |v i| ≤ baseBound) : (v,w) ∈ box :=
    ⟨⟨fun i => (abs_le.mp (hv i)).1,fun i => (abs_le.mp (hv i)).2⟩,abs_le.mp hw⟩
  simpa only [Real.dist_eq] using (hcont (z,w) (hmem z hz) (z',w) (hmem z' hz') hdist).le

end
end Submission.Obl.k4_profile_adapted_degree_reduction
