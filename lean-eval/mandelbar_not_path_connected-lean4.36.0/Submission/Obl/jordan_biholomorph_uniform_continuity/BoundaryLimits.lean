import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Obl.jordan_biholomorph_uniform_continuity

open Set Filter Topology Metric

/-- Uniform continuity follows from boundary limits on a bounded open domain. -/
lemma uniformContinuousOn_of_boundary_limits {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hf : ContinuousOn f U)
    (hlim : ∀ x ∈ frontier U, ∃ y, Tendsto f (𝓝[U] x) (𝓝 y)) :
    UniformContinuousOn f U := by
  have hcont : ContinuousOn (extendFrom U f) (closure U) := by
    apply continuousOn_extendFrom subset_rfl
    intro x hx
    by_cases hxU : x ∈ U
    · exact ⟨f x, hf x hxU⟩
    · exact hlim x ⟨hx, by rwa [hU.interior_eq]⟩
  exact (hUb.isCompact_closure.uniformContinuousOn_of_continuous hcont).mono
    subset_closure |>.congr (fun x hx => extendFrom_extends hf x hx)

/-- Cluster values of a map at a point approached through its domain. -/
def boundaryCluster (U : Set ℂ) (f : ℂ → ℂ) (x : ℂ) : Set ℂ :=
  {y | MapClusterPt y (𝓝[U] x) f}

lemma isClosed_boundaryCluster (U : Set ℂ) (f : ℂ → ℂ) (x : ℂ) :
    IsClosed (boundaryCluster U f x) := isClosed_setOfPred_clusterPt

lemma boundaryCluster_subset_closure_image (U : Set ℂ) (f : ℂ → ℂ) (x : ℂ) :
    boundaryCluster U f x ⊆ closure (f '' U) := by
  intro y hy
  exact hy.clusterPt.mem_closure_of_mem _ (Filter.image_mem_map self_mem_nhdsWithin)

lemma isCompact_boundaryCluster {U : Set ℂ} {f : ℂ → ℂ} (x : ℂ)
    (hb : Bornology.IsBounded (f '' U)) : IsCompact (boundaryCluster U f x) :=
  hb.isCompact_closure.of_isClosed_subset (isClosed_boundaryCluster U f x)
    (boundaryCluster_subset_closure_image U f x)

lemma boundaryCluster_nonempty {U : Set ℂ} {f : ℂ → ℂ} {x : ℂ}
    (hb : Bornology.IsBounded (f '' U)) (hx : x ∈ closure U) :
    (boundaryCluster U f x).Nonempty := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  obtain ⟨y, _, hy⟩ := hb.isCompact_closure.exists_mapClusterPt
    (show map f (𝓝[U] x) ≤ 𝓟 (closure (f '' U)) from by
      rw [le_principal_iff]
      exact mem_of_superset (Filter.image_mem_map self_mem_nhdsWithin) subset_closure)
  exact ⟨y, hy⟩

/-- A bounded map with a singleton boundary cluster set has a boundary limit. -/
lemma exists_boundary_limit_of_subsingleton {U : Set ℂ} {f : ℂ → ℂ} {x : ℂ}
    (hb : Bornology.IsBounded (f '' U)) (hx : x ∈ closure U)
    (hs : (boundaryCluster U f x).Subsingleton) :
    ∃ y, Tendsto f (𝓝[U] x) (𝓝 y) := by
  obtain ⟨y, hy⟩ := boundaryCluster_nonempty hb hx
  refine ⟨y, hb.isCompact_closure.tendsto_nhds_of_unique_mapClusterPt ?_ ?_⟩
  · exact (show ∀ᶠ z in 𝓝[U] x, z ∈ U from self_mem_nhdsWithin).mono (fun z hz => subset_closure (mem_image_of_mem f hz))
  · intro z _ hz
    exact hs hz hy

/-- A compactness reduction that leaves only uniqueness of boundary cluster values. -/
lemma uniformContinuousOn_of_subsingleton_boundaryCluster {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hf : ContinuousOn f U)
    (hb : Bornology.IsBounded (f '' U))
    (hs : ∀ x ∈ frontier U, (boundaryCluster U f x).Subsingleton) :
    UniformContinuousOn f U :=
  uniformContinuousOn_of_boundary_limits hU hUb hf
    (fun x hx => exists_boundary_limit_of_subsingleton hb hx.1 (hs x hx))

end Submission.Obl.jordan_biholomorph_uniform_continuity
