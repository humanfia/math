import Submission.Port.RealIrreducible
import Submission.Obl.jordan_biholomorph_uniform_continuity.BoundaryLimits
import Submission.Obl.parabolic_boundary_conjugacy_germs.JordanApproach
import Submission.Seed.TauCeti.Topology.JordanCurve.Subcontinuum

namespace Submission.Obl.jordan_biholomorph_uniform_continuity

open Set Filter Topology Metric

/-- Small connected approach regions force connected boundary cluster sets for bounded maps. -/
lemma isPreconnected_boundaryCluster_of_approach {U : Set ℂ} {f : ℂ → ℂ} {x : ℂ}
    (hf : ContinuousOn f U) (hb : Bornology.IsBounded (f '' U))
    (happ : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C ⊆ U ∩ ball x ε,
      IsPreconnected C ∧ U ∩ ball x δ ⊆ C) :
    IsPreconnected (boundaryCluster U f x) := by
  classical
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_boundaryCluster U f x)]
  intro A B hA hB hcover hdisj
  by_cases hsubA : boundaryCluster U f x ⊆ A
  · exact Or.inl hsubA
  right
  by_contra hsubB
  obtain ⟨a, ha, haB⟩ := Set.not_subset.mp hsubB
  obtain ⟨b, hbC, hbA⟩ := Set.not_subset.mp hsubA
  have haA : a ∈ A := (hcover ha).resolve_right haB
  have hbB : b ∈ B := (hcover hbC).resolve_left hbA
  obtain ⟨O, P, hO, hP, hAO, hBP, hOP⟩ := normal_separation hA hB hdisj
  have ht : Tendsto f (𝓝[U] x) (𝓝ˢ (boundaryCluster U f x)) :=
    hb.isCompact_closure.tendsto_nhdsSet_of_mapClusterPt
      ((show ∀ᶠ z in 𝓝[U] x, z ∈ U from self_mem_nhdsWithin).mono (fun z hz => subset_closure (mem_image_of_mem f hz)))
      (fun _ _ hz => hz)
  have hev : ∀ᶠ z in 𝓝[U] x, f z ∈ O ∪ P :=
    ht ((hO.union hP).mem_nhdsSet.mpr (hcover.trans (union_subset_union hAO hBP)))
  obtain ⟨ε, hε, hεsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hev
  obtain ⟨δ, hδ, C, hCU, hCc, hδC⟩ := happ ε hε
  have hCev : ∀ᶠ z in 𝓝[U] x, z ∈ C := by
    apply mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ))
      self_mem_nhdsWithin)
    intro z hz
    exact hδC ⟨hz.2, hz.1⟩
  have hCa : (f '' C ∩ O).Nonempty := by
    obtain ⟨z, hzO, hzC⟩ := ((ha.frequently (hO.mem_nhds (hAO haA))).and_eventually hCev).exists
    exact ⟨f z, mem_image_of_mem f hzC, hzO⟩
  have hCb : (f '' C ∩ P).Nonempty := by
    obtain ⟨z, hzP, hzC⟩ := ((hbC.frequently (hP.mem_nhds (hBP hbB))).and_eventually hCev).exists
    exact ⟨f z, mem_image_of_mem f hzC, hzP⟩
  have himage : f '' C ⊆ O ∪ P := by
    rintro _ ⟨z, hz, rfl⟩
    exact hεsub ⟨(hCU hz).2, (hCU hz).1⟩
  obtain ⟨z, _, hzO, hzP⟩ := (hCc.image f (hf.mono (hCU.trans inter_subset_left)))
    O P hO hP himage hCa hCb
  exact disjoint_left.mp hOP hzO hzP

/-- Properness of a homeomorphism of open domains keeps boundary cluster values off the interior. -/
lemma boundaryCluster_subset_frontier {U V : Set ℂ} (hU : IsOpen U)
    (e : OpenPartialHomeomorph ℂ ℂ) (hUs : U ⊆ e.source)
    (hUV : (fun z : ℂ => e z) '' U = V) {x : ℂ} (hx : x ∈ frontier U) :
    boundaryCluster U (fun z : ℂ => e z) x ⊆ frontier V := by
  intro y hy
  refine ⟨?_, ?_⟩
  · simpa only [hUV] using boundaryCluster_subset_closure_image U (fun z : ℂ => e z) x hy
  intro hyV
  obtain ⟨w, hwU, rfl⟩ := hUV.symm ▸ (interior_subset hyV)
  have hcont : ContinuousAt (fun y : ℂ => e.symm y) (e w) :=
    e.symm.continuousAt (e.map_source (hUs hwU))
  have hcluster : MapClusterPt w (𝓝[U] x) id := by
    have hc := hy.continuousAt_comp hcont
    rw [e.left_inv (hUs hwU)] at hc
    apply hc.congrFun
    exact (show ∀ᶠ z in 𝓝[U] x, z ∈ U from self_mem_nhdsWithin).mono (fun z hz => e.left_inv (hUs hz))
  have heq : w = x :=
    eq_of_nhds_neBot (hcluster.clusterPt.mono (by simpa using nhdsWithin_le_nhds)).neBot
  exact hx.2 (by simpa only [hU.interior_eq, ← heq] using hwU)

/-- For a homeomorphism of bounded Jordan domains, every boundary cluster set is a continuum
on the image boundary. The analytic step must show that this continuum has no nontrivial arc. -/
lemma jordan_boundaryCluster_continuum {U V : Set ℂ}
    (hU : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hJ : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U)
    (hVb : Bornology.IsBounded V) (e : OpenPartialHomeomorph ℂ ℂ)
    (hUs : U ⊆ e.source) (hUV : (fun z : ℂ => e z) '' U = V)
    {x : ℂ} (hx : x ∈ frontier U) :
    IsCompact (boundaryCluster U (fun z : ℂ => e z) x) ∧
    IsConnected (boundaryCluster U (fun z : ℂ => e z) x) ∧
    boundaryCluster U (fun z : ℂ => e z) x ⊆ frontier V := by
  have hb : Bornology.IsBounded ((fun z : ℂ => e z) '' U) := hUV.symm ▸ hVb
  refine ⟨isCompact_boundaryCluster x hb, ⟨boundaryCluster_nonempty hb hx.1, ?_⟩,
    boundaryCluster_subset_frontier hU e hUs hUV hx⟩
  apply isPreconnected_boundaryCluster_of_approach (e.continuousOn.mono hUs) hb
  intro ε hε
  exact Submission.Obl.parabolic_boundary_conjugacy_germs.jordan_approach hU hUc hUb hJ hx hε

/-- A Jordan target reduces singleton cluster sets to nowhere density in its boundary. -/
lemma subsingleton_boundaryCluster_of_nowhere_dense {U V : Set ℂ}
    (hU : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hJU : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U)
    (hVb : Bornology.IsBounded V)
    (hJV : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier V)
    (e : OpenPartialHomeomorph ℂ ℂ) (hUs : U ⊆ e.source)
    (hUV : (fun z : ℂ => e z) '' U = V) {x : ℂ} (hx : x ∈ frontier U)
    (hnd : boundaryCluster U (fun z : ℂ => e z) x ⊆
      closure (frontier V \ boundaryCluster U (fun z : ℂ => e z) x)) :
    (boundaryCluster U (fun z : ℂ => e z) x).Subsingleton := by
  obtain ⟨hcpt, hconn, hfront⟩ := jordan_boundaryCluster_continuum
    hU hUc hUb hJU hVb e hUs hUV hx
  have hJordan : Submission.Seed.TauCeti.IsJordanCurve (frontier V) := by
    obtain ⟨γ, hγ, hinj, hrange⟩ := hJV
    rw [Submission.Seed.TauCeti.isJordanCurve_iff, ← hrange]
    exact ⟨(hγ.isClosedEmbedding hinj).isEmbedding.toHomeomorph.symm⟩
  exact hJordan.subsingleton_of_subset_closure_sdiff hfront hcpt hconn.isPreconnected hnd

end Submission.Obl.jordan_biholomorph_uniform_continuity
