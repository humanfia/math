import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.BoundaryCollapse

/-!
# Uniform shrinking at a basin frontier

A holomorphic map into a bounded regular open domain sends a fixed compact
source set close to a frontier point whenever one fixed marked value is close.
The choice of the required closeness is uniform over all such holomorphic maps.
-/

open Set Filter Topology Metric

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- The one-point collapse theorem, uniformly over all holomorphic maps. -/
theorem uniform_shrinking_at_frontier {U V K : Set ℂ} {a x : ℂ}
    (hUb : Bornology.IsBounded U) (hUr : interior (closure U) = U)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (ha : a ∈ V)
    (hK : IsCompact K) (hKV : K ⊆ V) (hx : x ∈ frontier U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f V → MapsTo f V U →
      dist (f a) x < δ → f '' K ⊆ ball x ε := by
  let I := {f : ℂ → ℂ // DifferentiableOn ℂ f V ∧ MapsTo f V U}
  let ev : I → ℂ := fun f => f.val a
  have ht : Tendsto ev (comap ev (𝓝 x)) (𝓝 x) := tendsto_comap
  have hc := locallyUniformly_const_of_tendsto_frontier hUb hUr hVo hVc ha
    (fun f : I => f.property.1) (fun f : I => f.property.2) hx ht
  have hu : TendstoUniformlyOn (fun f : I => f.val) (fun _ => x)
      (comap ev (𝓝 x)) K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hc.mono hKV)
  have he := (Metric.tendstoUniformlyOn_iff.mp hu) ε hε
  obtain ⟨S, hS, hsub⟩ := Filter.mem_comap.mp he
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨δ, hδ, fun f hfd hfm hf => ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hnear : ev ⟨f, hfd, hfm⟩ ∈ S := hδS hf
  have hbound := hsub hnear w hw
  simpa only [mem_ball, dist_comm] using hbound

/-- The shrinking estimate for the canonical parabolic basin component. -/
theorem basin_uniform_shrinking_at_frontier (c z b : ℂ) {U V K : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) b)
    (hUb : Bornology.IsBounded U) (hVo : IsOpen V) (hVc : IsPreconnected V)
    {a x : ℂ} (ha : a ∈ V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hx : x ∈ frontier U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f V → MapsTo f V U →
      dist (f a) x < δ → f '' K ⊆ ball x ε :=
  uniform_shrinking_at_frontier hUb (interior_closure_basin_component c z b hU)
    hVo hVc ha hK hKV hx hε

end Submission.Obl.parabolic_characteristic_component_attachment
