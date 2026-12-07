import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.InverseShrinking

/-!
# Uniform shrinking of inverse branches anchored in the basin

A high-order preimage of a fixed point distinct from the attracting limit
cannot remain in a compact subset of the basin. Thus every accumulating
sequence of such preimages in the basin approaches its frontier, where the
inverse-branch shrinking theorem applies. This removes the need to specify
a frontier point or to assume convergence of the marked inverse values.
-/

open Set Filter Topology Metric

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- Every deep inverse branch anchored in the bounded basin has small image
on a fixed compact source set. Only the anchor is required to lie in the basin. -/
theorem return_inverse_diam_shrinking (c z b : ℂ) {U V K : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) b)
    (hUb : Bornology.IsBounded U)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVb : Bornology.IsBounded V)
    {a : ℂ} (ha : a ∈ V) (haz : a ≠ z) (hK : IsCompact K) (hKV : K ⊆ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f V →
      (∀ w ∈ V, (parabolic_characteristic_component_properties.returnMap c)^[n] (f w) = w) →
      f a ∈ U → ∀ v ∈ K, ∀ w ∈ K, dist (f v) (f w) < ε := by
  classical
  by_contra hneg
  push Not at hneg
  choose k hk F hFd hFi hFa v hv w hw hdist using hneg
  have hkTop : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨x, hxcl, s, hs, hxs⟩ := hUb.isCompact_closure.tendsto_subseq
    (fun n => subset_closure (hFa n))
  have hdepth : Tendsto (fun n => k (s n)) atTop atTop := hkTop.comp hs.tendsto_atTop
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  have hUA : U ⊆ interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z) :=
    hU ▸ connectedComponentIn_subset _ _
  have hx : x ∈ frontier U := by
    refine ⟨hxcl, ?_⟩
    rw [hUo.interior_eq]
    intro hxU
    have hret : TendstoLocallyUniformlyOn
        (fun n : ℕ => (parabolic_characteristic_component_properties.returnMap c)^[n])
        (fun _ => z) atTop U := by
      apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).mpr
      intro L hLU hLc
      exact return_iterates_uniformOn_compact c z hLc (hLU.trans hUA)
    have hret' : TendstoLocallyUniformlyOn
        (fun n : ℕ => (parabolic_characteristic_component_properties.returnMap c)^[k (s n)])
        (fun _ => z) atTop U := by
      intro E hE y hy
      obtain ⟨W, hW, hEW⟩ := hret E hE y hy
      exact ⟨W, hW, hdepth.eventually hEW⟩
    have hxs' : Tendsto (fun n => F (s n) a) atTop (𝓝[U] x) := by
      rw [hUo.nhdsWithin_eq hxU]
      exact hxs
    have hlim := hret'.tendsto_comp continuousWithinAt_const hxU hxs'
    have hconst : Tendsto (fun _ : ℕ => a) atTop (𝓝 z) :=
      hlim.congr (fun n => hFi (s n) a ha)
    exact haz (tendsto_nhds_unique tendsto_const_nhds hconst)
  have hcollapse := return_inverse_branches_collapse c z b hU hVo hVc hVb ha hx
    (fun n => hFd (s n)) (fun n => hFi (s n)) hdepth hxs
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hcollapse.mono hKV)
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε)).exists
  have hvx := hn (v (s n)) (hv (s n))
  have hwx := hn (w (s n)) (hw (s n))
  have htriangle := dist_triangle (F (s n) (v (s n))) x (F (s n) (w (s n)))
  rw [dist_comm (F (s n) (v (s n))) x] at htriangle
  linarith [hdist (s n)]

end Submission.Obl.parabolic_characteristic_component_attachment
