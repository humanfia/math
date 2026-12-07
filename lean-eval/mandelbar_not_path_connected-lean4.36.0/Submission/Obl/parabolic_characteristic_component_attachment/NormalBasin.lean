import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.UniformBasin
import Submission.Obl.parabolic_characteristic_component_attachment.BasinTopology

/-!
# Normality detects the boundary of the parabolic basin

A locally bounded holomorphic family which converges to a constant on a
nonempty open subset converges to that constant on its whole connected
domain. Consequently the return iterates cannot be locally bounded at the
frontier of their basin component.
-/

open Set Filter Topology Metric

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- The constant-limit case of the Vitali convergence theorem, deduced from
Montel compactness and the analytic identity principle. -/
theorem locallyUniformly_of_bounded_holomorphic_of_open_subset
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {U S : Set ℂ} {z : ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U) (hb : UniformlyBoundedOn F U)
    (hd : ∀ n, DifferentiableOn ℂ (F n) U)
    (hSo : IsOpen S) (hSne : S.Nonempty) (hSU : S ⊆ U)
    (ht : ∀ w ∈ S, Tendsto (fun n => F n w) l (𝓝 z)) :
    TendstoLocallyUniformlyOn F (fun _ => z) l U := by
  classical
  choose! Q hQc hQm using hb
  let G : ι → 𝓒 U := fun n => UniformOnFun.ofFun (compacts U) (F n)
  have hcomp : IsCompact (𝓑 U Q) := isCompact_𝓑 ho hQc
  have hG : ∀ᶠ n in l, G n ∈ 𝓑 U Q := Eventually.of_forall fun n =>
    ⟨hd n, fun K hK => hQm K hK n⟩
  have hlimits : Tendsto G l (𝓝ˢ {g : 𝓒 U | EqOn g (fun _ => z) U}) := by
    apply hcomp.tendsto_nhdsSet_of_mapClusterPt hG
    intro g hg hcluster
    have heq : EqOn g (fun _ => z) S := by
      intro w hw
      have hev : Continuous (fun g : 𝓒 U => g w) :=
        (UniformOnFun.uniformContinuous_eval_of_mem ℂ (compacts U)
          (mem_singleton w) ⟨singleton_subset_iff.mpr (hSU hw), isCompact_singleton⟩).continuous
      have hcw : MapClusterPt (g w) l (fun n => F n w) :=
        hcluster.continuousAt_comp hev.continuousAt
      exact eq_of_nhds_neBot (hcw.clusterPt.mono (ht w hw))
    obtain ⟨a, ha⟩ := hSne
    exact (hg.1.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hc (hSU ha) (Filter.mem_of_superset (hSo.mem_nhds ha) heq)
  have hmain : Tendsto G l (𝓝 (UniformOnFun.ofFun (compacts U) (fun _ : ℂ => z))) := by
    apply hlimits.mono_right
    apply nhdsSet_le.mpr
    intro g hg
    have hident : TendstoLocallyUniformlyOn (fun f : 𝓒 U => f) g (𝓝 g) U :=
      (tendsto_𝓒_iff ho).mp tendsto_id
    have hh : Tendsto (id : 𝓒 U → 𝓒 U) (𝓝 g)
        (𝓝 (UniformOnFun.ofFun (compacts U) (fun _ => z))) :=
      (tendsto_𝓒_iff ho).mpr (hident.congr_right hg)
    simpa only [Filter.tendsto_id'] using hh
  exact (tendsto_𝓒_iff ho).mp hmain

/-- A connected open normality region meeting a basin component belongs to
that component. This is the Fatou-component identification for this basin. -/
theorem normal_region_subset_basin_component (c z a : ℂ) {U V : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a)
    (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hb : UniformlyBoundedOn
      (fun n : ℕ => (parabolic_characteristic_component_properties.returnMap c)^[n]) V)
    (hmeet : (V ∩ U).Nonempty) : V ⊆ U := by
  let A := interior (parabolic_characteristic_component_properties.basin
    (parabolic_characteristic_component_properties.returnMap c) z)
  have hUA : U ⊆ A := hU ▸ connectedComponentIn_subset _ _
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  have ht : TendstoLocallyUniformlyOn
      (fun n : ℕ => (parabolic_characteristic_component_properties.returnMap c)^[n])
      (fun _ => z) atTop V :=
    locallyUniformly_of_bounded_holomorphic_of_open_subset hVo hVc hb
      (fun n => ((parabolic_characteristic_component_properties.differentiable_returnMap c).iterate n).differentiableOn)
      (hVo.inter hUo) hmeet inter_subset_left
      (fun _ hw => interior_subset (hUA hw.2))
  have hVA : V ⊆ A := interior_maximal (fun w hw => ht.tendsto_at hw) hVo
  obtain ⟨b, hbV, hbU⟩ := hmeet
  have hbcomp : b ∈ connectedComponentIn A a := hU ▸ hbU
  rw [hU, connectedComponentIn_eq hbcomp]
  exact hVc.subset_connectedComponentIn hbV hVA

/-- Every disk about a boundary point fails to be a locally bounded normality
region for the return iterates. -/
theorem not_uniformlyBoundedOn_frontier_ball (c z a : ℂ) {U : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a)
    {x : ℂ} (hx : x ∈ frontier U) {r : ℝ} (hr : 0 < r) :
    ¬ UniformlyBoundedOn
      (fun n : ℕ => (parabolic_characteristic_component_properties.returnMap c)^[n])
      (ball x r) := by
  intro hb
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  have hmeet : (ball x r ∩ U).Nonempty :=
    mem_closure_iff_nhds.mp hx.1 _ (ball_mem_nhds x hr)
  have hsub := normal_region_subset_basin_component c z a hU isOpen_ball
    (convex_ball x r).isPreconnected hb hmeet
  exact hx.2 (hUo.interior_eq.symm ▸ hsub (mem_ball_self hr))

/-- The escape bound extends to the closure of the canonical component. -/
theorem norm_return_iterate_le_on_closure (c z a : ℂ) {U : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a)
    (n : ℕ) {w : ℂ} (hw : w ∈ closure U) :
    ‖(parabolic_characteristic_component_properties.returnMap c)^[n] w‖ ≤ ‖c‖ + 2 := by
  have hcl : IsClosed {w : ℂ |
      ‖(parabolic_characteristic_component_properties.returnMap c)^[n] w‖ ≤ ‖c‖ + 2} :=
    isClosed_le (((parabolic_characteristic_component_properties.continuous_returnMap c).iterate n).norm)
      continuous_const
  apply closure_minimal _ hcl hw
  intro x hx
  apply parabolic_characteristic_component_properties.norm_iterate_le_of_mem_basin
  exact interior_subset (connectedComponentIn_subset _ _ (hU ▸ hx))

/-- A bounded region enclosed by the closure of a basin component has uniformly
bounded return orbits. The frontier need not be a Jordan curve. -/
theorem norm_return_iterate_le_on_enclosed_region (c z a : ℂ) {U V : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a)
    (hVb : Bornology.IsBounded V) (hf : frontier V ⊆ closure U)
    (n : ℕ) {w : ℂ} (hw : w ∈ closure V) :
    ‖(parabolic_characteristic_component_properties.returnMap c)^[n] w‖ ≤ ‖c‖ + 2 :=
  Complex.norm_le_of_forall_mem_frontier_norm_le hVb
    ((parabolic_characteristic_component_properties.differentiable_returnMap c).iterate n).diffContOnCl
    (fun _ hx => norm_return_iterate_le_on_closure c z a hU n (hf hx)) hw

/-- A connected open region enclosed by the closure of a basin component, and
meeting that component, is part of the same component. -/
theorem closure_enclosed_region_subset_component (c z a : ℂ) {U V : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVb : Bornology.IsBounded V)
    (hf : frontier V ⊆ closure U) (hmeet : (V ∩ U).Nonempty) : V ⊆ U := by
  apply normal_region_subset_basin_component c z a hU hVo hVc _ hmeet
  intro K hK
  refine ⟨closedBall 0 (‖c‖ + 2), isCompact_closedBall _ _, ?_⟩
  intro n w hw
  exact mem_closedBall_zero_iff.mpr
    (norm_return_iterate_le_on_enclosed_region c z a hU hVb hf n (subset_closure (hK.1 hw)))

/-- Basin components of this polynomial return are regular open: a slit of
empty interior cannot form part of their boundary. -/
theorem interior_closure_basin_component (c z a : ℂ) {U : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a) :
    interior (closure U) = U := by
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  apply Subset.antisymm _ (hUo.subset_interior_iff.mpr subset_closure)
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  have hsub : ball x r ⊆ U := by
    apply normal_region_subset_basin_component c z a hU isOpen_ball
      (convex_ball x r).isPreconnected
    · intro K hK
      refine ⟨closedBall 0 (‖c‖ + 2), isCompact_closedBall _ _, ?_⟩
      intro n w hw
      exact mem_closedBall_zero_iff.mpr
        (norm_return_iterate_le_on_closure c z a hU n (interior_subset (hball (hK.1 hw))))
    · exact mem_closure_iff_nhds.mp (interior_subset hx) _ (ball_mem_nhds x hr)
  exact hsub (mem_ball_self hr)

end Submission.Obl.parabolic_characteristic_component_attachment
