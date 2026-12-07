import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Bounded
import Submission.LeanPool.RiemannMappingTheorem.Montel

/-!
# Uniform convergence and filling for bounded holomorphic basins

The escape estimate bounds every return iterate throughout the basin. Cauchy's
estimate then gives equicontinuity on compact subsets of its interior, so
pointwise convergence is locally uniform. The maximum principle transfers
this convergence across any bounded region whose frontier lies in the basin
interior.
-/

open Set Filter Topology Metric

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- A locally bounded holomorphic family with a constant pointwise limit
converges uniformly on every compact subset of its open domain. -/
theorem uniformOn_compact_of_bounded_holomorphic
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {U K : Set ℂ} {z : ℂ}
    (ho : IsOpen U) (hb : UniformlyBoundedOn F U)
    (hd : ∀ n, DifferentiableOn ℂ (F n) U)
    (ht : ∀ w ∈ U, Tendsto (fun n => F n w) l (𝓝 z))
    (hKU : K ⊆ U) (hK : IsCompact K) :
    TendstoUniformlyOn F (fun _ => z) l K := by
  have he : EquicontinuousOn F K :=
    UniformlyBoundedOn.equicontinuousOn
      (F := fun n => UniformOnFun.ofFun (compacts U) (F n)) hb ho hd ⟨hKU, hK⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he' : Equicontinuous (fun n => fun w : K => F n w) :=
    (equicontinuous_restrict_iff F).mpr he
  have hc := (he'.tendsto_uniformFun_iff_pi l (fun _ => z)).mpr
    (tendsto_pi_nhds.mpr fun w => ht w (hKU w.property))
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (UniformFun.tendsto_iff_tendstoUniformly.mp hc)

/-- Compact subsets of the basin interior have uniform convergence of the
holomorphic tenth-return iterates. -/
theorem return_iterates_uniformOn_compact (c z : ℂ) {K : Set ℂ}
    (hK : IsCompact K)
    (hKU : K ⊆ interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) :
    TendstoUniformlyOn
      (fun n : ℕ => (parabolic_characteristic_component_properties.returnMap c)^[n])
      (fun _ => z) atTop K := by
  apply uniformOn_compact_of_bounded_holomorphic isOpen_interior
    (U := interior (parabolic_characteristic_component_properties.basin
      (parabolic_characteristic_component_properties.returnMap c) z))
  · intro L hL
    refine ⟨closedBall 0 (‖c‖ + 2), isCompact_closedBall _ _, ?_⟩
    intro n w hw
    exact mem_closedBall_zero_iff.mpr
      (parabolic_characteristic_component_properties.norm_iterate_le_of_mem_basin
        (interior_subset (hL.1 hw)) n)
  · intro n
    exact ((parabolic_characteristic_component_properties.differentiable_returnMap c).iterate n).differentiableOn
  · intro w hw
    exact interior_subset hw
  · exact hKU
  · exact hK

/-- Uniform convergence on a bounded region's frontier propagates to its
closure by the maximum modulus principle. -/
theorem uniformOn_closure_of_uniformOn_frontier
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {V : Set ℂ} {z : ℂ}
    (hb : Bornology.IsBounded V) (hd : ∀ n, Differentiable ℂ (F n))
    (ht : TendstoUniformlyOn F (fun _ => z) l (frontier V)) :
    TendstoUniformlyOn F (fun _ => z) l (closure V) := by
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht (ε / 2) (half_pos hε)] with n hn
  intro w hw
  have hle : ‖F n w - z‖ ≤ ε / 2 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hb
      ((hd n).sub_const z).diffContOnCl
      (fun x hx => le_of_lt (by simpa only [dist_eq_norm, norm_sub_rev] using hn x hx)) hw
  simpa only [dist_eq_norm, norm_sub_rev] using hle.trans_lt (half_lt_self hε)

/-- A bounded region enclosed by points in the basin interior is itself
attracted to the same parabolic point, uniformly on its whole closure. -/
theorem return_iterates_uniformOn_enclosed_region (c z : ℂ) {V : Set ℂ}
    (hb : Bornology.IsBounded V)
    (hf : frontier V ⊆ interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) :
    TendstoUniformlyOn
      (fun n : ℕ => (parabolic_characteristic_component_properties.returnMap c)^[n])
      (fun _ => z) atTop (closure V) := by
  apply uniformOn_closure_of_uniformOn_frontier hb
    (fun n => (parabolic_characteristic_component_properties.differentiable_returnMap c).iterate n)
  exact return_iterates_uniformOn_compact c z
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) hf

/-- An open connected region whose whole frontier lies in one basin component
cannot enclose an additional component or a hole. -/
theorem enclosed_region_subset_basin_component (c z a : ℂ) {U V : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a)
    (ho : IsOpen V) (hc : IsConnected V) (hb : Bornology.IsBounded V)
    (hf : frontier V ⊆ U) : closure V ⊆ U := by
  let A := interior (parabolic_characteristic_component_properties.basin
    (parabolic_characteristic_component_properties.returnMap c) z)
  have hUA : U ⊆ A := hU ▸ connectedComponentIn_subset _ _
  have ht := return_iterates_uniformOn_enclosed_region c z hb (hf.trans hUA)
  have hVA : V ⊆ A := interior_maximal
    (fun w hw => ht.tendsto_at (subset_closure hw)) ho
  have hclA : closure V ⊆ A := by
    rw [closure_eq_self_union_frontier]
    exact union_subset hVA (hf.trans hUA)
  have hne : V ≠ univ := ne_top_of_le_ne_top hb.isCompact_closure.ne_univ subset_closure
  obtain ⟨b, hbV⟩ := nonempty_frontier_iff.mpr ⟨hc.nonempty, hne⟩
  have hbU : b ∈ connectedComponentIn A a := hU ▸ hf hbV
  rw [hU, connectedComponentIn_eq hbU]
  exact hc.isPreconnected.closure.subset_connectedComponentIn hbV.1 hclA

end Submission.Obl.parabolic_characteristic_component_attachment
