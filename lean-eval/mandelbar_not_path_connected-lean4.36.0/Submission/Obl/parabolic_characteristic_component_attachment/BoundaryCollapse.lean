import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.NormalBasin

/-!
# Shrinking holomorphic maps at a basin boundary

For a bounded regular open plane domain, a holomorphic family whose value at
one interior point tends to a boundary point converges locally uniformly to
that boundary point. This applies, in particular, to inverse branches taking
values in the canonical basin component.
-/

open Set Filter Topology Metric

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- Holomorphic maps into a bounded regular open domain collapse locally
uniformly when one marked value approaches its frontier. -/
theorem locallyUniformly_const_of_tendsto_frontier
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {U V : Set ℂ} {a x : ℂ}
    (hUb : Bornology.IsBounded U) (hUr : interior (closure U) = U)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (ha : a ∈ V)
    (hd : ∀ n, DifferentiableOn ℂ (F n) V) (hm : ∀ n, MapsTo (F n) V U)
    (hx : x ∈ frontier U) (ht : Tendsto (fun n => F n a) l (𝓝 x)) :
    TendstoLocallyUniformlyOn F (fun _ => x) l V := by
  let G : ι → 𝓒 V := fun n => UniformOnFun.ofFun (compacts V) (F n)
  let Q : Set ℂ → Set ℂ := fun _ => closure U
  have hcomp : IsCompact (𝓑 V Q) := isCompact_𝓑 hVo (fun _ _ => hUb.isCompact_closure)
  have hG : ∀ᶠ n in l, G n ∈ 𝓑 V Q := Eventually.of_forall fun n =>
    ⟨hd n, fun _ hK w hw => subset_closure (hm n (hK.1 hw))⟩
  have hlimits : Tendsto G l (𝓝ˢ {g : 𝓒 V | EqOn g (fun _ => x) V}) := by
    apply hcomp.tendsto_nhdsSet_of_mapClusterPt hG
    intro g hg hcluster
    have hev : Continuous (fun g : 𝓒 V => g a) :=
      (UniformOnFun.uniformContinuous_eval_of_mem ℂ (compacts V)
        (mem_singleton a) ⟨singleton_subset_iff.mpr ha, isCompact_singleton⟩).continuous
    have hca : MapClusterPt (g a) l (fun n => F n a) :=
      hcluster.continuousAt_comp hev.continuousAt
    have hga : g a = x := eq_of_nhds_neBot (hca.clusterPt.mono ht)
    have hgm : g '' V ⊆ closure U := by
      rintro _ ⟨w, hw, rfl⟩
      exact hg.2 {w} ⟨singleton_subset_iff.mpr hw, isCompact_singleton⟩ (mem_singleton w)
    rcases (hg.1.analyticOnNhd hVo).is_constant_or_isOpen hVc with ⟨b, hgb⟩ | hopen
    · intro w hw
      exact (hgb w hw).trans ((hgb a ha).symm.trans hga)
    · have hsub : g '' V ⊆ U := hUr ▸ interior_maximal hgm (hopen V Subset.rfl hVo)
      have hUo : IsOpen U := hUr ▸ isOpen_interior
      exact (hx.2 (hUo.interior_eq.symm ▸ (hga ▸ hsub (mem_image_of_mem g ha)))).elim
  have hmain : Tendsto G l (𝓝 (UniformOnFun.ofFun (compacts V) (fun _ : ℂ => x))) := by
    apply hlimits.mono_right
    apply nhdsSet_le.mpr
    intro g hg
    have hid : TendstoLocallyUniformlyOn (fun f : 𝓒 V => f) g (𝓝 g) V :=
      (tendsto_𝓒_iff hVo).mp tendsto_id
    have hh : Tendsto (id : 𝓒 V → 𝓒 V) (𝓝 g)
        (𝓝 (UniformOnFun.ofFun (compacts V) (fun _ => x))) :=
      (tendsto_𝓒_iff hVo).mpr (hid.congr_right hg)
    simpa only [Filter.tendsto_id'] using hh
  exact (tendsto_𝓒_iff hVo).mp hmain

/-- Specialization to the canonical basin component. No hypothesis about a
Jordan frontier or local boundary connectivity enters this shrinking lemma. -/
theorem basin_maps_collapse_at_frontier (c z a : ℂ) {U V : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) a)
    (hUb : Bornology.IsBounded U) (hVo : IsOpen V) (hVc : IsPreconnected V)
    {b x : ℂ} (hb : b ∈ V) (hx : x ∈ frontier U)
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (F n) V) (hm : ∀ n, MapsTo (F n) V U)
    (ht : Tendsto (fun n => F n b) l (𝓝 x)) :
    TendstoLocallyUniformlyOn F (fun _ => x) l V :=
  locallyUniformly_const_of_tendsto_frontier hUb (interior_closure_basin_component c z a hU)
    hVo hVc hb hd hm hx ht

end Submission.Obl.parabolic_characteristic_component_attachment
