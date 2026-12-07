import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.NormalBasin

/-!
# Shrinking inverse branches at the basin frontier

Inverse branches of high return iterates on a fixed bounded domain form a
bounded holomorphic family, including when their images cross the basin
frontier. Any nonconstant limit would give an open region of uniformly
bounded forward orbits at the marked frontier point. This contradicts the
normality characterization of that frontier.
-/

open Set Filter Topology Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- An orbit segment with bounded last point is bounded throughout, once the
bound is at least the escape radius. -/
lemma norm_iterate_le_of_later_le {c w : ℂ} {M : ℝ} {m n : ℕ}
    (hM : ‖c‖ + 2 ≤ M) (hmn : m ≤ n)
    (hn : ‖(Tantibar c)^[n] w‖ ≤ M) : ‖(Tantibar c)^[m] w‖ ≤ M := by
  by_contra h
  have hlt : M < ‖(Tantibar c)^[m] w‖ := lt_of_not_ge h
  have he := parabolic_characteristic_component_properties.linear_escape
    (hM.trans hlt.le) (n - m)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn] at he
  have hnonneg : (0 : ℝ) ≤ (n - m : ℕ) := Nat.cast_nonneg _
  linarith

/-- The holomorphic-family shrinking principle with bounds on every fixed
forward iterate eventually along the family. -/
theorem locallyUniformly_const_of_eventual_iterate_bounds
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {T : ℂ → ℂ}
    {V : Set ℂ} {a x : ℂ} {M : ℝ}
    (hVo : IsOpen V) (hVc : IsPreconnected V) (ha : a ∈ V)
    (hT : Continuous T) (hd : ∀ i, DifferentiableOn ℂ (F i) V)
    (hb : ∀ i, ∀ w ∈ V, ‖F i w‖ ≤ M)
    (hiter : ∀ m : ℕ, ∀ᶠ i in l, ∀ w ∈ V, ‖T^[m] (F i w)‖ ≤ M)
    (hnormal : ∀ r : ℝ, 0 < r →
      ¬ UniformlyBoundedOn (fun n : ℕ => T^[n]) (ball x r))
    (ht : Tendsto (fun i => F i a) l (𝓝 x)) :
    TendstoLocallyUniformlyOn F (fun _ => x) l V := by
  let G : ι → 𝓒 V := fun i => UniformOnFun.ofFun (compacts V) (F i)
  let Q : Set ℂ → Set ℂ := fun _ => closedBall 0 M
  have hcomp : IsCompact (𝓑 V Q) := isCompact_𝓑 hVo (fun _ _ => isCompact_closedBall _ _)
  have hG : ∀ᶠ i in l, G i ∈ 𝓑 V Q := Eventually.of_forall fun i =>
    ⟨hd i, fun _ hK w hw => mem_closedBall_zero_iff.mpr (hb i w (hK.1 hw))⟩
  have hev (w : ℂ) (hw : w ∈ V) : Continuous (fun g : 𝓒 V => g w) :=
    (UniformOnFun.uniformContinuous_eval_of_mem ℂ (compacts V)
      (mem_singleton w) ⟨singleton_subset_iff.mpr hw, isCompact_singleton⟩).continuous
  have hlimits : Tendsto G l (𝓝ˢ {g : 𝓒 V | EqOn g (fun _ => x) V}) := by
    apply hcomp.tendsto_nhdsSet_of_mapClusterPt hG
    intro g hg hcluster
    have hca : MapClusterPt (g a) l (fun i => F i a) :=
      hcluster.continuousAt_comp (hev a ha).continuousAt
    have hga : g a = x := eq_of_nhds_neBot (hca.clusterPt.mono ht)
    have hbound : ∀ m : ℕ, ∀ w ∈ V, ‖T^[m] (g w)‖ ≤ M := by
      intro m w hw
      have hclosed : IsClosed {q : 𝓒 V | ‖T^[m] (q w)‖ ≤ M} :=
        isClosed_le (((hT.iterate m).comp (hev w hw)).norm) continuous_const
      exact hclosed.mem_of_mapClusterPt hcluster
        ((hiter m).mono fun i hi => hi w hw)
    rcases (hg.1.analyticOnNhd hVo).is_constant_or_isOpen hVc with ⟨b, hgb⟩ | hopen
    · intro w hw
      exact (hgb w hw).trans ((hgb a ha).symm.trans hga)
    · have hxo : g '' V ∈ 𝓝 x := (hopen V Subset.rfl hVo).mem_nhds
        (hga ▸ mem_image_of_mem g ha)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hxo
      apply (hnormal r hr).elim
      intro K hK
      refine ⟨closedBall 0 M, isCompact_closedBall _ _, ?_⟩
      intro m w hw
      obtain ⟨v, hv, rfl⟩ := hball (hK.1 hw)
      exact mem_closedBall_zero_iff.mpr (hbound m v hv)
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

/-- Inverse branches of the return iterates, on a fixed bounded connected open
set, shrink locally uniformly if one marked value approaches the basin frontier.
The branches are not required to take values in the basin. -/
theorem return_inverse_branches_collapse (c z b : ℂ) {U V : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) b)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVb : Bornology.IsBounded V)
    {a x : ℂ} (ha : a ∈ V) (hx : x ∈ frontier U)
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {k : ι → ℕ}
    (hd : ∀ i, DifferentiableOn ℂ (F i) V)
    (hinv : ∀ i, ∀ w ∈ V,
      (parabolic_characteristic_component_properties.returnMap c)^[k i] (F i w) = w)
    (hk : Tendsto k l atTop)
    (ht : Tendsto (fun i => F i a) l (𝓝 x)) :
    TendstoLocallyUniformlyOn F (fun _ => x) l V := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hVb
  let M := max (‖c‖ + 2) B
  have hbound (i : ι) (m : ℕ) (hmn : m ≤ k i) (w : ℂ) (hw : w ∈ V) :
      ‖(parabolic_characteristic_component_properties.returnMap c)^[m] (F i w)‖ ≤ M := by
    rw [parabolic_characteristic_component_properties.returnMap_iterate]
    apply norm_iterate_le_of_later_le (le_max_left _ _) (Nat.mul_le_mul_left 10 hmn)
      (n := 10 * k i)
    rw [← parabolic_characteristic_component_properties.returnMap_iterate, hinv i w hw]
    exact (hB w hw).trans (le_max_right _ _)
  apply locallyUniformly_const_of_eventual_iterate_bounds hVo hVc ha
    (parabolic_characteristic_component_properties.continuous_returnMap c) hd
    (M := M)
  · intro n w hw
    simpa only [Function.iterate_zero, id_eq] using hbound n 0 (Nat.zero_le _) w hw
  · intro m
    exact (hk.eventually (eventually_ge_atTop m)).mono fun i hi w hw => hbound i m hi w hw
  · intro r hr
    exact not_uniformlyBoundedOn_frontier_ball c z b hU hx hr
  · exact ht

/-- Uniform shrinking of every sufficiently deep inverse branch whose marked
value is sufficiently close to a fixed frontier point. -/
theorem uniform_return_inverse_shrinking (c z b : ℂ) {U V K : Set ℂ}
    (hU : U = connectedComponentIn (interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) b)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVb : Bornology.IsBounded V)
    {a x : ℂ} (ha : a ∈ V) (hx : x ∈ frontier U)
    (hK : IsCompact K) (hKV : K ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ δ > (0 : ℝ), ∀ n : ℕ, N ≤ n → ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f V →
      (∀ w ∈ V, (parabolic_characteristic_component_properties.returnMap c)^[n] (f w) = w) →
      dist (f a) x < δ → f '' K ⊆ ball x ε := by
  let I := {q : ℕ × (ℂ → ℂ) // DifferentiableOn ℂ q.2 V ∧
    ∀ w ∈ V, (parabolic_characteristic_component_properties.returnMap c)^[q.1] (q.2 w) = w}
  let depth : I → ℕ := fun q => q.val.1
  let ev : I → ℂ := fun q => q.val.2 a
  let l : Filter I := comap depth atTop ⊓ comap ev (𝓝 x)
  have hk : Tendsto depth l atTop := tendsto_comap.mono_left inf_le_left
  have ht : Tendsto ev l (𝓝 x) := tendsto_comap.mono_left inf_le_right
  have hc := return_inverse_branches_collapse c z b hU hVo hVc hVb ha hx
    (fun q : I => q.property.1) (fun q : I => q.property.2) hk ht
  have hu : TendstoUniformlyOn (fun q : I => q.val.2) (fun _ => x) l K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hc.mono hKV)
  have he := (Metric.tendstoUniformlyOn_iff.mp hu) ε hε
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_inf_iff.mp he
  obtain ⟨A, hA, hAS⟩ := Filter.mem_comap.mp hS
  obtain ⟨N, hN⟩ := eventually_atTop.mp hA
  obtain ⟨B, hB, hBT⟩ := Filter.mem_comap.mp hT
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨N, δ, hδ, fun n hn f hfd hfi hf => ?_⟩
  let q : I := ⟨(n, f), hfd, hfi⟩
  have hqS : q ∈ S := hAS (hN n hn)
  have hqT : q ∈ T := hBT (hδB hf)
  rintro _ ⟨w, hw, rfl⟩
  have hq := hST.symm ▸ (show q ∈ S ∩ T from ⟨hqS, hqT⟩)
  have hh := hq w hw
  simpa only [mem_ball, dist_comm] using hh

end Submission.Obl.parabolic_characteristic_component_attachment
