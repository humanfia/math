-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/RadialEmbedding.lean, DifferentialGeometry/Topology/PiecewiseLinear/CrossingFiber.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Topology.PiecewiseLinear.Cone
import Submission.DG.Topology.PiecewiseLinear.HeightLevelLink

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RadialEmbedding.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem eq_of_real_embedding_on_radial_intervals
    {p x y : E} {S U : Set E} (hS : IsRadiallyInjective p S)
    (hx : x ∈ S) (hy : y ∈ S) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : E → ℝ} (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hxU : ∀ t ∈ Icc 0 a, p + t • (x - p) ∈ U)
    (hyU : ∀ t ∈ Icc 0 b, p + t • (y - p) ∈ U)
    (hxpos : f p < f (p + a • (x - p)))
    (hypos : f p < f (p + b • (y - p))) : x = y := by
  let c : ℝ := (f p + min (f (p + a • (x - p))) (f (p + b • (y - p)))) / 2
  have hc : f p < c := by
    have hm := lt_min hxpos hypos
    dsimp [c]
    linarith
  have hcx : c ≤ f (p + a • (x - p)) := by
    have hm := min_le_left (f (p + a • (x - p))) (f (p + b • (y - p)))
    dsimp [c]
    linarith
  have hcy : c ≤ f (p + b • (y - p)) := by
    have hm := min_le_right (f (p + a • (x - p))) (f (p + b • (y - p)))
    dsimp [c]
    linarith
  have hcontx : ContinuousOn (fun t : ℝ => f (p + t • (x - p))) (Icc 0 a) :=
    hf.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hxU
  have hconty : ContinuousOn (fun t : ℝ => f (p + t • (y - p))) (Icc 0 b) :=
    hf.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hyU
  obtain ⟨s, hs, hfs⟩ := isPreconnected_Icc.intermediate_value
    (show (0 : ℝ) ∈ Icc 0 a from ⟨le_rfl, ha.le⟩)
    (show a ∈ Icc 0 a from ⟨ha.le, le_rfl⟩) hcontx
    (show c ∈ Icc (f (p + 0 • (x - p))) (f (p + a • (x - p))) by
      simpa only [zero_smul, add_zero, mem_Icc] using And.intro hc.le hcx)
  obtain ⟨t, ht, hft⟩ := isPreconnected_Icc.intermediate_value
    (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩)
    (show b ∈ Icc 0 b from ⟨hb.le, le_rfl⟩) hconty
    (show c ∈ Icc (f (p + 0 • (y - p))) (f (p + b • (y - p))) by
      simpa only [zero_smul, add_zero, mem_Icc] using And.intro hc.le hcy)
  have hspos : 0 < s := lt_of_le_of_ne hs.1 (by
    intro heq
    have hfc : f p = c := by simpa only [← heq, zero_smul, add_zero] using hfs
    exact hc.ne hfc)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (by
    intro heq
    have hfc : f p = c := by simpa only [← heq, zero_smul, add_zero] using hft
    exact hc.ne hfc)
  exact hS.eq_of_add_smul_eq hx hy hspos htpos
    (hinj (hxU s hs) (hyU t ht) (hfs.trans hft.symm))

theorem IsRadiallyInjective.encard_le_two_of_real_embedding
    {p : E} {S U : Set E} (hS : IsRadiallyInjective p S) (hp : p ∉ S)
    {f : E → ℝ} (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hsegments : ∀ q ∈ S, ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Icc 0 a, p + t • (q - p) ∈ U) :
    S.encard ≤ 2 := by
  classical
  choose a ha hU using fun q : S => hsegments q q.property
  have hne : ∀ q : S, f (p + a q • ((q : E) - p)) ≠ f p := by
    intro q heq
    have hpU : p ∈ U := by simpa only [zero_smul, add_zero] using hU q 0 ⟨le_rfl, (ha q).le⟩
    have hpoint := hinj (hU q (a q) ⟨(ha q).le, le_rfl⟩) hpU heq
    have hsmul : a q • ((q : E) - p) = 0 := by simpa only [add_eq_left] using hpoint
    have hqp : (q : E) = p := sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left (ha q).ne')
    exact hp (hqp ▸ q.property)
  let d : S → Bool := fun q => decide (f p < f (p + a q • ((q : E) - p)))
  have hd : Function.Injective d := by
    intro x y hxy
    have hsign : (f p < f (p + a x • ((x : E) - p))) ↔
        (f p < f (p + a y • ((y : E) - p))) := by
      exact decide_eq_decide.mp hxy
    apply Subtype.ext
    by_cases hxpos : f p < f (p + a x • ((x : E) - p))
    · exact eq_of_real_embedding_on_radial_intervals hS x.property y.property (ha x) (ha y)
        hf hinj (hU x) (hU y) hxpos (hsign.mp hxpos)
    · have hypos := mt hsign.mpr hxpos
      have hxneg := lt_of_le_of_ne (le_of_not_gt hxpos) (hne x)
      have hyneg := lt_of_le_of_ne (le_of_not_gt hypos) (hne y)
      exact eq_of_real_embedding_on_radial_intervals hS x.property y.property (ha x) (ha y)
        hf.neg (neg_injective.comp_injOn hinj) (hU x) (hU y)
        (neg_lt_neg hxneg) (neg_lt_neg hyneg)
  have hcard := ENat.card_le_card_of_injective hd
  simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat,
      ENat.card_coe_set_eq] using hcard

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RadialEmbedding.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CrossingFiber.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCrossingAt.exists_continuousOn_injOn_real_inter
    {A B : Set E} {p : E} (hcross : HasPLCrossingAt A B p) :
    ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ p ∈ U ∧
      ContinuousOn f (U ∩ (A ∩ B)) ∧ InjOn f (U ∩ (A ∩ B)) := by
  obtain ⟨U₀, V, h, P, Q, α, β, hU₀, -, hpU₀, hh, -, -, -, hI, -, -, -, -, hlocal⟩ :=
    hcross
  let R : Submodule ℝ E := P ⊓ Q
  obtain ⟨T, hRT⟩ := Submodule.exists_isCompl R
  let π : E →L[ℝ] R := (R.projectionOnto T hRT).toContinuousLinearMap
  let e : R ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa only [Module.finrank_self] using
      hI)
  have hinj : ∀ {x y : E}, x ∈ R → y ∈ R → e (π x) = e (π y) → x = y := by
    intro x y hx hy hxy
    have heq := e.injective hxy
    change R.projectionOnto T hRT x = R.projectionOnto T hRT y at heq
    rw [R.projectionOnto_apply_of_mem_left hRT hx,
      R.projectionOnto_apply_of_mem_left hRT hy] at heq
    exact congrArg Subtype.val heq
  obtain ⟨N, hNsub, hN, hpN⟩ := mem_nhds_iff.mp hlocal
  refine ⟨U₀ ∩ N, fun x => e (π (h x)), hU₀.inter hN, ⟨hpU₀, hpN⟩, ?_, ?_⟩
  · exact (e.continuous.comp π.continuous).comp_continuousOn
      (hh.isPiecewiseAffineOn.continuousOn.mono (fun _ hx => hx.1.1))
  · intro x hx y hy hxy
    apply hh.bijOn.injOn hx.1.1 hy.1.1
    apply hinj _ _ hxy
    · exact ⟨((hNsub hx.1.2).1.mp hx.2.1).1, ((hNsub hx.1.2).2.mp hx.2.2).1⟩
    · exact ⟨((hNsub hy.1.2).1.mp hy.2.1).1, ((hNsub hy.1.2).2.mp hy.2.2).1⟩

theorem HasPLCrossingAt.encard_geometricLink_le_two
    [DecidableEq E] {A B : Set E} {p : E} (hcross : HasPLCrossingAt A B p)
    (K : Geometry.SimplicialComplex ℝ E)
    (hlocal : ∀ᶠ x in 𝓝 p, x ∈ K.space → x ∈ A ∩ B) :
    (SimplicialComplex.geometricLink K {p}).space.encard ≤ 2 := by
  obtain ⟨U, f, hU, hpU, hf, hinj⟩ := hcross.exists_continuousOn_injOn_real_inter
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp hlocal
  apply (isRadiallyInjective_geometricLink K).encard_le_two_of_real_embedding
    (notMem_geometricLink_space K) hf hinj
  intro q hq
  have hcont : Continuous (fun t : ℝ => p + t • (q - p)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Filter.Tendsto (fun t : ℝ => p + t • (q - p)) (𝓝 0) (𝓝 p) := by
    simpa only [zero_smul, add_zero] using hcont.tendsto 0
  have hnear := htend.eventually_mem ((hU.inter hV).mem_nhds ⟨hpU, hpV⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min (δ / 2) 1, lt_min (by positivity) zero_lt_one, fun t ht => ?_⟩
  have htδ : t < δ := lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (by linarith)
  have ht1 : t ≤ 1 := ht.2.trans (min_le_right _ _)
  have hpoint : p + t • (q - p) ∈ U ∩ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact htδ)
  refine ⟨hpoint.1, hVsub hpoint.2 ?_⟩
  exact mem_convexHull_insert_of_mem_geometricLink_space K hq ht.1 ht1

theorem HasPLCrossingAt.encard_geometricLink_fiber_le_two
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    (hcross : HasPLCrossingAt K.space {x | ℓ x = ℓ p} p) :
    ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p}).encard ≤ 2 := by
  obtain ⟨F, f, -, hFspace, -, hf⟩ := exists_isPLHomeomorphOn_geometricLink_fiber K hp ℓ
  have hbound := hcross.encard_geometricLink_le_two F
    (Filter.Eventually.of_forall fun _ hx => hFspace.subset hx)
  rw [← hf.image_eq, hf.bijOn.injOn.encard_image]
  exact hbound

omit [FiniteDimensional ℝ E] in
theorem geometricLink_fiber_eq_empty_of_isolated
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {p : E} (ℓ : E →ₗ[ℝ] ℝ)
    (hisolated : {p} ∈ 𝓝[K.space ∩ {x | ℓ x = ℓ p}] p) :
    (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro q ⟨hq, hqlevel⟩
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hisolated
  have hcont : Continuous (fun r : ℝ => p + r • (q - p)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Filter.Tendsto (fun r : ℝ => p + r • (q - p)) (𝓝[>] 0) (𝓝 p) := by
    simpa only [zero_smul, add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨r, hrU, hr, hr1⟩ :=
    ((htend.eventually_mem hU).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hpoint : p + r • (q - p) = p := hsub ⟨hrU,
    mem_convexHull_insert_of_mem_geometricLink_space K hq hr.le hr1.le, by
      change ℓ (p + r • (q - p)) = ℓ p
      have hqeq : ℓ q = ℓ p := hqlevel
      rw [map_add, map_smul, smul_eq_mul, map_sub, hqeq, sub_self, mul_zero, add_zero]⟩
  have hsmul : r • (q - p) = 0 := by simpa only [add_eq_left] using hpoint
  have hqp : q = p := sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hr.ne')
  exact notMem_geometricLink_space K (hqp ▸ hq)

theorem encard_geometricLink_fiber_le_two_of_notMem_heightSingularPoints
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    (hregular : p ∉ heightSingularPoints K.space ℓ) :
    ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p}).encard ≤ 2 := by
  by_cases hcross : HasPLCrossingAt K.space {x | ℓ x = ℓ p} p
  · exact hcross.encard_geometricLink_fiber_le_two K hp ℓ
  · have hisolated : {p} ∈ 𝓝[K.space ∩ {x | ℓ x = ℓ p}] p := by
      by_contra hnot
      exact hregular ⟨K.vertices_subset_space hp, hcross, hnot⟩
    rw [geometricLink_fiber_eq_empty_of_isolated K ℓ hisolated, encard_empty]
    exact zero_le

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CrossingFiber.lean ======
