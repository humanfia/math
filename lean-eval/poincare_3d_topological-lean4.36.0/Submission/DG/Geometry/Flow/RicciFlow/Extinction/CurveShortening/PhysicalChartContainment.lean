-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/ChartContainment.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalChartContainment.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Submission.DG.Topology.FirstExit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.PhysicalCoordinates

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/ChartContainment.lean ======
section


open Set MeasureTheory

namespace OpenPartialHomeomorph

variable {X E : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mapsTo_image_closedBall_of_integral_bound_from_left (e : OpenPartialHomeomorph X E)
    {γ : ℝ → X} {a b R : ℝ} {v : ℝ → ℝ} (hab : a ≤ b) (hR : 0 < R)
    (hγ : ContinuousOn γ (Icc a b)) (hstart : γ a ∈ e.source)
    (hcompact : IsCompact (Metric.closedBall (e (γ a)) R))
    (hsub : Metric.closedBall (e (γ a)) R ⊆ e.target)
    (hfd : ∀ t ∈ Ioo a b, γ t ∈ e.source → DifferentiableAt ℝ (e ∘ γ) t)
    (hv : IntervalIntegrable v volume a b) (hvn : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hbound : ∀ t ∈ Ioo a b, γ t ∈ e.symm '' Metric.closedBall (e (γ a)) R →
      ‖deriv (e ∘ γ) t‖ ≤ v t)
    (hlen : ∫ t in a..b, v t < R) :
    MapsTo γ (Icc a b) (e.symm '' Metric.closedBall (e (γ a)) R) := by
  let K := e.symm '' Metric.closedBall (e (γ a)) R
  have hK : IsClosed K := (hcompact.image_of_continuousOn
    (e.symm.continuousOn.mono hsub)).isClosed
  have hKs : K ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hsub hy)
  have hOpen : IsOpen (e.symm '' Metric.ball (e (γ a)) R) :=
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hsub)
  have hzero : γ a ∈ interior K := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset
      (hOpen.mem_nhds ⟨e (γ a), Metric.mem_ball_self hR, e.left_inv hstart⟩)
      (Set.image_mono Metric.ball_subset_closedBall)
  intro y hy
  by_contra hyK
  have hay : a < y := by
    refine lt_of_le_of_ne hy.1 ?_
    intro heq
    exact hyK (heq ▸ interior_subset hzero)
  have hγshift : ContinuousOn (fun s => γ (a + s)) (Icc 0 (y - a)) := by
    apply hγ.comp (continuous_const.add continuous_id).continuousOn
    intro s hs
    change a + s ∈ Icc a b
    constructor <;> linarith only [hs.1, hs.2, hy.2]
  obtain ⟨τ, hτ, hstay, hfront⟩ := DifferentialGeometry.exists_first_exit_frontier hK
    (sub_pos.mpr hay) hγshift (by simpa using hzero)
    (by simpa only [K, show a + (y - a) = y by ring] using hyK)
  have hτa : a ≤ a + τ := by linarith only [hτ.1]
  have hτb : a + τ ≤ b := by linarith only [hτ.2, hy.2]
  have hstay' (s : ℝ) (hs : s ∈ Icc a (a + τ)) : γ s ∈ K := by
    have h := hstay (s - a) (by constructor <;> linarith only [hs.1, hs.2])
    simpa only [add_sub_cancel] using h
  have hτK : γ (a + τ) ∈ K := by
    exact hstay' _ ⟨hτa, le_rfl⟩
  obtain ⟨w, hw, hweq⟩ := hτK
  have hwnot : w ∉ Metric.ball (e (γ a)) R := by
    intro hwball
    have hwint : e.symm w ∈ interior K := by
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset (hOpen.mem_nhds ⟨w, hwball, rfl⟩)
        (Set.image_mono Metric.ball_subset_closedBall)
    exact (mem_frontier_iff_notMem_interior (hstay' _ ⟨hτa, le_rfl⟩)).mp hfront (hweq ▸ hwint)
  have hint : IntervalIntegrable v volume a (a + τ) := by
    apply hv.mono_set
    rw [uIcc_of_le hab, uIcc_of_le hτa]
    exact Icc_subset_Icc le_rfl hτb
  have hfc : ContinuousOn (e ∘ γ) (Icc a (a + τ)) :=
    e.continuousOn.comp (hγ.mono (Icc_subset_Icc le_rfl hτb))
      (fun s hs => hKs (hstay' s hs))
  have hfd' : DifferentiableOn ℝ (e ∘ γ) (Ioo a (a + τ)) := by
    intro s hs
    exact (hfd s ⟨hs.1, hs.2.trans_le hτb⟩
      (hKs (hstay' s (Ioo_subset_Icc_self hs)))).differentiableWithinAt
  have hn := norm_sub_le_integral_of_norm_deriv_le_of_le hτa hfc hfd'
    (ae_of_all _ (fun s hs => hbound s ⟨hs.1, hs.2.trans_le hτb⟩
      (hstay' s (Ioo_subset_Icc_self hs)))) hint
  have hni : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc a b)] v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hvn s (Ioc_subset_Icc_self hs)
  have hlen' := (hn.trans (intervalIntegral.integral_mono_interval le_rfl hτa hτb hni hv)).trans_lt hlen
  have hew : e (γ (a + τ)) = w := by rw [← hweq, e.right_inv (hsub hw)]
  apply hwnot
  simpa only [Metric.mem_ball, dist_eq_norm, Function.comp_apply, hew] using hlen'

theorem mapsTo_image_closedBall_of_integral_bound_of_mem_Icc (e : OpenPartialHomeomorph X E)
    {γ : ℝ → X} {a b x R : ℝ} {v : ℝ → ℝ} (hx : x ∈ Icc a b) (hR : 0 < R)
    (hγ : ContinuousOn γ (Icc a b)) (hstart : γ x ∈ e.source)
    (hcompact : IsCompact (Metric.closedBall (e (γ x)) R))
    (hsub : Metric.closedBall (e (γ x)) R ⊆ e.target)
    (hfd : ∀ t ∈ Ioo a b, γ t ∈ e.source → DifferentiableAt ℝ (e ∘ γ) t)
    (hv : IntervalIntegrable v volume a b) (hvn : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hbound : ∀ t ∈ Ioo a b, γ t ∈ e.symm '' Metric.closedBall (e (γ x)) R →
      ‖deriv (e ∘ γ) t‖ ≤ v t)
    (hlen : ∫ t in a..b, v t < R) :
    MapsTo γ (Icc a b) (e.symm '' Metric.closedBall (e (γ x)) R) := by
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc a b)] v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hvn t (Ioc_subset_Icc_self ht)
  have hvi {p q : ℝ} (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
      IntervalIntegrable v volume p q := by
    apply hv.mono_set
    rw [uIcc_of_le (hx.1.trans hx.2), uIcc_of_le hpq]
    exact Icc_subset_Icc hp hq
  have hfwd : MapsTo γ (Icc x b) (e.symm '' Metric.closedBall (e (γ x)) R) :=
    mapsTo_image_closedBall_of_integral_bound_from_left e hx.2 hR
      (hγ.mono (Icc_subset_Icc hx.1 le_rfl)) hstart hcompact hsub
      (fun t ht hsrc => hfd t ⟨hx.1.trans_lt ht.1, ht.2⟩ hsrc)
      (hvi hx.1 hx.2 le_rfl) (fun t ht => hvn t ⟨hx.1.trans ht.1, ht.2⟩)
      (fun t ht hmem => hbound t ⟨hx.1.trans_lt ht.1, ht.2⟩ hmem)
      ((intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl hn hv).trans_lt hlen)
  have hbwd : MapsTo (fun t => γ (-t)) (Icc (-x) (-a))
      (e.symm '' Metric.closedBall (e (γ x)) R) := by
    have hγn : ContinuousOn (fun t => γ (-t)) (Icc (-x) (-a)) :=
      hγ.comp continuous_neg.continuousOn (fun t ht => ⟨by linarith only [ht.2], by linarith only [ht.1, hx.2]⟩)
    have hin := ((IntervalIntegrable.iff_comp_neg).mp (hvi le_rfl hx.1 hx.2)).symm
    have hh := mapsTo_image_closedBall_of_integral_bound_from_left e (neg_le_neg hx.1) hR hγn
      (by simpa only [neg_neg] using hstart) (by simpa only [neg_neg] using hcompact)
      (by simpa only [neg_neg] using hsub) (v := fun t => v (-t))
      (fun t ht hsrc => by
        have hd := hfd (-t) ⟨by linarith only [ht.2], by linarith only [ht.1, hx.2]⟩ hsrc
        exact hd.comp t differentiableAt_id.neg) hin
      (fun t ht => hvn (-t) ⟨by linarith only [ht.2], by linarith only [ht.1, hx.2]⟩)
      (fun t ht hmem => by
        change ‖deriv (fun z => (e ∘ γ) (-z)) t‖ ≤ v (-t)
        rw [deriv_comp_neg, norm_neg]
        exact hbound (-t) ⟨by linarith only [ht.2], by linarith only [ht.1, hx.2]⟩
          (by simpa only [neg_neg] using hmem)) (by
        rw [intervalIntegral.integral_comp_neg, neg_neg, neg_neg]
        exact (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 hn hv).trans_lt hlen)
    simpa only [neg_neg] using hh
  intro t ht
  rcases le_total x t with hxt | htx
  · exact hfwd ⟨hxt, ht.2⟩
  · simpa only [neg_neg] using hbwd ⟨neg_le_neg htx, neg_le_neg ht.1⟩


theorem mapsTo_image_closedBall_of_integral_bound (e : OpenPartialHomeomorph X E)
    {γ : ℝ → X} {a b R : ℝ} {v : ℝ → ℝ} (hab : a ≤ b) (hR : 0 < R)
    (hγ : ContinuousOn γ (Icc a b)) (hstart : γ a ∈ e.source)
    (hcompact : IsCompact (Metric.closedBall (e (γ a)) R))
    (hsub : Metric.closedBall (e (γ a)) R ⊆ e.target)
    (hfd : ∀ t ∈ Ioo a b, γ t ∈ e.source → DifferentiableAt ℝ (e ∘ γ) t)
    (hv : IntervalIntegrable v volume a b) (hvn : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hbound : ∀ t ∈ Ioo a b, γ t ∈ e.symm '' Metric.closedBall (e (γ a)) R →
      ‖deriv (e ∘ γ) t‖ ≤ v t)
    (hlen : ∫ t in a..b, v t < R) :
    MapsTo γ (Icc a b) (e.symm '' Metric.closedBall (e (γ a)) R) :=
  e.mapsTo_image_closedBall_of_integral_bound_of_mem_Icc ⟨le_rfl, hab⟩ hR hγ hstart
    hcompact hsub hfd hv hvn hbound hlen

end OpenPartialHomeomorph
end
-- ====== end DifferentialGeometry/Analysis/Calculus/ChartContainment.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalChartContainment.lean ======
section


noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem physicalLift_mem_chart_closedBall_and_displacement_le (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.IsSolutionOn g lambda J) {s u C K R : ℝ}
    (hsu : s ≤ u) (hinterval : Icc s u ⊆ J) (hC : 0 ≤ C) (hK : 0 ≤ K) (hR : 0 < R)
    (A : (E × ℝ) ≃L[ℝ] F) (β : M × ℝ) (x : ℝ) :
    let γ := fun τ => c.physicalLift lambda x τ
    let e := (chartAt (ModelProd H ℝ) β).transHomeomorph
      (((I.prod 𝓘(ℝ, ℝ)).toHomeomorph).trans A.toHomeomorph)
    let V := e.symm '' Metric.closedBall (e (γ s)) R
    γ s ∈ e.source →
    Metric.closedBall (e (γ s)) R ⊆ e.target →
    (∀ τ ∈ Ioo s u, γ τ ∈ V → ∀ v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ τ),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ τ) v)‖ ≤ C * Real.sqrt ((coverProductMetric (g τ) 1 zero_lt_one).inner (γ τ) v v)) →
    (∀ τ ∈ Ioo s u, γ τ ∈ V → c.curvatureSq g lambda x τ ≤ K / (τ - s)) →
    2 * C * Real.sqrt (K * (u - s)) < R →
    MapsTo γ (Icc s u) V ∧ ∀ τ ∈ Icc s u,
      ‖e (γ τ) - e (γ s)‖ ≤ 2 * C * Real.sqrt (K * (τ - s)) := by
  dsimp only
  intro hstart htarget hupper hcurv hsmall
  let γ := fun τ => c.physicalLift lambda x τ
  let e := (chartAt (ModelProd H ℝ) β).transHomeomorph
    (((I.prod 𝓘(ℝ, ℝ)).toHomeomorph).trans A.toHomeomorph)
  let V := e.symm '' Metric.closedBall (e (γ s)) R
  let v := fun τ => C * Real.sqrt K * (τ - s) ^ (-(1 / 2 : ℝ))
  have hVs : V ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (htarget hy)
  have hγ : ContinuousOn γ (Icc s u) := by
    apply ContinuousOn.mono (s := J) ?_ hinterval
    exact (c.projection.time_slice_contMDiffOn J hc.smooth.1 x).continuousOn.prodMk
      (continuousOn_const.mul ((hc.smooth.2.comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun τ hτ => ⟨mem_univ x, hτ⟩)).continuousOn))
  have hnhds (τ : ℝ) (hτ : τ ∈ Ioo s u) : J ∈ 𝓝 τ :=
    mem_of_superset (Icc_mem_nhds hτ.1 hτ.2) hinterval
  have hfd (τ : ℝ) (hτ : τ ∈ Ioo s u) (hβ : γ τ ∈ e.source) :
      DifferentiableAt ℝ (e ∘ γ) τ := by
    have hh := c.contDiffWithinAt_physical_chart lambda hc.smooth A.toContinuousLinearMap β x τ
      (hinterval (Ioo_subset_Icc_self hτ)) hβ
    have hh' : ContDiffWithinAt ℝ ∞ (e ∘ γ) J τ :=
      hh.comp (f := fun σ : ℝ => (x, σ)) τ
        (contDiffWithinAt_const.prodMk contDiffWithinAt_id) (fun σ hσ => ⟨mem_univ x, hσ⟩)
    exact (hh'.contDiffAt (hnhds τ hτ)).differentiableAt (by simp)
  have hv (t : ℝ) : IntervalIntegrable v volume s t := by
    have hh := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - s)
      (by norm_num : -1 < -(1 / 2 : ℝ))).comp_sub_right s
    exact (show IntervalIntegrable (fun τ => (τ - s) ^ (-(1 / 2 : ℝ))) volume s t from
      (by simpa only [zero_add, sub_add_cancel] using hh)).const_mul (C * Real.sqrt K)
  have hvn (τ : ℝ) (hτ : τ ∈ Icc s u) : 0 ≤ v τ := by
    exact mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg K))
      (Real.rpow_nonneg (sub_nonneg.mpr hτ.1) _)
  have hvint (t : ℝ) : (∫ τ in s..t, v τ) = 2 * C * Real.sqrt (K * (t - s)) := by
    change (∫ τ in s..t, C * Real.sqrt K * (τ - s) ^ (-(1 / 2 : ℝ))) = _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun z : ℝ => z ^ (-(1 / 2 : ℝ))) s,
      sub_self, integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
    norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hK]
    ring
  have hb (τ : ℝ) (hτ : τ ∈ Ioo s u) (hV : γ τ ∈ V) : ‖deriv (e ∘ γ) τ‖ ≤ v τ := by
    have hh := c.norm_physical_chart_time_derivative_le g lambda hlambda hc A.toContinuousLinearMap β x τ
      (hinterval (Ioo_subset_Icc_self hτ)) (uniqueDiffWithinAt_of_mem_nhds (hnhds τ hτ))
      (hVs hV) (hupper τ hτ hV)
    rw [derivWithin_of_mem_nhds (hnhds τ hτ)] at hh
    refine hh.trans ?_
    change C * Real.sqrt (c.curvatureSq g lambda x τ) ≤ v τ
    calc
      C * Real.sqrt (c.curvatureSq g lambda x τ) ≤ C * Real.sqrt (K / (τ - s)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hcurv τ hτ hV)) hC
      _ = v τ := by
        dsimp only [v]
        rw [Real.sqrt_div hK, Real.rpow_neg (sub_nonneg.mpr hτ.1.le), ← Real.sqrt_eq_rpow]
        ring
  let : FiniteDimensional ℝ F := FiniteDimensional.of_injective A.symm.toLinearMap A.symm.injective
  let : ProperSpace F := FiniteDimensional.proper ℝ F
  have hstay : MapsTo γ (Icc s u) V :=
    e.mapsTo_image_closedBall_of_integral_bound hsu hR hγ hstart (isCompact_closedBall _ _)
      htarget hfd (hv u) hvn hb ((hvint u).trans_lt hsmall)
  refine ⟨hstay, ?_⟩
  intro t ht
  have hsub : Icc s t ⊆ Icc s u := Icc_subset_Icc le_rfl ht.2
  have hcont : ContinuousOn (e ∘ γ) (Icc s t) :=
    e.continuousOn.comp (hγ.mono hsub) (fun τ hτ => hVs (hstay (hsub hτ)))
  have hdiff : DifferentiableOn ℝ (e ∘ γ) (Ioo s t) := by
    intro τ hτ
    exact (hfd τ ⟨hτ.1, hτ.2.trans_le ht.2⟩
      (hVs (hstay (hsub (Ioo_subset_Icc_self hτ))))).differentiableWithinAt
  exact (norm_sub_le_integral_of_norm_deriv_le_of_le ht.1 hcont hdiff
    (ae_of_all _ (fun τ hτ => hb τ ⟨hτ.1, hτ.2.trans_le ht.2⟩
      (hstay (hsub (Ioo_subset_Icc_self hτ))))) (hv t)).trans_eq (hvint t)

theorem physicalLift_arc_mem_chart_closedBall_and_displacement_le (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {p q x t C R : ℝ} (hx : x ∈ Icc p q) (ht : t ∈ J) (hC : 0 ≤ C) (hR : 0 < R)
    (A : (E × ℝ) ≃L[ℝ] F) (β : M × ℝ) :
    let γ := fun y => c.physicalLift lambda y t
    let e := (chartAt (ModelProd H ℝ) β).transHomeomorph
      (((I.prod 𝓘(ℝ, ℝ)).toHomeomorph).trans A.toHomeomorph)
    let V := e.symm '' Metric.closedBall (e (γ x)) R
    γ x ∈ e.source →
    Metric.closedBall (e (γ x)) R ⊆ e.target →
    (∀ y ∈ Ioo p q, γ y ∈ V → ∀ v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ y),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ y) v)‖ ≤ C * Real.sqrt ((coverProductMetric (g t) 1 zero_lt_one).inner (γ y) v v)) →
    C * c.arcLength g lambda p q t < R →
    MapsTo γ (Icc p q) V ∧ ∀ y ∈ Icc p q, ∀ z ∈ Icc p q,
      ‖e (γ y) - e (γ z)‖ ≤ C * c.arcLength g lambda p q t := by
  dsimp only
  intro hstart htarget hupper hsmall
  let γ := fun y => c.physicalLift lambda y t
  let e := (chartAt (ModelProd H ℝ) β).transHomeomorph
    (((I.prod 𝓘(ℝ, ℝ)).toHomeomorph).trans A.toHomeomorph)
  let V := e.symm '' Metric.closedBall (e (γ x)) R
  let v := fun y => C * c.speed g lambda y t
  have hpq : p ≤ q := hx.1.trans hx.2
  have hVs : V ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (htarget hw)
  have hγ : Continuous γ := by
    have hh := (c.coverLift_space_contMDiff hc t ht).continuous
    exact hh.fst.prodMk (continuous_const.mul hh.snd)
  have hfd (y : ℝ) (hβ : γ y ∈ e.source) : DifferentiableAt ℝ (e ∘ γ) y := by
    have hh := c.contDiffWithinAt_physical_chart lambda hc A.toContinuousLinearMap β y t ht hβ
    have hh' : ContDiffAt ℝ ∞ (e ∘ γ) y := by
      apply contDiffWithinAt_univ.mp
      exact hh.comp (f := fun z : ℝ => (z, t)) y
        (contDiffWithinAt_id.prodMk contDiffWithinAt_const) (fun z _ => ⟨mem_univ z, ht⟩)
    exact hh'.differentiableAt (by simp)
  have hv : IntervalIntegrable v volume p q :=
    (((c.speed_contDiff_of_immersedOn g lambda hlambda hc hi t ht).continuous).const_mul C).intervalIntegrable _ _
  have hvn (y : ℝ) : 0 ≤ v y := mul_nonneg hC (c.speed_nonneg g lambda y t)
  have hvint : (∫ y in p..q, v y) = C * c.arcLength g lambda p q t :=
    intervalIntegral.integral_const_mul _ _
  have hb (y : ℝ) (hy : y ∈ Ioo p q) (hV : γ y ∈ V) : ‖deriv (e ∘ γ) y‖ ≤ v y := by
    have hs := c.speed_pos_of_immersedOn g lambda hlambda hi y t ht
    have hh : ‖(c.speed g lambda y t)⁻¹ • deriv (e ∘ γ) y‖ ≤ C :=
      c.norm_physical_chart_arclength_derivative_le g lambda hlambda hc hi A.toContinuousLinearMap
        β y t ht (hVs hV) (hupper y hy hV)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)] at hh
    calc
      ‖deriv (e ∘ γ) y‖ = c.speed g lambda y t * ((c.speed g lambda y t)⁻¹ * ‖deriv (e ∘ γ) y‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      _ ≤ c.speed g lambda y t * C := mul_le_mul_of_nonneg_left hh hs.le
      _ = v y := mul_comm _ _
  let : FiniteDimensional ℝ F := FiniteDimensional.of_injective A.symm.toLinearMap A.symm.injective
  let : ProperSpace F := FiniteDimensional.proper ℝ F
  have hstay : MapsTo γ (Icc p q) V :=
    e.mapsTo_image_closedBall_of_integral_bound_of_mem_Icc hx hR hγ.continuousOn hstart
      (isCompact_closedBall _ _) htarget (fun y _ hβ => hfd y hβ) hv (fun y _ => hvn y) hb
      (hvint.trans_lt hsmall)
  have hordered {y z : ℝ} (hy : y ∈ Icc p q) (hz : z ∈ Icc p q) (hyz : y ≤ z) :
      ‖e (γ z) - e (γ y)‖ ≤ C * c.arcLength g lambda p q t := by
    have hsub : Icc y z ⊆ Icc p q := Icc_subset_Icc hy.1 hz.2
    have hh := c.norm_physical_chart_sub_le_arcLength g lambda hlambda hc hi hyz ht A.toContinuousLinearMap β
      (fun w hw => hVs (hstay (hsub hw)))
      (fun w hw => hupper w ⟨hy.1.trans_lt hw.1, hw.2.trans_le hz.2⟩
        (hstay (hsub (Ioo_subset_Icc_self hw))))
    have hlen : c.arcLength g lambda y z t ≤ c.arcLength g lambda p q t :=
      intervalIntegral.integral_mono_interval hy.1 hyz hz.2
        (ae_of_all _ (fun w => c.speed_nonneg g lambda w t))
        ((c.speed_contDiff_of_immersedOn g lambda hlambda hc hi t ht).continuous.intervalIntegrable p q)
    exact hh.trans (mul_le_mul_of_nonneg_left hlen hC)
  refine ⟨hstay, ?_⟩
  intro y hy z hz
  rcases le_total y z with hyz | hzy
  · rw [norm_sub_rev]
    exact hordered hy hz hyz
  · exact hordered hz hy hzy

theorem physicalLift_arc_mem_chart_closedBall_and_time_displacement_le (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.IsSolutionOn g lambda J) {s u p q x C K R : ℝ}
    (hsu : s ≤ u) (hinterval : Icc s u ⊆ J) (hx : x ∈ Icc p q)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hR : 0 < R) (A : (E × ℝ) ≃L[ℝ] F) (β : M × ℝ) :
    let γ := fun y τ => c.physicalLift lambda y τ
    let e := (chartAt (ModelProd H ℝ) β).transHomeomorph
      (((I.prod 𝓘(ℝ, ℝ)).toHomeomorph).trans A.toHomeomorph)
    let V := e.symm '' Metric.closedBall (e (γ x s)) R
    γ x s ∈ e.source → Metric.closedBall (e (γ x s)) R ⊆ e.target →
    (∀ τ ∈ Icc s u, ∀ z ∈ V, ∀ v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) z,
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ z v)‖ ≤ C * Real.sqrt ((coverProductMetric (g τ) 1 zero_lt_one).inner z v v)) →
    (∀ τ ∈ Ioc s u, ∀ y ∈ Icc p q, c.curvatureSq g lambda y τ ≤ K / (τ - s)) →
    C * c.arcLength g lambda p q s < R / 4 → 2 * C * Real.sqrt (K * (u - s)) < R / 4 →
    (∀ τ ∈ Icc s u, ∀ y ∈ Icc p q, γ y τ ∈ V) ∧
    (∀ τ ∈ Icc s u, ∀ y ∈ Icc p q,
      ‖e (γ y τ) - e (γ y s)‖ ≤ 2 * C * Real.sqrt (K * (τ - s))) := by
  dsimp only
  intro hstart htarget hupper hcurv hsmall hmove
  let γ := fun y τ => c.physicalLift lambda y τ
  let e := (chartAt (ModelProd H ℝ) β).transHomeomorph
    (((I.prod 𝓘(ℝ, ℝ)).toHomeomorph).trans A.toHomeomorph)
  let V := e.symm '' Metric.closedBall (e (γ x s)) R
  let V₀ := e.symm '' Metric.closedBall (e (γ x s)) (R / 4)
  have hR₀ : 0 < R / 4 := by positivity
  have hball₀ : Metric.closedBall (e (γ x s)) (R / 4) ⊆ Metric.closedBall (e (γ x s)) R :=
    Metric.closedBall_subset_closedBall (by linarith only [hR])
  have hV₀ : V₀ ⊆ V := image_mono hball₀
  have hVsource : V ⊆ e.source := by
    rintro z ⟨w, hw, rfl⟩
    exact e.map_target (htarget hw)
  have hs : s ∈ J := hinterval ⟨le_rfl, hsu⟩
  obtain ⟨hinit, hinitdist⟩ := c.physicalLift_arc_mem_chart_closedBall_and_displacement_le
    g lambda hlambda hc.smooth hc.immersed hx hs hC hR₀ A β hstart (hball₀.trans htarget)
    (fun y _ hy => hupper s ⟨le_rfl, hsu⟩ (γ y s) (hV₀ hy)) hsmall
  have hball (y : ℝ) (hy : y ∈ Icc p q) :
      Metric.closedBall (e (γ y s)) (R / 4) ⊆ Metric.closedBall (e (γ x s)) R := by
    apply Metric.closedBall_subset_closedBall'
    have hd := hinitdist y hy x hx
    rw [dist_eq_norm]
    linarith only [hd, hsmall, hR]
  have hpoint (y : ℝ) (hy : y ∈ Icc p q) :
      MapsTo (γ y) (Icc s u) (e.symm '' Metric.closedBall (e (γ y s)) (R / 4)) ∧
        ∀ τ ∈ Icc s u, ‖e (γ y τ) - e (γ y s)‖ ≤ 2 * C * Real.sqrt (K * (τ - s)) := by
    exact c.physicalLift_mem_chart_closedBall_and_displacement_le g lambda hlambda hc hsu hinterval
      hC hK hR₀ A β y (hVsource (hV₀ (hinit hy))) ((hball y hy).trans htarget)
      (fun τ hτ hz => hupper τ (Ioo_subset_Icc_self hτ) (γ y τ) (image_mono (hball y hy) hz))
      (fun τ hτ _ => hcurv τ ⟨hτ.1, hτ.2.le⟩ y hy) hmove
  constructor
  · intro τ hτ y hy
    exact image_mono (hball y hy) ((hpoint y hy).1 hτ)
  · intro τ hτ y hy
    exact (hpoint y hy).2 τ hτ

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalChartContainment.lean ======
