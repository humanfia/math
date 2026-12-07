import Submission.Obl.SphereFlow__Geodesic__myers_length_bound.Expansion
import Submission.Obl.constant_curvature_sphere.ChartMetric

open Bundle Set Filter CovariantDerivative LeanEval.Geometry.SphereTheorem
open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Transition

/-- The change of coordinates from the chart at `p` to the chart at `q`. -/
noncomputable def chartTrans (I : ModelWithCorners ℝ E H) (p q : M) : E → E :=
  extChartAt I q ∘ (extChartAt I p).symm

variable [I.Boundaryless]

/-- Tangent coordinates in two charts differ by the derivative of the chart transition. -/
theorem triv_symmL_eq_fderiv {p q x : M} (hp : x ∈ (chartAt H p).source)
    (hq : x ∈ (chartAt H q).source) (b : E) :
    (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x
        ((trivializationAt E (TangentSpace I) p).symmL ℝ x b) =
      fderiv ℝ (chartTrans I p q) (extChartAt I p x) b := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq,
    TangentBundle.symmL_trivializationAt_eq_core hp]
  change tangentCoordChange I x q x (tangentCoordChange I p x x b) = _
  rw [tangentCoordChange_comp (w := p) (x := x) (y := q) (z := x)
    ⟨⟨by simpa [extChartAt_source] using hp, by simp [extChartAt_source]⟩,
      by simpa [extChartAt_source] using hq⟩, tangentCoordChange_def, I.range_eq_univ,
    fderivWithin_univ]
  rfl

theorem chartTrans_apply {p q x : M} (hp : x ∈ (chartAt H p).source) :
    chartTrans I p q (extChartAt I p x) = extChartAt I q x := by
  simp only [chartTrans, Function.comp_apply]
  rw [(extChartAt I p).left_inv (by simpa [extChartAt_source] using hp)]

/-- The domain of the chart transition from `p` to `q`, in the coordinates of `p`. -/
noncomputable def transDom (I : ModelWithCorners ℝ E H) (p q : M) : Set E :=
  (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' (chartAt H q).source

theorem isOpen_transDom (p q : M) : IsOpen (transDom I p q) := by
  have := (continuousOn_extChartAt_symm (I := I) p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) (isOpen_extChartAt_source (I := I) q)
  simpa [transDom, extChartAt_source] using this

theorem contDiffAt_chartTrans {p q : M} {z : E} (hz : z ∈ transDom I p q) :
    ContDiffAt ℝ ∞ (chartTrans I p q) z := by
  have hmem : z ∈ ((extChartAt I p).symm ≫ extChartAt I q).source := by
    simp only [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage]
    exact ⟨hz.1, by simpa [extChartAt_source] using hz.2⟩
  have hopen : IsOpen ((extChartAt I p).symm ≫ extChartAt I q).source := by
    simp only [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p)
      (isOpen_extChartAt_source q)
  exact (contDiffOn_ext_coord_change (I := I) (n := ∞) q p).contDiffAt (hopen.mem_nhds hmem)

end Transition

section Connection

variable [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  (A : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative A ∞]

/-- Transformation law of the Christoffel coefficients under a change of chart. -/
theorem gammaInChart_trans {p q : M} {z : E} (hz : z ∈ transDom I p q) (a b : E) :
    gammaInChart A q (chartTrans I p q z) (fderiv ℝ (chartTrans I p q) z a)
        (fderiv ℝ (chartTrans I p q) z b) =
      fderiv ℝ (chartTrans I p q) z (gammaInChart A p z a b) -
        fderiv ℝ (fderiv ℝ (chartTrans I p q)) z a b := by
  set x := (extChartAt I p).symm z with hxdef
  have hxp : x ∈ domain (I := I) p := by
    simpa only [domain_eq, extChartAt_source] using (extChartAt I p).map_target hz.1
  have hxq : x ∈ domain (I := I) q := by rw [domain_eq]; exact hz.2
  have hpx : extChartAt I p x = z := (extChartAt I p).right_inv hz.1
  set Y : ∀ y : M, TangentSpace I y := lift p (fun _ ↦ b) with hY
  have hYs : ContMDiffAt I I.tangent ∞ (T% Y) x :=
    (contMDiffOn_lift_const (I := I) p b).contMDiffAt ((open_domain (I := I) p).mem_nhds hxp)
  set w : TangentSpace I x := lift p (fun _ ↦ a) x with hw
  have hcov := coord_cov A q hxq (hYs.mdifferentiableAt (by simp)) w
  have hL : (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x (A Y x w) =
      fderiv ℝ (chartTrans I p q) z (gammaInChart A p z a b) := by
    have hg := gamma_apply A p hxp a b
    have h1 : A Y x w = (trivializationAt E (TangentSpace I) p).symmL ℝ x (gamma A p x a b) := by
      rw [hg]
      simp only [coord]
      exact ((trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hxp _).symm
    rw [h1, triv_symmL_eq_fderiv hxp hxq, hpx, ← gammaInChart_apply A p hxp, hpx]
  have hwq : (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x w =
      fderiv ℝ (chartTrans I p q) z a := by
    rw [hw]; simp only [lift]; rw [triv_symmL_eq_fderiv hxp hxq, hpx]
  have hYq : coord q Y x = fderiv ℝ (chartTrans I p q) z b := by
    simp only [coord, hY, lift]; rw [triv_symmL_eq_fderiv hxp hxq, hpx]
  have hD : mvfderiv I (coord q Y) x w = fderiv ℝ (fderiv ℝ (chartTrans I p q)) z a b := by
    have hcm : MDifferentiableAt I 𝓘(ℝ, E) (coord q Y) x :=
      ((contMDiffAt_coord_iff q hxq).mpr ((contMDiffOn_lift_const (I := I) p b).contMDiffAt
        ((open_domain (I := I) p).mem_nhds hxp))).mdifferentiableAt (by simp)
    rw [hw, mvfderiv_lift_const p hxp hcm, hpx]
    have he : (coord q Y ∘ (extChartAt I p).symm) =ᶠ[𝓝 z]
        (fun z' ↦ fderiv ℝ (chartTrans I p q) z' b) := by
      filter_upwards [(isOpen_transDom (I := I) p q).mem_nhds hz] with z' hz'
      have hx'p : (extChartAt I p).symm z' ∈ (chartAt H p).source := by
        simpa only [extChartAt_source] using (extChartAt I p).map_target hz'.1
      simp only [Function.comp_apply, coord, hY, lift]
      rw [triv_symmL_eq_fderiv hx'p hz'.2, (extChartAt I p).right_inv hz'.1]
    rw [he.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (chartTrans I p q)) z :=
      ((contDiffAt_chartTrans hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero
    rw [fderiv_clm_apply hdiff (differentiableAt_const b)]
    simp
  have hq' : gamma A q x = gammaInChart A q (chartTrans I p q z) := by
    rw [← gammaInChart_apply A q hxq, ← hpx, chartTrans_apply hxp]
  rw [hL, hD, hwq, hYq, hq'] at hcov
  rw [hcov]
  abel

end Connection

section Curves

variable [I.Boundaryless]

/-- Coordinate velocity is carried to the tangent velocity by the inverse chart. -/
theorem mfderiv_chart_symm_comp (p : M) {y : ℝ → E} {v : E} {t : ℝ}
    (hz : y t ∈ (extChartAt I p).target) (hy : HasDerivAt y v t) :
    mfderiv 𝓘(ℝ) I ((extChartAt I p).symm ∘ y) t 1 =
      lift (I := I) p (fun _ ↦ v) ((extChartAt I p).symm (y t)) := by
  have hφ : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (y t) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := 1) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).mdifferentiableAt (by simp)
  have hy' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) y t :=
    mdifferentiableAt_iff_differentiableAt.mpr hy.differentiableAt
  have hv : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) y t 1 = v := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ y t 1 = v
    simpa using congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) hy.hasFDerivAt.fderiv
  rw [mfderiv_comp t hφ hy', ContinuousLinearMap.comp_apply, hv]
  have hyp : (extChartAt I p).symm (y t) ∈ (chartAt H p).source := by
    simpa only [extChartAt_source] using (extChartAt I p).map_target hz
  unfold lift triv
  rw [TangentBundle.symmL_trivializationAt hyp, I.range_eq_univ, mfderivWithin_univ,
    (extChartAt I p).right_inv hz]
  rfl

/-- The velocity of a curve, written in a chart. -/
theorem mfderiv_curve_eq_lift (p : M) {γ : ℝ → M} {t : ℝ} (hγ : ContinuousAt γ t)
    (ht : γ t ∈ (chartAt H p).source) {v : E}
    (hy : HasDerivAt (fun τ ↦ extChartAt I p (γ τ)) v t) :
    mfderiv 𝓘(ℝ) I γ t 1 = lift (I := I) p (fun _ ↦ v) (γ t) := by
  have he : γ =ᶠ[𝓝 t] ((extChartAt I p).symm ∘ (fun τ ↦ extChartAt I p (γ τ))) := by
    filter_upwards [hγ.preimage_mem_nhds ((chartAt H p).open_source.mem_nhds ht)] with τ hτ
    simp only [Function.comp_apply]
    have hτ' : γ τ ∈ (chartAt H p).source := hτ
    rw [(extChartAt I p).left_inv (by simpa only [extChartAt_source] using hτ')]
  have hz : extChartAt I p (γ t) ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source (by simpa only [extChartAt_source] using ht)
  have h1 := mfderiv_chart_symm_comp (I := I) p hz hy
  rw [he.mfderiv_eq]
  change mfderiv 𝓘(ℝ) I ((extChartAt I p).symm ∘ (fun τ ↦ extChartAt I p (γ τ))) t 1 = _
  rw [h1, (extChartAt I p).left_inv (by simpa only [extChartAt_source] using ht)]

/-- Lifting coordinates through two charts. -/
theorem lift_chartTrans {p q : M} {z : E} (hz : z ∈ transDom I p q) (a : E) :
    lift (I := I) q (fun _ ↦ fderiv ℝ (chartTrans I p q) z a) ((extChartAt I p).symm z) =
      lift (I := I) p (fun _ ↦ a) ((extChartAt I p).symm z) := by
  have hxp : (extChartAt I p).symm z ∈ (chartAt H p).source := by
    simpa only [extChartAt_source] using (extChartAt I p).map_target hz.1
  have hpx : extChartAt I p ((extChartAt I p).symm z) = z := (extChartAt I p).right_inv hz.1
  simp only [lift]
  rw [← hpx, ← triv_symmL_eq_fderiv hxp hz.2, hpx]
  exact (trivializationAt E (TangentSpace I) q).symmL_continuousLinearMapAt hz.2 _

end Curves

section Metric

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem inner_lift_eq (p : M) {x : M} (hx : x ∈ domain (I := I) p) (a b : E) :
    inner ℝ (lift (I := I) p (fun _ ↦ a) x) (lift (I := I) p (fun _ ↦ b) x) =
      metricInChart (I := I) p (extChartAt I p x) a b := by
  rw [metricInChart_apply p hx]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The coordinate metric is invariant under a change of chart. -/
theorem metricInChart_trans {p q : M} {z : E} (hz : z ∈ transDom I p q) (a b : E) :
    metricInChart (I := I) q (chartTrans I p q z) (fderiv ℝ (chartTrans I p q) z a)
        (fderiv ℝ (chartTrans I p q) z b) = metricInChart (I := I) p z a b := by
  have hxp : (extChartAt I p).symm z ∈ domain (I := I) p := by
    simpa only [domain_eq, extChartAt_source] using (extChartAt I p).map_target hz.1
  have hxq : (extChartAt I p).symm z ∈ domain (I := I) q := by rw [domain_eq]; exact hz.2
  have hpx : extChartAt I p ((extChartAt I p).symm z) = z := (extChartAt I p).right_inv hz.1
  have hq : chartTrans I p q z = extChartAt I q ((extChartAt I p).symm z) := rfl
  rw [hq, ← inner_lift_eq q hxq, lift_chartTrans hz, lift_chartTrans hz, inner_lift_eq p hxp, hpx]

set_option synthInstance.maxHeartbeats 400000 in
/-- Differentiating a bilinear-map-valued function after evaluation. -/
theorem fderiv_apply₂ {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {Γ : E → E →L[ℝ] E →L[ℝ] G'} {z : E} (hΓ : DifferentiableAt ℝ Γ z) (k v w : E) :
    fderiv ℝ (fun y ↦ Γ y k v) z w = fderiv ℝ Γ z w k v := by
  rw [fderiv_clm_apply (hΓ.clm_apply (differentiableAt_const k)) (differentiableAt_const v),
    fderiv_clm_apply hΓ (differentiableAt_const k)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]

variable [CompleteSpace E] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (A : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The coordinate metric and Christoffel coefficients of a chart satisfy the hypotheses of
the energy expansion. -/
theorem coordData_chart [ContMDiffCovariantDerivative A ∞] (htor : A.torsion = 0)
    (hmet : IsMetricCompatible A) (p : M) :
    CoordData (extChartAt I p).target (metricInChart (I := I) p) (gammaInChart A p) where
  isOpen := isOpen_extChartAt_target p
  contDiffG := (contDiffOn_metricInChart p).of_le (by simp)
  contDiffΓ := (contDiffOn_gammaInChart A p).of_le (by simp)
  compat := by
    intro z hz w u v
    have hg : DifferentiableAt ℝ (metricInChart (I := I) p) z :=
      ((contDiffOn_metricInChart p).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
    rw [← fderiv_apply₂ hg u v w]
    exact metricInChart_compatible A hmet p hz w u v
  symmG := fun z _ u v ↦ metric_symm p _ u v
  symmΓ := by
    intro z hz u v
    have hx : (extChartAt I p).symm z ∈ domain (I := I) p := by
      simpa only [domain_eq, extChartAt_source] using (extChartAt I p).map_target hz
    exact gamma_symmetric A htor p hx u v

/-- A sectional-curvature expression of two global fields, computed in a chart. -/
theorem inner_curv_eq [ContMDiffCovariantDerivative A ∞] (p : M) {x : M}
    (hx : x ∈ domain (I := I) p) {u w : E} {X Y : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hXe : ∀ᶠ y in 𝓝 x, X y = lift (I := I) p (fun _ ↦ u) y)
    (hYe : ∀ᶠ y in 𝓝 x, Y y = lift (I := I) p (fun _ ↦ w) y) :
    inner ℝ (curv A X Y Y x) (X x) = metricInChart (I := I) p (extChartAt I p x)
      (curvC (gammaInChart A p) (extChartAt I p x) u w w) u := by
  have hc := curv_congr_germ_on A (open_domain (I := I) p) hx hX.contMDiffOn
    (contMDiffOn_lift_const p u) hY.contMDiffOn (contMDiffOn_lift_const p w) hY.contMDiffOn
    (contMDiffOn_lift_const p w) hXe hYe hYe
  rw [hc, hXe.self_of_nhds]
  set Z := curv A (lift (I := I) p (fun _ ↦ u)) (lift (I := I) p (fun _ ↦ w))
    (lift (I := I) p (fun _ ↦ w)) with hZ
  rw [← lift_coord p Z hx]
  change inner ℝ (lift (I := I) p (fun _ ↦ coord p Z x) x) (lift (I := I) p (fun _ ↦ u) x) = _
  rw [inner_lift_eq p hx, hZ, coord_curv_lift A p hx u w w]
  have hzt : extChartAt I p x ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source (by simpa only [extChartAt_source, domain_eq] using hx)
  have hΓ : DifferentiableAt ℝ (gammaInChart A p) (extChartAt I p x) :=
    ((contDiffOn_gammaInChart A p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hzt)).differentiableAt (by simp)
  rw [fderiv_apply₂ hΓ, fderiv_apply₂ hΓ, ← gammaInChart_apply A p hx]
  rfl

end Metric



end Submission.Obl.SphereFlow__Geodesic__myers_length_bound
