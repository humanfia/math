import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.CenteredCoordinates
import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.LinearPullback
import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.ChartDisks

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

noncomputable section

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local instance patchNormedGroupBilinearE : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance patchNormedSpaceBilinearE : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance patchNormedGroupBilinear : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance patchNormedSpaceBilinear : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

lemma frameLinear_injective {G : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ a b, G a b = G b a)
    {a b : E} (h₁₁ : G a a = 1) (h₁₂ : G a b = 0) (h₂₂ : G b b = 1) :
    Function.Injective (frameLinear a b) := by
  have h₂₁ : G b a = 0 := (hs b a).trans h₁₂
  have hfst (p : ℝ × ℝ) : G (frameLinear a b p) a = p.1 := by
    simp [frameLinear_apply, map_add, map_smul, h₁₁, h₂₁]
  have hsnd (p : ℝ × ℝ) : G (frameLinear a b p) b = p.2 := by
    simp [frameLinear_apply, map_add, map_smul, h₁₂, h₂₂]
  intro p q hpq
  apply Prod.ext
  · rw [← hfst p, ← hfst q, hpq]
  · rw [← hsnd p, ← hsnd q, hpq]

def normalChartParameter (x : M) (Γ : E →L[ℝ] E →L[ℝ] E)
    (L : (ℝ × ℝ) →L[ℝ] E) (p : ℝ × ℝ) : E :=
  extChartAt I x x + normalCoordinateMap Γ (L p)

def normalChart (x : M) (Γ : E →L[ℝ] E →L[ℝ] E)
    (L : (ℝ × ℝ) →L[ℝ] E) (p : ℝ × ℝ) : M :=
  (extChartAt I x).symm (normalChartParameter (I := I) x Γ L p)

lemma normalChartParameter_zero (x : M) (Γ : E →L[ℝ] E →L[ℝ] E)
    (L : (ℝ × ℝ) →L[ℝ] E) : normalChartParameter (I := I) x Γ L 0 = extChartAt I x x := by
  simp [normalChartParameter, normalCoordinateMap_zero]

lemma normalChartParameter_contDiff (x : M) (Γ : E →L[ℝ] E →L[ℝ] E)
    (L : (ℝ × ℝ) →L[ℝ] E) : ContDiff ℝ ∞ (normalChartParameter (I := I) x Γ L) :=
  contDiff_const.add ((normalCoordinateMap_contDiff Γ).comp L.contDiff)

lemma normalChartParameter_hasFDerivAt (x : M) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hΓ : ∀ a b, Γ a b = Γ b a) (L : (ℝ × ℝ) →L[ℝ] E) (p : ℝ × ℝ) :
    HasFDerivAt (normalChartParameter (I := I) x Γ L)
      ((normalJacobian Γ (L p)).comp L) p := by
  have hd := (hasFDerivAt_const (extChartAt I x x) p).add
    ((normalCoordinateMap_hasFDerivAt Γ hΓ (L p)).comp p L.hasFDerivAt)
  simpa only [Pi.add_def, normalChartParameter, normalJacobian, Function.comp_def, zero_add] using! hd

lemma lift_const_eq_chart_symm_deriv (x : M) {z : E}
    (hz : z ∈ (extChartAt I x).target) (v : E) :
    lift x (fun _ => v) ((extChartAt I x).symm z) =
      mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm z v := by
  have hx : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using (extChartAt I x).map_target hz
  unfold lift triv
  rw [TangentBundle.symmL_trivializationAt hx, I.range_eq_univ, mfderivWithin_univ,
    (extChartAt I x).right_inv hz]
  rfl

lemma mfderiv_normalChart (x : M) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hΓ : ∀ a b, Γ a b = Γ b a) (L : (ℝ × ℝ) →L[ℝ] E) (p : ℝ × ℝ)
    (hp : normalChartParameter (I := I) x Γ L p ∈ (extChartAt I x).target) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (normalChart (I := I) x Γ L) p v =
      lift x (fun _ => normalJacobian Γ (L p) (L v)) (normalChart (I := I) x Γ L p) := by
  have hs : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm
      (normalChartParameter (I := I) x Γ L p) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hp)).mdifferentiableAt (by simp)
  have hd := normalChartParameter_hasFDerivAt (I := I) x Γ hΓ L p
  have hh := mfderiv_comp_apply p hs hd.differentiableAt.mdifferentiableAt v
  rw [mfderiv_eq_fderiv, hd.fderiv] at hh
  change mfderiv 𝓘(ℝ, ℝ × ℝ) I (normalChart (I := I) x Γ L) p v =
    mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (normalChartParameter (I := I) x Γ L p)
      (normalJacobian Γ (L p) (L v)) at hh
  rw [hh, ← lift_const_eq_chart_symm_deriv x hp]
  rfl

lemma diskGram_normalChart (x : M) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hΓ : ∀ a b, Γ a b = Γ b a) (L : (ℝ × ℝ) →L[ℝ] E) (p : ℝ × ℝ)
    (hp : normalChartParameter (I := I) x Γ L p ∈ (extChartAt I x).target) (v w : ℝ × ℝ) :
    diskGram (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)) (normalChart (I := I) x Γ L) p v w =
      normalMetric (centeredMetric (I := I) x) Γ (L v) (L w) (L p) := by
  unfold diskGram
  rw [mfderiv_normalChart (I := I) x Γ hΓ L p hp, mfderiv_normalChart (I := I) x Γ hΓ L p hp]
  rfl

theorem normalChart_regular_neighborhood (x : M) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hΓ : ∀ a b, Γ a b = Γ b a) (L : (ℝ × ℝ) →L[ℝ] E) (hL : Function.Injective L) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ 0 ∈ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (normalChart (I := I) x Γ L) U ∧
      InjOn (normalChart (I := I) x Γ L) U ∧
      (∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (normalChart (I := I) x Γ L) p)) ∧
      (∀ p ∈ U, normalChartParameter (I := I) x Γ L p ∈ (extChartAt I x).target) := by
  obtain ⟨V, hV, hV₀, hVi, hVD⟩ := normalCoordinateMap_regular_on_nhds Γ hΓ
  let U := L ⁻¹' V ∩ normalChartParameter (I := I) x Γ L ⁻¹' (extChartAt I x).target
  have hU : IsOpen U := (hV.preimage L.continuous).inter
    ((isOpen_extChartAt_target x).preimage (normalChartParameter_contDiff x Γ L).continuous)
  have hU₀ : (0 : ℝ × ℝ) ∈ U := by
    refine ⟨?_, ?_⟩
    · simpa only [mem_preimage, map_zero] using hV₀
    · simpa only [mem_preimage, normalChartParameter_zero] using mem_extChartAt_target (I := I) x
  refine ⟨U, hU, hU₀, ?_, ?_, ?_, fun _ hp => hp.2⟩
  · change ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      ((extChartAt I x).symm ∘ normalChartParameter (I := I) x Γ L) U
    apply (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).comp
      (normalChartParameter_contDiff x Γ L).contMDiff.contMDiffOn
    exact fun _ hp => hp.2
  · intro p hp q hq he
    apply hL
    apply hVi hp.1 hq.1
    apply add_left_cancel (a := extChartAt I x x)
    have hh := (extChartAt I x).symm.injOn hp.2 hq.2 he
    exact hh
  · intro p hp v w hvw
    rw [mfderiv_normalChart (I := I) x Γ hΓ L p hp.2, mfderiv_normalChart (I := I) x Γ hΓ L p hp.2] at hvw
    have hx : normalChart (I := I) x Γ L p ∈ domain (I := I) x := by
      simpa only [normalChart, domain_eq, extChartAt_source] using
        (extChartAt I x).map_target hp.2
    have hh := congrArg ((triv (I := I) x).continuousLinearMapAt ℝ (normalChart (I := I) x Γ L p)) hvw
    simp only [lift, (triv (I := I) x).continuousLinearMapAt_symmL hx] at hh
    apply hL
    apply hVD (L p) hp.1
    rw [(normalCoordinateMap_hasFDerivAt Γ hΓ (L p)).fderiv]
    exact hh

lemma centeredMetric_coords (x : M) (X Y : ∀ y : M, TangentSpace I y) :
    centeredMetric (I := I) x 0 (coord x X x) (coord x Y x) = inner ℝ (X x) (Y x) := by
  rw [centeredMetric_zero, metric_apply]
  change inner ℝ (lift x (coord x X) x) (lift x (coord x Y) x) = _
  rw [lift_coord x X (mem_domain x), lift_coord x Y (mem_domain x)]

/-- The local converse to an isoperimetric comparison. Its proof only uses
one normal chart and does not require geodesics or an isoperimetric minimizer. -/
theorem sectional_curvature_le_of_comparison
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {k z : ℝ} (hk : 0 < k) (hz : 0 < z) (hc : DiskComparison (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)) k z)
    {X Y : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y))
    (x : M) (hXX : inner ℝ (X x) (X x) = 1) (hYY : inner ℝ (Y x) (Y x) = 1)
    (hXY : inner ℝ (X x) (Y x) = 0) :
    inner ℝ (curv cov X Y Y x) (X x) ≤ k * (z * Real.cosh z / Real.sinh z) := by
  let a := coord x X x
  let b := coord x Y x
  let G := centeredMetric (I := I) x
  let C := centeredConnection cov x
  have hG : ContDiffAt ℝ 2 G 0 := centeredMetric_contDiffAt x
  have hC : DifferentiableAt ℝ C 0 :=
    (centeredConnection_contDiffAt cov x).differentiableAt (by norm_num)
  have hs : ∀ v w, G 0 v w = G 0 w v := centeredMetric_symmetric x
  have hCs : ∀ᶠ v in 𝓝 (0 : E), ∀ a b, C v a b = C v b a :=
    centeredConnection_symmetric cov htor x
  have hm : ∀ᶠ v in 𝓝 (0 : E), ∀ h a b,
      fderiv ℝ G v h a b = G v (C v h a) b + G v a (C v h b) :=
    centeredMetric_compatible cov hmet x
  have haa : G 0 a a = 1 := (centeredMetric_coords x X X).trans hXX
  have hab : G 0 a b = 0 := (centeredMetric_coords x X Y).trans hXY
  have hbb : G 0 b b = 1 := (centeredMetric_coords x Y Y).trans hYY
  let J := normalPlanarMetric hG hCs.self_of_nhds hm.self_of_nhds a b haa hab hbb
  have hJ : J.curvature = inner ℝ (curv cov X Y Y x) (X x) := by
    rw [normalPlanarMetric_curvature hG hC hs hCs hm a b haa hab hbb]
    rw [centeredConnection_curvature cov x a b]
    rw [curvature_local_lifts cov htor hX hY x]
    congr 1
    exact lift_coord x X (mem_domain x)
  obtain ⟨U, hU, hU₀, hF, hi, hD, htarget⟩ := normalChart_regular_neighborhood
    (I := I) x (C 0) hCs.self_of_nhds (frameLinear a b) (frameLinear_injective hs haa hab hbb)
  rw [← hJ]
  apply curvature_le_of_normal_patch (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)) hk hz hc hU hU₀ hF hi hD J
  · intro p hp
    simpa only [J, normalPlanarMetric, frameLinear_e₁] using
      diskGram_normalChart (I := I) x (C 0) hCs.self_of_nhds (frameLinear a b) p (htarget p hp) e₁ e₁
  · intro p hp
    simpa only [J, normalPlanarMetric, frameLinear_e₁, frameLinear_e₂] using
      diskGram_normalChart (I := I) x (C 0) hCs.self_of_nhds (frameLinear a b) p (htarget p hp) e₁ e₂
  · intro p hp
    simpa only [J, normalPlanarMetric, frameLinear_e₂] using
      diskGram_normalChart (I := I) x (C 0) hCs.self_of_nhds (frameLinear a b) p (htarget p hp) e₂ e₂

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
