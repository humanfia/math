import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.FlowData
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Glue

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial differentiation commutes with restricting to any admissible time
slice, even when that time is an endpoint. -/
theorem spatial_derivative_slice {S : Set ℝ} {U : Set E} (hU : IsOpen U)
    {f : ℝ × E → ℝ} {t : ℝ} (ht : t ∈ S) {y : E} (hy : y ∈ U)
    (hf : DifferentiableWithinAt ℝ f (S ×ˢ U) (t, y)) :
    fderiv ℝ (fun z => f (t, z)) y =
      (fderivWithin ℝ f (S ×ˢ U) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  apply HasFDerivAt.fderiv
  apply HasFDerivWithinAt.hasFDerivAt _ (hU.mem_nhds hy)
  exact hf.hasFDerivWithinAt.comp y
    (hasFDerivAt_prodMk_right t y).hasFDerivWithinAt (fun z hz => ⟨ht, hz⟩)

/-- Joint regularity of the Christoffel symbols of the first kind. -/
theorem chrisK_contDiffOn {n : ℕ} {s : Set (ℝ × E)} (hs : UniqueDiffOn ℝ s)
    (b : Fin n → E) {g : Fin n → Fin n → ℝ × E → ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) s) (i j k : Fin n) :
    ContDiffOn ℝ ∞ (chrisK (fun a => pd s (0, b a)) g i j k) s := by
  unfold chrisK
  exact (((pd_contDiffOn hs (hg j k) (0, b i)).add
    (pd_contDiffOn hs (hg i k) (0, b j))).sub
    (pd_contDiffOn hs (hg i j) (0, b k))).const_smul (1 / 2 : ℝ)

/-- The coordinate curvature formulas have joint smoothness up to a time
endpoint, because the product domain has unique derivatives. -/
theorem riemLow_contDiffOn {n : ℕ} {s : Set (ℝ × E)} (hs : UniqueDiffOn ℝ s)
    (b : Fin n → E) {g : Fin n → Fin n → ℝ × E → ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) s)
    (hdet : ∀ p ∈ s, (Matrix.of fun a c => g a c p).det ≠ 0) (i j k l : Fin n) :
    ContDiffOn ℝ ∞ (riemLow (fun a => pd s (0, b a)) g (invMat g) i j k l) s := by
  have hK := chrisK_contDiffOn hs b hg
  have hP := invMat_contDiffOn hg hdet
  unfold riemLow
  apply ContDiffOn.add
  · apply ContDiffOn.sub
    · exact (pd_contDiffOn hs (hK j k l) (0, b i)).sub
        (pd_contDiffOn hs (hK i k l) (0, b j))
    · change ContDiffOn ℝ ∞ (fun p => (∑ a, ∑ c, invMat g a c *
        chrisK (fun a => pd s (0, b a)) g j k a *
        chrisK (fun a => pd s (0, b a)) g i l c) p) s
      simp only [Finset.sum_apply, Pi.mul_apply]
      apply ContDiffOn.sum
      intro a _
      apply ContDiffOn.sum
      intro c _
      exact ((hP a c).mul (hK j k a)).mul (hK i l c)
  · change ContDiffOn ℝ ∞ (fun p => (∑ a, ∑ c, invMat g a c *
      chrisK (fun a => pd s (0, b a)) g i k a *
      chrisK (fun a => pd s (0, b a)) g j l c) p) s
    simp only [Finset.sum_apply, Pi.mul_apply]
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro c _
    exact ((hP a c).mul (hK i k a)).mul (hK j l c)

/-- The coordinate curvature formulas built from product-domain derivatives
agree with the ordinary curvature formulas in each time slice. -/
theorem riemLow_slice_on {n : ℕ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {U : Set E} (hU : IsOpen U) (b : Fin n → E)
    {g : Fin n → Fin n → ℝ × E → ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) (S ×ˢ U))
    {t : ℝ} (ht : t ∈ S) {y : E} (hy : y ∈ U) (i j k l : Fin n) :
    riemLow (fun a f z => fderiv ℝ f z (b a)) (fun a c z => g a c (t, z))
        (invMat fun a c z => g a c (t, z)) i j k l y =
      riemLow (fun a => pd (S ×ˢ U) (0, b a)) g (invMat g) i j k l (t, y) := by
  let ds := fun a => pd (S ×ˢ U) ((0 : ℝ), b a)
  let dt := fun a (f : E → ℝ) z => fderiv ℝ f z (b a)
  have hd {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ ∞ f (S ×ˢ U))
      (a : Fin n) {z : E} (hz : z ∈ U) :
      dt a (fun z => f (t, z)) z = ds a f (t, z) := by
    dsimp [dt, ds, pd]
    rw [spatial_derivative_slice hU ht hz (hf.differentiableOn (by simp) _ ⟨ht, hz⟩)]
    rfl
  have hk (a c d : Fin n) :
      EqOn (chrisK dt (fun a c z => g a c (t, z)) a c d)
        (fun z => chrisK ds g a c d (t, z)) U := by
    intro z hz
    simp only [chrisK, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    rw [hd (hg c d) a hz, hd (hg a d) c hz, hd (hg a c) d hz]
  have hdk (a c d e : Fin n) :
      dt a (chrisK dt (fun a c z => g a c (t, z)) c d e) y =
        ds a (chrisK ds g c d e) (t, y) := by
    change fderiv ℝ _ y (b a) = _
    rw [(hk c d e).eventuallyEq_of_mem (hU.mem_nhds hy) |>.fderiv_eq]
    exact hd (chrisK_contDiffOn (hS.prod hU.uniqueDiffOn) b hg c d e) a hy
  change riemLow dt _ _ i j k l y = riemLow ds _ _ i j k l (t, y)
  simp only [riemLow, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, hdk,
    hk _ _ _ hy, invMat]


variable [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]
  {n : ℕ}

/-- The metric tensor in a fixed chart and basis is jointly smooth on the
original half-open time domain. -/
theorem coordinateMetric_smooth
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hg : MetricTests g S) (b : Module.Basis (Fin n) ℝ E) (x₀ : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (gco b g x₀ i j) (S ×ˢ (extChartAt I x₀).target) :=
  coordMetric_contDiffOn g S (metric_contMDiffOn_of_tests g S hg) x₀ (b i) (b j)

/-- Coordinate coefficients of the covariant curvature tensor. -/
noncomputable def coordinateCurvature
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (S : Set ℝ) (b : Module.Basis (Fin n) ℝ E) (x₀ : M) :
    Fin n → Fin n → Fin n → Fin n → ℝ × E → ℝ :=
  fun i j k l => riemLow
    (fun a => pd (S ×ˢ (extChartAt I x₀).target) (0, b a))
    (gco b g x₀) (invMat (gco b g x₀)) i j l k

/-- Joint curvature regularity, including the initial time. -/
theorem coordinateCurvature_smooth
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S)
    (b : Module.Basis (Fin n) ℝ E) (x₀ : M) (i j k l : Fin n) :
    ContDiffOn ℝ ∞ (coordinateCurvature g S b x₀ i j k l)
      (S ×ˢ (extChartAt I x₀).target) := by
  apply riemLow_contDiffOn (hS.prod (isOpen_extChartAt_target x₀).uniqueDiffOn)
    (fun a => b a) (coordinateMetric_smooth g S hg b x₀)
  intro p hp
  exact det_ne_zero_of_mem b g x₀ hp.2

/-- The joint coordinate formula represents the original test-field curvature
in every time slice, including the time boundary. -/
theorem coordinateCurvature_eq
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (hD : ConnectionTests g D S)
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hR : ∀ t ∈ S, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x)
    (b : Module.Basis (Fin n) ℝ E) (x₀ q : M) (hq : q ∈ (chartAt H x₀).source)
    {t : ℝ} (ht : t ∈ S) (i j k l : Fin n) :
    (g t).inner q (R t q (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j))
      (frameMap I x₀ q (b l))) (frameMap I x₀ q (b k)) =
      coordinateCurvature g S b x₀ i j k l (t, extChartAt I x₀ q) := by
  rw [coord_riemLow (g t) (metric_slice_of_tests g S hg ht) (D t)
    (connection_slice_of_tests g D S hg hD ht) (hD t ht).1 (hD t ht).2
    (R t) (hR t ht) b x₀ q hq]
  have hy : extChartAt I x₀ q ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hq)
  exact riemLow_slice_on hS (isOpen_extChartAt_target x₀) (fun a => b a)
    (coordinateMetric_smooth g S hg b x₀) ht hy i j l k


section RicciEquation

variable
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (hD : ConnectionTests g D S)
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hR : ∀ t ∈ S, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x)
    (b : Module.Basis (Fin n) ℝ E)

include hS hg hD hR in
/-- The intrinsic trace equals the coordinate Ricci formula on the original
time domain. -/
theorem trace_eq_coordinateRicci (x₀ q : M) (hq : q ∈ (chartAt H x₀).source)
    {t : ℝ} (ht : t ∈ S) (i j : Fin n) :
    LinearMap.trace ℝ E (((R t q).flip (frameMap I x₀ q (b i))).flip
      (frameMap I x₀ q (b j))) =
      ricci (fun a => pd (S ×ˢ (extChartAt I x₀).target) (0, b a))
        (gco b g x₀) (invMat (gco b g x₀)) i j (t, extChartAt I x₀ q) := by
  let e := frameBasis (I := I) b x₀ q hq
  let G := bil (E := E) ((g t).inner q)
  have hGram : (Matrix.of fun a c => G (e a) (e c)) =
      Matrix.of fun a c => gco b g x₀ a c (t, extChartAt I x₀ q) := by
    ext a c
    exact (gco_eq_frame b g x₀ t hq a c).symm
  have hdet : (Matrix.of fun a c => G (e a) (e c)).det ≠ 0 := by
    rw [hGram]
    exact (gram_frame_posDef b g x₀ t hq).det_pos.ne'
  have he (a : Fin n) : e a = frameMap I x₀ q (b a) := frameBasis_apply b x₀ q hq a
  have htr := trace_eq_sum_gram e G (fun v w => (g t).symm q v w) hdet
    (((R t q).flip (e i)).flip (e j))
  rw [he i, he j] at htr
  rw [htr, hGram]
  simp only [ricci, Pi.mul_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  apply congrArg₂ (· * ·)
  · rfl
  · change (g t).inner q (R t q (e a) (frameMap I x₀ q (b i))
      (frameMap I x₀ q (b j))) (e c) = _
    rw [he a, he c]
    exact coordinateCurvature_eq g D S hS hg hD R hR b x₀ q hq ht a i c j

include hS hg hD hR in
/-- The frame-tested Ricci equation becomes the standard coordinate Ricci PDE. -/
theorem coordinate_ricci_equation (hflow : RicciTests g D S)
    (x₀ : M) {t : ℝ} (ht : t ∈ S) {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (i j : Fin n) :
    HasDerivWithinAt (fun s => gco b g x₀ i j (s, y))
      (-2 * ricci (fun a => pd (S ×ˢ (extChartAt I x₀).target) (0, b a))
        (gco b g x₀) (invMat (gco b g x₀)) i j (t, y)) S t := by
  let q := (extChartAt I x₀).symm y
  have hq : q ∈ (chartAt H x₀).source := by
    simpa [q] using (extChartAt I x₀).map_target hy
  have hqy : extChartAt I x₀ q = y := (extChartAt I x₀).right_inv hy
  have htR := trace_eq_coordinateRicci g D S hS hg hD R hR b x₀ q hq ht i j
  rw [hqy] at htR
  have hd := ricci_derivative_of_tests g D S hflow R hR ht q
    (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j))
  exact hd.congr_deriv (congrArg (fun a : ℝ => -2 * a) htR)

end RicciEquation

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
