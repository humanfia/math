import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.NormalFamily
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.SurfaceCoordinates
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.PartialChart

open Set Filter Metric Bundle
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

open Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation
open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

lemma inverse_extChart_mfderiv (x₀ : M) {q : E} (hq : q ∈ (extChartAt I x₀).target) (a : E) :
    mfderiv 𝓘(ℝ,E) I (extChartAt I x₀).symm q a =
      cfield I x₀ a ((extChartAt I x₀).symm q) := by
  let e := (extChartPartialDiffeomorph (I := I) x₀).symm
  have h := DFunLike.congr_fun (partialChart_mfderiv_inverse e hq) a
  change mfderiv I 𝓘(ℝ,E) (extChartAt I x₀) ((extChartAt I x₀).symm q)
    (mfderiv 𝓘(ℝ,E) I (extChartAt I x₀).symm q a) = a at h
  rw [mfderiv_chart_eq ((extChartAt I x₀).map_target hq)] at h
  have hc := cfield_clm ((extChartAt I x₀).map_target hq)
    (mfderiv 𝓘(ℝ,E) I (extChartAt I x₀).symm q a)
  erw [h] at hc
  exact hc.symm

set_option backward.isDefEq.respectTransparency false in
lemma metric_comp_inverse_extChart (x₀ : M) {f : (ℝ × ℝ) → E} {z : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f z) (hz : f z ∈ (extChartAt I x₀).target) (a b : ℝ × ℝ) :
    diskGram (RiemannianBundle.g (E := TangentSpace I)) ((extChartAt I x₀).symm ∘ f) z a b =
      Gc I x₀ (f z) (fderiv ℝ f z a) (fderiv ℝ f z b) := by
  have he : MDifferentiableAt 𝓘(ℝ,E) I (extChartAt I x₀).symm (f z) :=
    ((extChartPartialDiffeomorph (I := I) x₀).symm.isLocalDiffeomorphAt
      _ _ _ hz).mdifferentiableAt (by simp)
  have hd := hf.mdifferentiableAt
  unfold diskGram
  erw [mfderiv_comp z he hd]
  simp only [mfderiv_eq_fderiv]
  change (RiemannianBundle.g (E := TangentSpace I)).inner ((extChartAt I x₀).symm (f z))
    (mfderiv 𝓘(ℝ,E) I (extChartAt I x₀).symm (f z) (fderiv ℝ f z a))
    (mfderiv 𝓘(ℝ,E) I (extChartAt I x₀).symm (f z) (fderiv ℝ f z b)) = _
  rw [inverse_extChart_mfderiv x₀ hz, inverse_extChart_mfderiv x₀ hz, Gc_apply]
  rfl

/-- A centered chart whose metric differs quadratically from the Euclidean
metric on a fixed coordinate ball. -/
def NormalChartAt (R C : ℝ) (x : M) : Prop :=
  ∃ φ : PartialDiffeomorph 𝓘(ℝ,ℝ × ℝ) I (ℝ × ℝ) M ∞,
    φ 0 = x ∧ closedBall 0 R ⊆ φ.source ∧ ∀ z ∈ closedBall 0 R, ∀ a b,
      |diskGram (RiemannianBundle.g (E := TangentSpace I)) φ z a b -
        (a.1*b.1+a.2*b.2)| ≤ C * ‖z‖ ^ 2 * ‖a‖ * ‖b‖

lemma NormalChartAt.mono {R R' C C' : ℝ} {x : M}
    (h : NormalChartAt (I := I) R C x) (hR : R' ≤ R) (hC : C ≤ C') :
    NormalChartAt (I := I) R' C' x := by
  obtain ⟨φ, hφ, hs, hb⟩ := h
  refine ⟨φ, hφ, (closedBall_subset_closedBall hR).trans hs, ?_⟩
  intro z hz a b
  exact (hb z (closedBall_subset_closedBall hR hz) a b).trans (by gcongr)

theorem normalChartAt_of_coordinate_map (hdim : Module.finrank ℝ E = 2)
    (x₀ : M) {p : E} {f : (ℝ × ℝ) → E} (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = p)
    {R C : ℝ} (hR : 0 < R)
    (hmap : MapsTo f (closedBall 0 R) (extChartAt I x₀).target)
    (hi : InjOn f (ball 0 R))
    (hd : ∀ z ∈ ball 0 R, Function.Injective (fderiv ℝ f z))
    (hb : ∀ z ∈ ball 0 R, ∀ a b,
      |Gc I x₀ (f z) (fderiv ℝ f z a) (fderiv ℝ f z b) - (a.1*b.1+a.2*b.2)| ≤
        C * ‖z‖ ^ 2 * ‖a‖ * ‖b‖) :
    NormalChartAt (I := I) (R/2) C ((extChartAt I x₀).symm p) := by
  let F : (ℝ × ℝ) → M := (extChartAt I x₀).symm ∘ f
  have hmaps (z : ℝ × ℝ) (hz : z ∈ ball 0 R) := hmap (ball_subset_closedBall hz)
  have hFi : InjOn F (ball 0 R) := by
    intro z hz w hw he
    exact hi hz hw ((extChartAt I x₀).symm.injOn (hmaps z hz) (hmaps w hw) he)
  have hFl : IsLocalDiffeomorphOn 𝓘(ℝ,ℝ × ℝ) I ∞ F (ball 0 R) := by
    intro z
    have hdimeq : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by simpa using hdim.symm
    have hdi : (fderiv ℝ f z).IsInvertible :=
      ⟨(LinearEquiv.ofBijective (fderiv ℝ f z).toLinearMap
        ⟨hd z z.property, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimeq).mp
          (hd z z.property)⟩).toContinuousLinearEquiv, rfl⟩
    have hl := isLocalDiffeomorphAt_of_contDiffOn isOpen_univ (mem_univ z.val) hf.contDiffOn hdi
    exact hl.comp I M ((extChartPartialDiffeomorph (I := I) x₀).symm.isLocalDiffeomorphAt
      _ _ _ (hmaps z z.property))
  obtain ⟨φ, he, hs⟩ := exists_partialDiffeomorph_of_injective isOpen_ball hFi hFl
  have hsub : closedBall (0 : ℝ × ℝ) (R/2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  refine ⟨φ, ?_, ?_, ?_⟩
  · change (φ : (ℝ × ℝ) → M) 0 = _
    rw [he]
    exact congrArg (extChartAt I x₀).symm hf0
  · rw [hs]
    exact hsub
  · intro z hz a b
    rw [he, metric_comp_inverse_extChart x₀ (hf.differentiable (by simp) z) (hmaps z (hsub hz))]
    exact hb z (hsub hz) a b

/-- A neighborhood of any point admits centered normal charts with one radius
and one quadratic error constant for all centers in that neighborhood. -/
theorem exists_normalChartAt_neighborhood (hdim : Module.finrank ℝ E = 2) (x₀ : M) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧
      ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧ ∀ x ∈ V, NormalChartAt (I := I) R C x := by
  let e := extChartAt I x₀
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target (I := I) x₀).mem_nhds (mem_extChartAt_target x₀))
  let K := closedBall (e x₀) (r/2)
  have hKU : K ⊆ e.target := (closedBall_subset_ball (by linarith)).trans hrU
  have hinv (p : E) (hp : p ∈ e.target) : (Gc I x₀ p).IsInvertible := by
    exact Submission.Obl.SphereFlow__connection_regularity.metricInCoordinates_isInvertible
      (trivializationAt E (TangentSpace I : M → Type _) x₀)
      (mem_triv_baseSet (e.map_target hp))
  obtain ⟨R, C, hR, hC, hfamily⟩ := exists_uniform_centered_normalMaps hdim
    (isOpen_extChartAt_target (I := I) x₀) (Gc_contDiffOn (I := I) x₀) hinv
    (fun p hp => (Gc_posSymm (I := I) hp).1)
    (fun p hp => (Gc_posSymm (I := I) hp).2) (isCompact_closedBall _ _) hKU
  let V := e.source ∩ e ⁻¹' ball (e x₀) (r/2)
  have hVo : IsOpen V := (continuousOn_extChartAt (I := I) x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) isOpen_ball
  have hxV : x₀ ∈ V := ⟨mem_extChartAt_source x₀, mem_ball_self (by positivity : (0 : ℝ) < r / 2)⟩
  refine ⟨R/2, C, by positivity, hC, V, hVo, hxV, ?_⟩
  intro x hx
  have hp : e x ∈ K := ball_subset_closedBall hx.2
  obtain ⟨L, _, hmap, hi, hd, hb⟩ := hfamily (e x) hp
  have h := normalChartAt_of_coordinate_map hdim x₀
    (centeredNormalMap_contDiff _ _ L) (centeredNormalMap_zero _ _ L) hR hmap hi hd hb
  change NormalChartAt (I := I) (R/2) C (e.symm (e x)) at h
  rwa [e.left_inv hx.1] at h


/-- Compactness makes the centered chart radius and metric error uniform on
an entire compact surface. -/
theorem exists_uniform_normalCharts [CompactSpace M]
    (hdim : Module.finrank ℝ E = 2) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ x : M, NormalChartAt (I := I) R C x := by
  classical
  choose R C hR hC V hV hxV hlocal using exists_normalChartAt_neighborhood (I := I) (M := M) hdim
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  let D : ℝ := 1 + ∑ x ∈ s, (R x)⁻¹
  have hD : 0 < D := by
    have hn : 0 ≤ ∑ x ∈ s, (R x)⁻¹ := Finset.sum_nonneg (fun x _ => (inv_pos.mpr (hR x)).le)
    dsimp [D]
    linarith
  refine ⟨D⁻¹, ∑ x ∈ s, C x, inv_pos.mpr hD, Finset.sum_nonneg (fun x _ => hC x), ?_⟩
  intro x
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨hys, hxy⟩ := mem_iUnion.mp hy
  have hRlower : (R y)⁻¹ ≤ D := by
    have hh := Finset.single_le_sum (fun z (_ : z ∈ s) => (inv_pos.mpr (hR z)).le) hys
    dsimp [D]
    linarith
  have hRsmall : D⁻¹ ≤ R y := by
    have hh := one_div_le_one_div_of_le (inv_pos.mpr (hR y)) hRlower
    simpa only [one_div, inv_inv] using hh
  have hClarge : C y ≤ ∑ z ∈ s, C z := Finset.single_le_sum (fun z _ => hC z) hys
  exact (hlocal y x hxy).mono hRsmall hClarge

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
