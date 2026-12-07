import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientCoordinates

set_option backward.isDefEq.respectTransparency false

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching
open GradFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- Intrinsic scalar curvature is continuous through the initial time. -/
theorem continuousOn_scalarTrace (hF : FlowHyp T g c R) :
    ContinuousOn (fun p : ℝ × M => scalarTrace (g p.1) (R p.1) p.2) (Ico 0 T ×ˢ univ) := by
  have h := continuousOn_scalB (Module.finBasis ℝ E) hF
  simpa only [scalB_eq_scalarTrace rfl] using h

theorem continuousOn_tensorRicciSq (hF : FlowHyp T g c R) :
    ContinuousOn (fun p : ℝ × M => tensorNormSq (I := I) (g p.1) p.2 (ricBil (R p.1) p.2))
      (Ico 0 T ×ˢ univ) := by
  have h := continuousOn_ricSqB (Module.finBasis ℝ E) hF
  simpa only [ricSqB_eq_tensorNormSq rfl] using h

theorem continuousOn_tracefreeRicciSq (hF : FlowHyp T g c R) (hn : 0 < Module.finrank ℝ E) :
    ContinuousOn (fun p : ℝ × M => tracefreeRicciSq (g p.1) (R p.1) p.2) (Ico 0 T ×ˢ univ) := by
  have h := (continuousOn_tensorRicciSq hF).sub
    (((continuousOn_scalarTrace hF).pow 2).div_const (Module.finrank ℝ E : ℝ))
  exact h.congr (fun p _ => tracefreeRicciSq_decomposition _ _ hn p.2)

/-- Coordinate expression for the scalar-gradient norm on a finite flow interval. -/
noncomputable def scalarGradientCoordT {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (T : ℝ) (x : M) : ℝ × E → ℝ :=
  let P := invMat (gco b g x)
  let f := scal (DcoT I b T x) (gco b g x) P
  fun p => ∑ i, ∑ j, P i j p * (DcoT I b T x i f p * DcoT I b T x j f p)

theorem scalarGradientCoordT_smooth (hF : FlowHyp T g c R)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x : M) :
    ContDiffOn ℝ ∞ (scalarGradientCoordT (I := I) b g T x) (domT I T x) := by
  have hg := gco_contDiffOn_T b hF x
  have hP := invMat_contDiffOn hg (det_ne_zero_domT b x)
  have hf := scal_coord_contDiffOn b hF x
  have hD (i) := pd_contDiffOn (uniqueDiffOn_domT hF.pos x) hf ((0 : ℝ), b i)
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hP i j).mul ((hD i).mul (hD j))

theorem scalarGradient_coordinate_T (hF : FlowHyp T g c R)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x₀ : M)
    {t : ℝ} (ht : t ∈ Ico 0 T) {x : M} (hx : x ∈ (chartAt H x₀).source) :
    scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x =
      scalarGradientCoordT (I := I) b g T x₀ (t, extChartAt I x₀ x) := by
  let e := frameBasis (I := I) b x₀ x hx
  let f := scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀))
  have hf : ContDiffOn ℝ ∞ f (domT I T x₀) := scal_coord_contDiffOn b hF x₀
  have hy : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hx)
  have hslice : ContDiffOn ℝ ∞ (fun z => f (t, z)) (extChartAt I x₀).target :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨ht, hz⟩)
  have hdf : DifferentiableAt ℝ (fun z => f (t, z)) (extChartAt I x₀ x) :=
    (hslice.contDiffAt ((isOpen_target x₀).mem_nhds hy)).differentiableAt (by simp)
  have hlocal : scalarTrace (g t) (R t) =ᶠ[𝓝 x] (fun z => f (t, z)) ∘ extChartAt I x₀ := by
    filter_upwards [(chartAt H x₀).open_source.mem_nhds hx] with y hy
    have h := scalB_eq_frame b hF x₀ ht hy
    rw [scalB_eq_scalarTrace rfl] at h
    exact h
  have hD (i) : mvfderiv I (scalarTrace (g t) (R t)) x (e i) =
      DcoT I b T x₀ i f (t, extChartAt I x₀ x) := by
    have hei : e i = frameMap I x₀ x (b i) := frameBasis_apply b x₀ x hx i
    rw [hei, crl_mvfderiv_frame hx hdf hlocal (b i)]
    exact (pd_space_eq_D (isOpen_target x₀) ht hy
      (hf.differentiableOn (by simp) _ ⟨ht, hy⟩) (b i)).symm
  have hG (i j) : (g t).inner x (e i) (e j) = gco b g x₀ i j (t, extChartAt I x₀ x) :=
    (gco_eq_frame b g x₀ t hx i j).symm
  rw [scalarGradientSq, covectorNormSq_eq_basis (I := I) (g t) x _ e]
  change (∑ i, ∑ j, (Matrix.of fun k a => (g t).inner x (e k) (e a))⁻¹ i j *
    (mvfderiv I (scalarTrace (g t) (R t)) x (e i) *
      mvfderiv I (scalarTrace (g t) (R t)) x (e j))) = _
  simp only [hG, hD, scalarGradientCoordT, invMat, f]

/-- Continuity needed for Hamilton's compact maximum argument. -/
theorem continuousOn_scalarGradientSq (hF : FlowHyp T g c R) :
    ContinuousOn (fun p : ℝ × M => scalarGradientSq (I := I) (g p.1)
      (scalarTrace (g p.1) (R p.1)) p.2) (Ico 0 T ×ˢ univ) := by
  let b := Module.finBasis ℝ E
  apply continuousOn_of_coord (I := I) (T := T)
    (Q := fun t x => scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x)
  intro x₀
  exact ⟨scalarGradientCoordT (I := I) b g T x₀,
    (scalarGradientCoordT_smooth hF b x₀).continuousOn,
    fun _ ht _ hx => scalarGradient_coordinate_T hF b x₀ ht hx⟩

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
