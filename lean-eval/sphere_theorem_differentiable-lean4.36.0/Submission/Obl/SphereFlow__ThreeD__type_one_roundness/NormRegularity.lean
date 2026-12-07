import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.PinchingNorm

/-! Joint smoothness of the intrinsic Ricci and scalar-gradient norms. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Transfer joint smooth coordinate formulas on the reparametrized half-line back to
the original half-open time interval. -/
theorem smooth_of_reparam_coordinates {T : ℝ} (hT : 0 < T)
    (f : ℝ → M → ℝ) (a : M → ℝ × E → ℝ)
    (ha : ∀ x, ContDiffOn ℝ ∞ (a x) (dom I x))
    (heq : ∀ x₀ t, 0 ≤ t → ∀ x ∈ (chartAt H x₀).source,
      f (reparam T t) x = a x₀ (t, extChartAt I x₀ x)) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (Ico 0 T ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  let W := (Ico 0 T ×ˢ univ) ∩ (univ ×ˢ (chartAt H x).source)
  have hW : (univ ×ˢ (chartAt H x).source : Set (ℝ × M)) ∈ 𝓝 (t, x) :=
    (isOpen_univ.prod (chartAt H x).open_source).mem_nhds ⟨mem_univ t, mem_chart_source H x⟩
  rw [← contMDiffWithinAt_inter hW]
  have hp : (t, x) ∈ W := ⟨⟨ht, mem_univ x⟩, ⟨mem_univ t, mem_chart_source H x⟩⟩
  let Φ : ℝ × M → ℝ × E := fun p => (unparam T p.1, extChartAt I x p.2)
  have hΦ : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ Φ W := by
    apply ContMDiffOn.prodMk_space
    · exact (unparam_contDiffOn hT).contMDiffOn.comp contMDiffOn_fst
        (fun p hp => hp.1.1.2)
    · exact contMDiffOn_extChartAt.comp contMDiffOn_snd (fun p hp => hp.2.2)
  have hm : MapsTo Φ W (dom I x) := fun p hp =>
    ⟨unparam_nonneg hT hp.1.1, (extChartAt I x).map_source (by simpa using hp.2.2)⟩
  have hh := (ha x (Φ (t, x)) (hm hp)).comp_contMDiffWithinAt (hΦ _ hp) hm
  have hfg (p : ℝ × M) (hp : p ∈ W) : f p.1 p.2 = a x (Φ p) := by
    have h := heq x (unparam T p.1) (unparam_nonneg hT hp.1.1) p.2 hp.2.2
    rw [reparam_unparam hT hp.1.1.2] at h
    exact h
  exact hh.congr (fun p hp => hfg p hp) (hfg _ hp)

/-- Coordinate double contraction of the Ricci tensor. -/
noncomputable def ricciNormCoord {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (x : M) : ℝ × E → ℝ :=
  let P := invMat (gco b g x)
  let Q := ricci (Dco I b x) (gco b g x) P
  fun p => ∑ i, ∑ j, P i j p * ∑ k, ∑ l, P k l p * (Q k i p * Q l j p)

variable {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

theorem IciGeometry.ricciNormCoord_smooth (F : IciGeometry g c R)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x : M) :
    ContDiffOn ℝ ∞ (ricciNormCoord (I := I) b g x) (dom I x) := by
  have hg := gco_contDiffOn b g F.smooth x
  have hP := invMat_contDiffOn hg (det_ne_zero_dom b g x)
  have hQ := ricci_contDiffOn (uniqueDiffOn_dom x) b hg (det_ne_zero_dom b g x)
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (hP i j).mul (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      (hP k l).mul ((hQ k i).mul (hQ l j)))

theorem IciGeometry.ricciNorm_coordinate (F : IciGeometry g c R)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x₀ : M)
    {t : ℝ} (ht : 0 ≤ t) {x : M} (hx : x ∈ (chartAt H x₀).source) :
    tensorNormSq (I := I) (g t) x (ricBil (R t) x) =
      ricciNormCoord (I := I) b g x₀ (t, extChartAt I x₀ x) := by
  let e := frameBasis (I := I) b x₀ x hx
  rw [tensorNormSq_eq_basis (I := I) (g t) x (ricBil (R t) x) e]
  have hG (i j) : (g t).inner x (e i) (e j) = gco b g x₀ i j (t, extChartAt I x₀ x) :=
    (gco_eq_frame b g x₀ t hx i j).symm
  have hQ (i j) : ricBil (R t) x (e i) (e j) =
      ricci (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀)) i j
        (t, extChartAt I x₀ x) := by
    simpa only [e, frameBasis_apply, ricBil_apply] using
      ricInt_frame b g F.smooth c R F.regular F.torsion F.compatible F.curvature x₀ ht hx i j
  simp only [hG, hQ, ricciNormCoord, invMat]

theorem IciGeometry.scalar_coordinate (F : IciGeometry g c R)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x₀ : M)
    {t : ℝ} (ht : 0 ≤ t) {x : M} (hx : x ∈ (chartAt H x₀).source) :
    scalarTrace (g t) (R t) x =
      scal (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀))
        (t, extChartAt I x₀ x) := by
  rw [scalarTrace_eq_Sint b g R t x]
  exact Sint_eq b g F.smooth c R F.regular F.torsion F.compatible F.curvature x₀ ht hx

/-- Coordinate inverse-metric contraction of the scalar differential. -/
noncomputable def scalarGradientCoord {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (x : M) : ℝ × E → ℝ :=
  let P := invMat (gco b g x)
  let f := scal (Dco I b x) (gco b g x) P
  fun p => ∑ i, ∑ j, P i j p * (Dco I b x i f p * Dco I b x j f p)

theorem IciGeometry.scalarGradientCoord_smooth (F : IciGeometry g c R)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x : M) :
    ContDiffOn ℝ ∞ (scalarGradientCoord (I := I) b g x) (dom I x) := by
  have hg := gco_contDiffOn b g F.smooth x
  have hP := invMat_contDiffOn hg (det_ne_zero_dom b g x)
  have hf := Sco_contDiffOn b g F.smooth x
  have hD (i) := pd_contDiffOn (uniqueDiffOn_dom x) hf ((0 : ℝ), b i)
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (hP i j).mul ((hD i).mul (hD j))

theorem IciGeometry.scalarGradient_coordinate (F : IciGeometry g c R)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x₀ : M)
    {t : ℝ} (ht : 0 ≤ t) {x : M} (hx : x ∈ (chartAt H x₀).source) :
    scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x =
      scalarGradientCoord (I := I) b g x₀ (t, extChartAt I x₀ x) := by
  let e := frameBasis (I := I) b x₀ x hx
  let f := scal (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀))
  have hf : ContDiffOn ℝ ∞ f (dom I x₀) := Sco_contDiffOn b g F.smooth x₀
  have hy : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hx)
  have hslice : ContDiffOn ℝ ∞ (fun z => f (t, z)) (extChartAt I x₀).target :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨ht, hz⟩)
  have hdf : DifferentiableAt ℝ (fun z => f (t, z)) (extChartAt I x₀ x) :=
    (hslice.contDiffAt ((isOpen_target x₀).mem_nhds hy)).differentiableAt (by simp)
  have hlocal : scalarTrace (g t) (R t) =ᶠ[𝓝 x] (fun z => f (t, z)) ∘ extChartAt I x₀ := by
    filter_upwards [(chartAt H x₀).open_source.mem_nhds hx] with y hy
    exact F.scalar_coordinate b x₀ ht hy
  have hD (i) : mvfderiv I (scalarTrace (g t) (R t)) x (e i) =
      Dco I b x₀ i f (t, extChartAt I x₀ x) := by
    have hei : e i = frameMap I x₀ x (b i) := frameBasis_apply b x₀ x hx i
    rw [hei, crl_mvfderiv_frame hx hdf hlocal (b i)]
    exact (pd_space_eq (isOpen_target x₀) ht hy
      (hf.differentiableOn (by simp) _ ⟨ht, hy⟩) (b i)).symm
  have hG (i j) : (g t).inner x (e i) (e j) = gco b g x₀ i j (t, extChartAt I x₀ x) :=
    (gco_eq_frame b g x₀ t hx i j).symm
  rw [scalarGradientSq, covectorNormSq_eq_basis (I := I) (g t) x _ e]
  change (∑ i, ∑ j, (Matrix.of fun k a => (g t).inner x (e k) (e a))⁻¹ i j *
    (mvfderiv I (scalarTrace (g t) (R t)) x (e i) *
      mvfderiv I (scalarTrace (g t) (R t)) x (e j))) = _
  simp only [hG, hD, scalarGradientCoord, invMat, f]

variable [CompactSpace M] [Nonempty M]

/-- The intrinsic squared Ricci norm is jointly smooth through the initial slice. -/
theorem FlowGeometry.ricciNorm_smooth {T : ℝ} (F : FlowGeometry T g c R) (hT : 0 < T) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => tensorNormSq (I := I) (g p.1) p.2 (ricBil (R p.1) p.2))
      (Ico 0 T ×ˢ univ) := by
  let b := Module.finBasis ℝ E
  apply smooth_of_reparam_coordinates (I := I) hT
    (fun t x => tensorNormSq (I := I) (g t) x (ricBil (R t) x))
    (fun x => ricciNormCoord (I := I) b (fun t => g (reparam T t)) x)
  · exact fun x => (F.toIci hT).ricciNormCoord_smooth b x
  · intro x₀ t ht x hx
    exact (F.toIci hT).ricciNorm_coordinate b x₀ ht hx

/-- The tracefree squared Ricci norm is jointly smooth, by its orthogonal decomposition. -/
theorem FlowGeometry.tracefreeRicciSq_smooth {T : ℝ} (F : FlowGeometry T g c R)
    (hT : 0 < T) (hdim : Module.finrank ℝ E = 3) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => tracefreeRicciSq (g p.1) (R p.1) p.2) (Ico 0 T ×ˢ univ) := by
  have h := (F.ricciNorm_smooth hT).sub (((F.scalar_smooth hT).pow 2).div_const 3)
  exact h.congr (fun p _ => tracefreeRicciSq_decomposition (g p.1) (R p.1) hdim p.2)

/-- The squared norm of the intrinsic scalar gradient is jointly smooth, including at
time zero; it is expressed using spatial derivatives of the smooth scalar trace. -/
theorem FlowGeometry.scalarGradientSq_smooth {T : ℝ} (F : FlowGeometry T g c R) (hT : 0 < T) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => scalarGradientSq (I := I) (g p.1)
        (scalarTrace (g p.1) (R p.1)) p.2) (Ico 0 T ×ˢ univ) := by
  let b := Module.finBasis ℝ E
  apply smooth_of_reparam_coordinates (I := I) hT
    (fun t x => scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x)
    (fun x => scalarGradientCoord (I := I) b (fun t => g (reparam T t)) x)
  · exact fun x => (F.toIci hT).scalarGradientCoord_smooth b x
  · intro x₀ t ht x hx
    exact (F.toIci hT).scalarGradient_coordinate b x₀ ht hx

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
