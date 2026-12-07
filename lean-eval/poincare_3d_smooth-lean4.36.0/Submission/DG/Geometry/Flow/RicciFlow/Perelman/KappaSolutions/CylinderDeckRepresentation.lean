-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderTranslationSlab.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCylinderNoTranslation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderDeckRepresentation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.Floor.Ring
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CoverBallVolume
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CrossVolumeNaturality
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RiemannianProduct
import Submission.DG.Geometry.Metric.Sphere.Round.Metric
import Submission.DG.Geometry.Metric.UniversalCover.DeckIsometry
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CrossModelCurvatureTransport
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalCoverCurvatureNorm
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceProductCurvature
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceEntropyBasic
import Submission.DG.Geometry.Curvature.Metric.Scaling
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Scaling
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Ker
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderDeckProductForm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderTranslationSlab.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Set MeasureTheory
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal

private theorem cylinderSlab_image_eq_range {X Y : Type*}
    (q : X × ℝ → Y) (A : X ≃ X) (c : ℝ) (hc : c ≠ 0)
    (hdeck : ∀ x s, q (A x, s + c) = q (x, s)) :
    q '' (univ ×ˢ Ioo (-|c|) |c|) = range q := by
  let fibers : ℝ → Set Y := fun s => range (fun x : X => q (x, s))
  have hperiod : Function.Periodic fibers c := by
    intro s
    ext z
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨A.symm x, ?_⟩
      exact (hdeck (A.symm x) s).symm.trans (by simpa only [A.apply_symm_apply] using hx)
    · rintro ⟨x, hx⟩
      exact ⟨A x, (hdeck x s).trans hx⟩
  have hperiodAbs : Function.Periodic fibers |c| := by
    by_cases hc0 : 0 ≤ c
    · simpa only [abs_of_nonneg hc0] using hperiod
    · simpa only [abs_of_neg (lt_of_not_ge hc0)] using hperiod.neg
  have hpos : 0 < |c| := abs_pos.mpr hc
  apply Subset.antisymm
  · rintro z ⟨p, _, hp⟩
    exact ⟨p, hp⟩
  · rintro z ⟨⟨x, s⟩, rfl⟩
    let u := s - (⌊s / |c|⌋ : ℤ) * |c|
    have hu0 : 0 ≤ u := Int.sub_floor_div_mul_nonneg s hpos
    have huL : u < |c| := Int.sub_floor_div_mul_lt s hpos
    have hfu : fibers u = fibers s := hperiodAbs.sub_int_mul_eq ⌊s / |c|⌋
    have hx : q (x, s) ∈ fibers s := ⟨x, rfl⟩
    rw [← hfu] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨(y, u), ⟨mem_univ _, by change -|c| < u ∧ u < |c|; exact ⟨by linarith, huL⟩⟩, hy⟩

private theorem cylinderSlab_cast_apply {X : Type*}
    {m₁ m₂ : MeasurableSpace X} (hm : m₁ = m₂) (mu : @Measure X m₁) (U : Set X) :
    (cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) mu) U = mu U := by
  cases hm
  rfl

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private local instance cylinderSlabSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

private local instance cylinderSlabMeasurable : MeasurableSpace M := borel M
private local instance cylinderSlabBorel : BorelSpace M := ⟨rfl⟩
private local instance cylinderSlabLiftMeasurable : MeasurableSpace (UniversalCover M) :=
  borel (UniversalCover M)
private local instance cylinderSlabLiftBorel : BorelSpace (UniversalCover M) := ⟨rfl⟩
private local instance cylinderSlabSphereMeasurable : MeasurableSpace SphereTwo := borel SphereTwo
private local instance cylinderSlabSphereBorel : BorelSpace SphereTwo := ⟨rfl⟩
private local instance cylinderSlabProductMeasurable : MeasurableSpace (SphereTwo × ℝ) :=
  borel (SphereTwo × ℝ)
private local instance cylinderSlabProductBorel : BorelSpace (SphereTwo × ℝ) := ⟨rfl⟩
private local instance cylinderSlabC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [CompleteSpace E] in
theorem cylinderDeck_translation_total_volume_le
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric (𝓡 2) SphereTwo)
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover M)
    (hproduct : ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) g).inner (Psi (x, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
        h.inner x v w + a * b)
    (gamma : FundamentalGroup M (default : M)) (A : SphereTwo ≃ SphereTwo)
    (c : ℝ) (hc : c ≠ 0)
    (hdeck : ∀ (x : SphereTwo) (s : ℝ),
      gamma • Psi (x, s) = Psi (A x, s + c)) :
    riemannianVolumeMeasure (I := I) (M := M) g univ ≤
      ENNReal.ofReal (2 * |c|) *
        riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ := by
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : PathConnectedSpace M :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  let _ : SigmaCompactSpace (UniversalCover M) :=
    Psi.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  let q : SphereTwo × ℝ → M := fun p => UniversalCover.proj (Psi p)
  let U : Set (SphereTwo × ℝ) := univ ×ˢ Ioo (-|c|) |c|
  let gP := Diffeomorph.pullbackMetricCross (UniversalCover.liftedMetric (I := I) g) Psi
  have hqdeck : ∀ x s, q (A x, s + c) = q (x, s) := by
    intro x s
    change UniversalCover.proj (Psi (A x, s + c)) = UniversalCover.proj (Psi (x, s))
    rw [← hdeck x s, UniversalCover.proj_deckAct]
  have hqsurj : Function.Surjective q := by
    intro y
    let y' : UniversalCover M :=
      ⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (default : M) y)⟩
    refine ⟨Psi.symm y', ?_⟩
    change UniversalCover.proj (Psi (Psi.symm y')) = y
    rw [Psi.apply_symm_apply]
    rfl
  have hqU : q '' U = univ :=
    (cylinderSlab_image_eq_range q A c hc hqdeck).trans (range_eq_univ.mpr hqsurj)
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have himage : (UniversalCover.proj : UniversalCover M → M) ''
      ((Psi : SphereTwo × ℝ → UniversalCover M) '' U) = univ := by
    rw [← image_comp]
    exact hqU
  have hcover := universalCover_volume_image_le g
    ((Psi : SphereTwo × ℝ → UniversalCover M) '' U) (Psi.toHomeomorph.isOpenMap U hU)
  rw [himage] at hcover
  have hPhiMeas : MeasurableEmbedding (Psi : SphereTwo × ℝ → UniversalCover M) :=
    Psi.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hvolume := (volumeMeasurePreserving_pullbackMetricCross
    (UniversalCover.liftedMetric (I := I) g) Psi).measure_preimage_emb hPhiMeas
      ((Psi : SphereTwo × ℝ → UniversalCover M) '' U)
  have hpre : (Psi : SphereTwo × ℝ → UniversalCover M) ⁻¹'
      ((Psi : SphereTwo × ℝ → UniversalCover M) '' U) = U :=
    Set.preimage_image_eq U
      (show Function.Injective (Psi : SphereTwo × ℝ → UniversalCover M) from Psi.injective)
  rw [hpre] at hvolume
  have hprod : ∀ (p : SphereTwo × ℝ)
      (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) p),
      gP.inner p v w = h.inner p.1 v.1 w.1 + v.2 * w.2 := by
    intro p v w
    change (Diffeomorph.pullbackMetricCross (UniversalCover.liftedMetric (I := I) g) Psi).inner
      p v w = _
    rw [Diffeomorph.pullbackMetricCross_inner]
    exact hproduct p.1 p.2 v.1 w.1 v.2 w.2
  have hprodSeparate : ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      gP.inner (x, s) (v, a) (w, b) = h.inner x v w + a * b :=
    fun x s v w a b => hprod (x, s) (v, a) (w, b)
  calc
    riemannianVolumeMeasure (I := I) (M := M) g univ ≤
        riemannianVolumeMeasure (I := I) (M := UniversalCover M)
          (UniversalCover.liftedMetric (I := I) g)
          ((Psi : SphereTwo × ℝ → UniversalCover M) '' U) := hcover
    _ = riemannianVolumeMeasure (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
        (M := SphereTwo × ℝ) gP U := hvolume.symm
    _ = ENNReal.ofReal (2 * |c|) *
        riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ := by
      rw [riemannianVolumeMeasure_product_real_of_inner_eq h gP hprodSeparate,
        cylinderSlab_cast_apply
          (@BorelSpace.measurable_eq (SphereTwo × ℝ) _
            (@Prod.instMeasurableSpace SphereTwo ℝ _ _) inferInstance)]
      change ((riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h).prod
        (volume : Measure ℝ))
        (univ ×ˢ Ioo (-|c|) |c|) = _
      rw [Measure.prod_prod, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderTranslationSlab.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCylinderNoTranslation.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Set MeasureTheory
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff ENNReal

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private local instance ancientCylinderSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private local instance ancientCylinderSphereNonempty : Nonempty SphereTwo :=
  ⟨⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
    simp only [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩⟩
private local instance ancientCylinderSphereMeasurable : MeasurableSpace SphereTwo := borel SphereTwo
private local instance ancientCylinderSphereBorel : BorelSpace SphereTwo := ⟨rfl⟩
private local instance ancientCylinderSphereC1 : IsManifold (𝓡 2) 1 SphereTwo :=
  IsManifold.of_le (n := ∞) (by decide)

private theorem ancientCylinder_sphere_norm_bound
    (h : SmoothRiemannianMetric (𝓡 2) SphereTwo) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : SphereTwo,
      normSq0S (I := 𝓡 2) h x 4 (metricRm04At (I := 𝓡 2) h x) ≤ K := by
  have hcont := normSq0S_cont (I := 𝓡 2) h (metricRm04 (I := 𝓡 2) h)
  obtain ⟨x, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  exact ⟨_, normSq0S_nonneg (I := 𝓡 2) h x 4 (metricRm04At (I := 𝓡 2) h x),
    fun y => hmax (mem_univ y)⟩

private theorem ancientCylinder_sphere_norm_scale
    (h : SmoothRiemannianMetric (𝓡 2) SphereTwo) (c : ℝ) (hc : 0 < c) (x : SphereTwo) :
    normSq0S (I := 𝓡 2) (scaleMetric c hc h) x 4
        (metricRm04At (I := 𝓡 2) (scaleMetric c hc h) x) =
      (c⁻¹) ^ 2 * normSq0S (I := 𝓡 2) h x 4 (metricRm04At (I := 𝓡 2) h x) := by
  change normSq0S (I := 𝓡 2) (scaleMetric c hc h) x 4
    (metricRm04 (I := 𝓡 2) (scaleMetric c hc h) x) =
      (c⁻¹) ^ 2 * normSq0S (I := 𝓡 2) h x 4 (metricRm04 (I := 𝓡 2) h x)
  rw [metricRm_scale, normSq0S_scale, normSq0S_smul]
  field_simp [hc.ne']

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance ancientCylinderBaseTopology : TopologicalSpace F.M := F.topology
local instance ancientCylinderBaseCharted : ChartedSpace H F.M := F.charted
local instance ancientCylinderBaseSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientCylinderBaseC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance ancientCylinderBaseT2 : T2Space F.M := F.t2
local instance ancientCylinderBaseSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientCylinderBaseInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance ancientCylinderBaseMeasurable : MeasurableSpace F.M := borel F.M
local instance ancientCylinderBaseBorel : BorelSpace F.M := ⟨rfl⟩
local instance ancientCylinderBaseLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance ancientCylinderBaseSemilocallySimplyConnected : SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

theorem ancientKappa_fixed_cylinder_deck_translation_eq_zero {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (T : ℝ) (hT : 0 < T)
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M)
    (hproduct : ∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Psi (x, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
        (2 * (T - t)) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
          x v w + a * b)
    (gamma : FundamentalGroup F.M (default : F.M)) (A : SphereTwo ≃ SphereTwo)
    (c : ℝ) (hdeck : ∀ (x : SphereTwo) (s : ℝ),
      gamma • Psi (x, s) = Psi (A x, s + c)) : c = 0 := by
  by_contra hc
  let _ : ConnectedSpace F.M := hF.connected
  let _ : PathConnectedSpace F.M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hkappa : 0 < kappa := hF.kappa_pos
  let h : SmoothRiemannianMetric (𝓡 2) SphereTwo :=
    roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let Harea : ℝ := (riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ).toReal
  have hHarea : 0 ≤ Harea := ENNReal.toReal_nonneg
  have hHreal : riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ =
      ENNReal.ofReal Harea :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  obtain ⟨K, hK, hnorm⟩ := ancientCylinder_sphere_norm_bound h
  let B := K + 1
  have hB : 0 < B := by dsimp only [B]; linarith
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  have hKB : K ≤ B ^ 4 :=
    (by dsimp only [B]; linarith : K ≤ B).trans (le_self_pow₀ hB1 (by decide : 4 ≠ 0))
  let z := Real.sqrt (2 * T) + 2 * |c| * Harea * B ^ 3 / kappa + 1
  have hquot : 0 ≤ 2 * |c| * Harea * B ^ 3 / kappa := by positivity
  have hz : 0 < z := by dsimp only [z]; positivity
  have hzsqrt : Real.sqrt (2 * T) ≤ z := by dsimp only [z]; linarith
  have hzlarge : 2 * |c| * Harea * B ^ 3 < kappa * z := by
    have hlt : 2 * |c| * Harea * B ^ 3 / kappa < z := by
      dsimp only [z]
      linarith [Real.sqrt_nonneg (2 * T)]
    have h := (div_lt_iff₀ hF.kappa_pos).mp hlt
    simpa only [mul_comm] using h
  let t := T - z ^ 2 / 2
  have ht : t ≤ 0 := by
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg (2 * T)) hz.le).mpr hzsqrt
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * T)] at hsquare
    dsimp only [t]
    linarith
  have hscale : 2 * (T - t) = z ^ 2 := by dsimp only [t]; ring
  have hzsq : 0 < z ^ 2 := sq_pos_of_pos hz
  let hScaled := scaleMetric (z ^ 2) hzsq h
  let gP := Diffeomorph.pullbackMetricCross
    (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)) Psi
  have hprodLift : ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Psi (x, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
        hScaled.inner x v w + a * b := by
    intro x s v w a b
    change (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Psi (x, s))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
        (scaleMetric (z ^ 2) hzsq h).inner x v w + a * b
    rw [hproduct t ht, hscale, scaleMetric_inner]
  have hprodGeneral : ∀ (p : SphereTwo × ℝ)
      (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) p),
      gP.inner p v w = hScaled.inner p.1 v.1 w.1 + v.2 * w.2 := by
    intro p v w
    change (Diffeomorph.pullbackMetricCross
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)) Psi).inner
        p v w = _
    rw [Diffeomorph.pullbackMetricCross_inner]
    exact hprodLift p.1 p.2 v.1 w.1 v.2 w.2
  have hprod : ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      gP.inner (x, s) (v, a) (w, b) = hScaled.inner x v w + a * b :=
    fun x s v w a b => hprodGeneral (x, s) (v, a) (w, b)
  let r := z / B
  have hr : 0 < r := div_pos hz hB
  have hcurvature : ∀ x : F.M,
      r ^ 4 * normSq0S (I := I) (F.S.family.metric t) x 4
        (metricRm04At (I := I) (F.S.family.metric t) x) ≤ 1 := by
    intro x
    let x' : UniversalCover F.M :=
      ⟨x, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (default : F.M) x)⟩
    let p := Psi.symm x'
    have hp : UniversalCover.proj (Psi p) = x := by
      change UniversalCover.proj (Psi (Psi.symm x')) = x
      rw [Psi.apply_symm_apply]
      rfl
    have hnormPoint : normSq0S (I := I) (F.S.family.metric t) x 4
        (metricRm04At (I := I) (F.S.family.metric t) x) ≤ (z ^ 2)⁻¹ ^ 2 * K := by
      calc
        _ = normSq0S (I := I) (UniversalCover.liftedMetric (I := I) (F.S.family.metric t))
            (Psi p) 4 (metricRm04At (I := I)
              (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)) (Psi p)) := by
          rw [UniversalCover.normSq0S_metricRm04At_liftedMetric, hp]
        _ = normSq0S (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) gP p 4
            (metricRm04At (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) gP p) :=
          (metricRmNormSq_pullbackCross
            (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)) Psi p).symm
        _ = normSq0S (I := 𝓡 2) hScaled p.1 4 (metricRm04At (I := 𝓡 2) hScaled p.1) :=
          metricRmNormSq_product_real_of_inner_eq hScaled gP hprod p.1 p.2
        _ = (z ^ 2)⁻¹ ^ 2 * normSq0S (I := 𝓡 2) h p.1 4
            (metricRm04At (I := 𝓡 2) h p.1) := ancientCylinder_sphere_norm_scale h (z ^ 2) hzsq p.1
        _ ≤ (z ^ 2)⁻¹ ^ 2 * K := mul_le_mul_of_nonneg_left (hnorm p.1) (sq_nonneg _)
    calc
      _ ≤ r ^ 4 * ((z ^ 2)⁻¹ ^ 2 * K) :=
        mul_le_mul_of_nonneg_left hnormPoint (pow_nonneg hr.le 4)
      _ = K / B ^ 4 := by dsimp only [r]; field_simp [hz.ne', hB.ne']
      _ ≤ 1 := (div_le_one (pow_pos hB 4)).mpr hKB
  let time : RealTimeInterval.FlowTime ancientTimeInterval := ⟨t, ht⟩
  let ball : FlowMetricBall (I := I) (M := F.M) F.S time := ⟨F.basepoint, r, hr⟩
  have hball : ball.IsSpatiallyRmControlled := by
    intro x _
    simpa only [ball, time, FlowMetricBall.rmNormSq, SolutionFamily.rm04,
      metricRm04_apply, SolutionOn.family] using hcurvature x
  have hlower := (hF.noncollapsed time ball hball).2
  change ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
    riemannianVolumeMeasure (I := I) (M := F.M) (F.S.family.metric t)
      (riemannianBallOf (I := I) (F.S.family.metric t) F.basepoint r) at hlower
  rw [hdim] at hlower
  have htotal := cylinderDeck_translation_total_volume_le
    (F.S.family.metric t) hScaled Psi hprodLift gamma A c hc hdeck
  have hvolscale : riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) hScaled univ =
      ENNReal.ofReal (z ^ 2) * ENNReal.ofReal Harea := by
    change riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo)
      (scaleMetric (z ^ 2) hzsq h) univ = _
    rw [surfaceVolume_scaleMetric h (by simp) (z ^ 2) hzsq, Measure.smul_apply, hHreal]
    rfl
  rw [hvolscale] at htotal
  have hvol := (hlower.trans (measure_mono (subset_univ _))).trans htotal
  have hreal : kappa * r ^ 3 ≤ (2 * |c|) * (z ^ 2 * Harea) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (2 * |c|) * (z ^ 2 * Harea))).mp
    simpa only [ENNReal.ofReal_mul hF.kappa_pos.le, ENNReal.ofReal_pow hr.le,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * |c|), ENNReal.ofReal_mul hzsq.le] using hvol
  have hcancel : kappa * z ≤ 2 * |c| * Harea * B ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hreal (pow_nonneg hB.le 3)
    have hl : (kappa * r ^ 3) * B ^ 3 = (kappa * z) * z ^ 2 := by
      dsimp only [r]
      field_simp [hB.ne']
    have hrhs : ((2 * |c|) * (z ^ 2 * Harea)) * B ^ 3 =
        (2 * |c| * Harea * B ^ 3) * z ^ 2 := by ring
    rw [hl, hrhs] at h
    exact (mul_le_mul_iff_left₀ hzsq).mp h
  exact (not_le_of_gt hzlarge) hcancel

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCylinderNoTranslation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderDeckRepresentation.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
private abbrev CylinderI := (𝓡 2).prod (𝓘(ℝ, ℝ))
local notation "OrthogonalThree" => SphereAmbient ≃ₗᵢ[ℝ] SphereAmbient
local notation "LineIsometry" => ℝ ≃ᵃⁱ[ℝ] ℝ
local notation "CylinderIsometry" => OrthogonalThree × LineIsometry
local notation "sphereMetric" => roundMetric (E := SphereAmbient) (n := 2)

private local instance cylinderRepresentationSphereDimension :
    Fact (Module.finrank ℝ SphereAmbient = 2 + 1) := ⟨by simp⟩

private def cylinderRepresentationSpherePoint : SphereTwo :=
  ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
    simp only [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩

private theorem cylinderRepresentation_deck_eval_injective
    {X : Type*} [TopologicalSpace X] [Inhabited X] (p : UniversalCover X) :
    Function.Injective (fun gamma : FundamentalGroup X (default : X) => gamma • p) := by
  intro gamma delta h
  rcases p with ⟨x, q⟩
  change (⟨x, (FundamentalGroup.toPath gamma⁻¹).trans q⟩ : UniversalCover X) =
    ⟨x, (FundamentalGroup.toPath delta⁻¹).trans q⟩ at h
  have hpaths : (FundamentalGroup.toPath gamma⁻¹).trans q =
      (FundamentalGroup.toPath delta⁻¹).trans q := sigma_mk_injective h
  have hcancel := congrArg
    (fun a : Path.Homotopic.Quotient (default : X) x => a.trans q.symm) hpaths
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at hcancel
  have hinv : gamma⁻¹ = delta⁻¹ := CategoryTheory.End.ext hcancel
  exact inv_injective hinv

section FixedCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

private def cylinderRepresentation_conjugate
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮CylinderI, I⟯ UniversalCover M)
    (gamma : FundamentalGroup M (default : M)) :
    (SphereTwo × ℝ) ≃ₘ⟮CylinderI, CylinderI⟯ (SphereTwo × ℝ) :=
  (Psi.trans (UniversalCover.deckDiffeo (I := I) gamma)).trans Psi.symm

omit [IsManifold I ∞ M] in
private theorem cylinderRepresentation_conjugate_eq
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮CylinderI, I⟯ UniversalCover M)
    (gamma : FundamentalGroup M (default : M)) (p : SphereTwo × ℝ) :
    Psi (cylinderRepresentation_conjugate Psi gamma p) = gamma • Psi p :=
  Psi.apply_symm_apply (gamma • Psi p)

omit [IsManifold I ∞ M] in
private theorem cylinderRepresentation_conjugate_deriv
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮CylinderI, I⟯ UniversalCover M)
    (gamma : FundamentalGroup M (default : M)) (p : SphereTwo × ℝ)
    (v : TangentSpace CylinderI p) :
    mfderiv CylinderI I Psi (cylinderRepresentation_conjugate Psi gamma p)
        (mfderiv CylinderI CylinderI (cylinderRepresentation_conjugate Psi gamma) p v) =
      mfderiv I I (fun q : UniversalCover M => gamma • q) (Psi p)
        (mfderiv CylinderI I Psi p v) := by
  have hfun : (Psi : SphereTwo × ℝ → UniversalCover M) ∘
      cylinderRepresentation_conjugate Psi gamma =
      (fun q : UniversalCover M => gamma • q) ∘ Psi :=
    funext (cylinderRepresentation_conjugate_eq Psi gamma)
  have h := congrArg
    (fun f : SphereTwo × ℝ → UniversalCover M => mfderiv CylinderI I f p v) hfun
  rw [mfderiv_comp_apply p
    (Psi.mdifferentiable (by decide) (cylinderRepresentation_conjugate Psi gamma p))
    ((cylinderRepresentation_conjugate Psi gamma).mdifferentiable (by decide) p) v,
    mfderiv_comp_apply p
      ((UniversalCover.deckAct_contMDiff (I := I) gamma).mdifferentiable
        (by decide) (Psi p)) (Psi.mdifferentiable (by decide) p) v] at h
  exact h

private theorem cylinderRepresentation_metric_preserved
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮CylinderI, I⟯ UniversalCover M)
    (hproduct : ∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) (g t)).inner (Psi (x, s))
          (mfderiv CylinderI I Psi (x, s) (v, a))
          (mfderiv CylinderI I Psi (x, s) (w, b)) =
        (2 * (T - t)) * (sphereMetric).inner x v w + a * b)
    (gamma : FundamentalGroup M (default : M)) (t : ℝ) (ht : t ≤ 0)
    (p : SphereTwo × ℝ) (v w : TangentSpace (𝓡 2) p.1) (a b : ℝ) :
    (2 * (T - t)) * (sphereMetric).inner
        (cylinderRepresentation_conjugate Psi gamma p).1
        (mfderiv CylinderI CylinderI (cylinderRepresentation_conjugate Psi gamma) p (v, a)).1
        (mfderiv CylinderI CylinderI (cylinderRepresentation_conjugate Psi gamma) p (w, b)).1 +
      (mfderiv CylinderI CylinderI (cylinderRepresentation_conjugate Psi gamma) p (v, a)).2 *
        (mfderiv CylinderI CylinderI (cylinderRepresentation_conjugate Psi gamma) p (w, b)).2 =
      (2 * (T - t)) * (sphereMetric).inner p.1 v w + a * b := by
  let Phi := cylinderRepresentation_conjugate Psi gamma
  calc
    _ = (UniversalCover.liftedMetric (I := I) (g t)).inner (Psi (Phi p))
        (mfderiv CylinderI I Psi (Phi p) (mfderiv CylinderI CylinderI Phi p (v, a)))
        (mfderiv CylinderI I Psi (Phi p) (mfderiv CylinderI CylinderI Phi p (w, b))) :=
      (hproduct t ht (Phi p).1 (Phi p).2
        (mfderiv CylinderI CylinderI Phi p (v, a)).1
        (mfderiv CylinderI CylinderI Phi p (w, b)).1
        (mfderiv CylinderI CylinderI Phi p (v, a)).2
        (mfderiv CylinderI CylinderI Phi p (w, b)).2).symm
    _ = (UniversalCover.liftedMetric (I := I) (g t)).inner (gamma • Psi p)
        (mfderiv I I (fun q : UniversalCover M => gamma • q) (Psi p)
          (mfderiv CylinderI I Psi p (v, a)))
        (mfderiv I I (fun q : UniversalCover M => gamma • q) (Psi p)
          (mfderiv CylinderI I Psi p (w, b))) := by
      have hbase : Psi (Phi p) = gamma • Psi p := by
        exact cylinderRepresentation_conjugate_eq Psi gamma p
      have hv :
          mfderiv CylinderI I Psi (Phi p)
              (mfderiv CylinderI CylinderI Phi p (v, a)) =
            mfderiv I I (fun q : UniversalCover M => gamma • q) (Psi p)
              (mfderiv CylinderI I Psi p (v, a)) := by
        exact cylinderRepresentation_conjugate_deriv Psi gamma p (v, a)
      have hw :
          mfderiv CylinderI I Psi (Phi p)
              (mfderiv CylinderI CylinderI Phi p (w, b)) =
            mfderiv I I (fun q : UniversalCover M => gamma • q) (Psi p)
              (mfderiv CylinderI I Psi p (w, b)) := by
        exact cylinderRepresentation_conjugate_deriv Psi gamma p (w, b)
      rw [← hbase, hv, hw]
      rfl
    _ = (UniversalCover.liftedMetric (I := I) (g t)).inner (Psi p)
        (mfderiv CylinderI I Psi p (v, a)) (mfderiv CylinderI I Psi p (w, b)) :=
      UniversalCover.deck_inner (I := I) (g t) gamma (Psi p) _ _
    _ = _ := hproduct t ht p.1 p.2 v w a b

theorem exists_cylinderDeckRepresentation
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮CylinderI, I⟯ UniversalCover M)
    (hproduct : ∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) (g t)).inner (Psi (x, s))
          (mfderiv CylinderI I Psi (x, s) (v, a))
          (mfderiv CylinderI I Psi (x, s) (w, b)) =
        (2 * (T - t)) * (sphereMetric).inner x v w + a * b) :
    ∃ rho : FundamentalGroup M (default : M) →* CylinderIsometry,
      Function.Injective rho ∧
      (∀ (gamma : FundamentalGroup M (default : M)) (x : SphereTwo) (s : ℝ),
        gamma • Psi (x, s) = Psi (sphereDiffeo (n := 2) (rho gamma).1 x, (rho gamma).2 s)) ∧
      ∀ delta : CylinderIsometry, delta ∈ rho.range → delta ≠ 1 →
        ∀ p : SphereTwo × ℝ,
          (delta.1 (p.1 : SphereAmbient), delta.2 p.2) ≠ ((p.1 : SphereAmbient), p.2) := by
  classical
  let Phi := cylinderRepresentation_conjugate Psi
  have hPhiOne (p : SphereTwo × ℝ) : Phi 1 p = p := by
    change Psi.symm ((1 : FundamentalGroup M (default : M)) • Psi p) = p
    rw [one_smul, Psi.symm_apply_apply]
  have hPhiMul (gamma delta : FundamentalGroup M (default : M)) (p : SphereTwo × ℝ) :
      Phi (gamma * delta) p = Phi gamma (Phi delta p) := by
    change Psi.symm ((gamma * delta) • Psi p) =
      Psi.symm (gamma • Psi (Psi.symm (delta • Psi p)))
    rw [Psi.apply_symm_apply, mul_smul]
  have hsplit (gamma : FundamentalGroup M (default : M)) :
      ∃ (A : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo) (b : LineIsometry),
        (∀ (x : SphereTwo) (v w : TangentSpace (𝓡 2) x),
          (sphereMetric).inner (A x)
              (mfderiv (𝓡 2) (𝓡 2) A x v) (mfderiv (𝓡 2) (𝓡 2) A x w) =
            (sphereMetric).inner x v w) ∧
        ∀ (x : SphereTwo) (s : ℝ), Phi gamma (x, s) = (A x, b s) := by
    have ht : ∀ t : ℝ, t = -1 ∨ t = 0 → t ≤ 0 := by
      intro t ht
      rcases ht with rfl | rfl <;> norm_num
    obtain ⟨A, b, hA, hfactor, -⟩ := cylinderDeck_exists_product_affine
      (Phi gamma) (T := T) (t₀ := -1) (t₁ := 0) (by norm_num)
      (fun t ht' p v w a b =>
        cylinderRepresentation_metric_preserved g T Psi hproduct gamma t (ht t ht') p v w a b)
    exact ⟨A, b, hA, hfactor⟩
  choose A b hA hfactor using hsplit
  let p₀ : SphereTwo := cylinderRepresentationSpherePoint
  have hAOne (x : SphereTwo) : A 1 x = x :=
    (congrArg Prod.fst (hfactor 1 x 0)).symm.trans (congrArg Prod.fst (hPhiOne (x, 0)))
  have hAMul (gamma delta : FundamentalGroup M (default : M)) (x : SphereTwo) :
      A (gamma * delta) x = A gamma (A delta x) := by
    have h := hPhiMul gamma delta (x, 0)
    rw [hfactor (gamma * delta) x 0, hfactor delta x 0,
      hfactor gamma (A delta x) (b delta 0)] at h
    exact congrArg Prod.fst h
  have hbOne (s : ℝ) : b 1 s = s :=
    (congrArg Prod.snd (hfactor 1 p₀ s)).symm.trans (congrArg Prod.snd (hPhiOne (p₀, s)))
  have hbMul (gamma delta : FundamentalGroup M (default : M)) (s : ℝ) :
      b (gamma * delta) s = b gamma (b delta s) := by
    have h := hPhiMul gamma delta (p₀, s)
    rw [hfactor (gamma * delta) p₀ s, hfactor delta p₀ s,
      hfactor gamma (A delta p₀) (b delta s)] at h
    exact congrArg Prod.snd h
  obtain ⟨rhoSphere, hrhoSphere⟩ := orth_rep_of_iso (n := 2) A (by decide)
    hAOne hAMul (fun gamma x v w => (hA gamma x v w).symm)
  let rhoLine : FundamentalGroup M (default : M) →* LineIsometry := {
    toFun := b
    map_one' := AffineIsometryEquiv.ext hbOne
    map_mul' gamma delta := AffineIsometryEquiv.ext (hbMul gamma delta) }
  let rho := rhoSphere.prod rhoLine
  have hdeck (gamma : FundamentalGroup M (default : M)) (x : SphereTwo) (s : ℝ) :
      gamma • Psi (x, s) = Psi (sphereDiffeo (n := 2) (rho gamma).1 x, (rho gamma).2 s) := by
    change gamma • Psi (x, s) = Psi (sphereDiffeo (n := 2) (rhoSphere gamma) x, b gamma s)
    rw [hrhoSphere gamma]
    have h := congrArg Psi (hfactor gamma x s)
    change Psi (Psi.symm (gamma • Psi (x, s))) = Psi (A gamma x, b gamma s) at h
    rw [Psi.apply_symm_apply] at h
    exact h
  have hinjective : Function.Injective rho := by
    intro gamma delta h
    apply cylinderRepresentation_deck_eval_injective (Psi (p₀, 0))
    change gamma • Psi (p₀, 0) = delta • Psi (p₀, 0)
    rw [hdeck, hdeck, h]
  refine ⟨rho, hinjective, hdeck, ?_⟩
  intro delta hdelta hne p hfixed
  obtain ⟨gamma, hgamma⟩ := MonoidHom.mem_range.mp hdelta
  have hsphere : sphereDiffeo (n := 2) delta.1 p.1 = p.1 :=
    Subtype.ext (congrArg Prod.fst hfixed)
  have hline : delta.2 p.2 = p.2 := congrArg Prod.snd hfixed
  have hact : gamma • Psi p = Psi p := by
    rw [hdeck gamma p.1 p.2, hgamma, hsphere, hline]
  have hgammaOne : gamma = 1 := cylinderRepresentation_deck_eval_injective (Psi p)
    (hact.trans (one_smul (FundamentalGroup M (default : M)) (Psi p)).symm)
  apply hne
  rw [← hgamma, hgammaOne, map_one]

end FixedCylinder

section AncientFlow

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance cylinderRepresentationBaseTopology : TopologicalSpace F.M := F.topology
local instance cylinderRepresentationBaseCharted : ChartedSpace H F.M := F.charted
local instance cylinderRepresentationBaseSmooth : IsManifold I ∞ F.M := F.smooth
local instance cylinderRepresentationBaseInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance cylinderRepresentationBaseT2 : T2Space F.M := F.t2
local instance cylinderRepresentationBaseSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance cylinderRepresentationBaseLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance cylinderRepresentationBaseSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

theorem ancientKappa_exists_cylinderDeckRepresentation {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (T : ℝ) (hT : 0 < T)
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮CylinderI, I⟯ UniversalCover F.M)
    (hproduct : ∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Psi (x, s))
          (mfderiv CylinderI I Psi (x, s) (v, a))
          (mfderiv CylinderI I Psi (x, s) (w, b)) =
        (2 * (T - t)) * (sphereMetric).inner x v w + a * b) :
    ∃ rho : FundamentalGroup F.M (default : F.M) →* CylinderIsometry,
      Function.Injective rho ∧
      (∀ (gamma : FundamentalGroup F.M (default : F.M)) (x : SphereTwo) (s : ℝ),
        gamma • Psi (x, s) = Psi (sphereDiffeo (n := 2) (rho gamma).1 x, (rho gamma).2 s)) ∧
      (∀ delta : CylinderIsometry, delta ∈ rho.range → delta ≠ 1 →
        ∀ p : SphereTwo × ℝ,
          (delta.1 (p.1 : SphereAmbient), delta.2 p.2) ≠ ((p.1 : SphereAmbient), p.2)) ∧
      ∀ delta : CylinderIsometry, delta ∈ rho.range → ∀ c : ℝ,
        delta.2 = AffineIsometryEquiv.vaddConst ℝ c → c = 0 := by
  obtain ⟨rho, hinjective, hdeck, hfree⟩ :=
    exists_cylinderDeckRepresentation (F.S.family.metric) T Psi hproduct
  refine ⟨rho, hinjective, hdeck, hfree, ?_⟩
  intro delta hdelta c hc
  obtain ⟨gamma, hgamma⟩ := MonoidHom.mem_range.mp hdelta
  apply ancientKappa_fixed_cylinder_deck_translation_eq_zero F hF hdim T hT Psi hproduct
    gamma (sphereDiffeo (n := 2) (rho gamma).1).toEquiv c
  intro x s
  rw [hdeck]
  apply congrArg Psi
  apply Prod.ext
  · rfl
  · change (rho gamma).2 s = s + c
    rw [hgamma, hc]
    rfl

end AncientFlow

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderDeckRepresentation.lean ======
