import Submission.KlainZonoids

open LeanEval.ConvexGeometry
open Filter MeasureTheory
open scoped Classical Pointwise Topology

namespace Submission

noncomputable def convexBodySupportPoint {n : ℕ} (body : ConvexBody (E n))
    (functional : StrongDual ℝ (E n)) : E n :=
  Classical.choose
    (body.isCompact.exists_isMaxOn body.nonempty
      functional.continuous.continuousOn)

theorem convexBodySupportPoint_mem {n : ℕ} (body : ConvexBody (E n))
    (functional : StrongDual ℝ (E n)) :
    convexBodySupportPoint body functional ∈ body :=
  (Classical.choose_spec
    (body.isCompact.exists_isMaxOn body.nonempty
      functional.continuous.continuousOn)).1

noncomputable def convexBodyDualSupport {n : ℕ} (body : ConvexBody (E n))
    (functional : StrongDual ℝ (E n)) : ℝ :=
  functional (convexBodySupportPoint body functional)

theorem le_convexBodyDualSupport {n : ℕ} (body : ConvexBody (E n))
    (functional : StrongDual ℝ (E n)) {point : E n} (hpoint : point ∈ body) :
    functional point ≤ convexBodyDualSupport body functional := by
  exact (Classical.choose_spec
    (body.isCompact.exists_isMaxOn body.nonempty
      functional.continuous.continuousOn)).2 hpoint

theorem convexBodyDualSupport_add {n : ℕ} (first second : ConvexBody (E n))
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (first + second) functional =
      convexBodyDualSupport first functional +
        convexBodyDualSupport second functional := by
  apply le_antisymm
  · have hpoint := convexBodySupportPoint_mem (first + second) functional
    change convexBodySupportPoint (first + second) functional ∈
      (first : Set (E n)) + (second : Set (E n)) at hpoint
    obtain ⟨firstPoint, hfirst, secondPoint, hsecond, hsum⟩ := hpoint
    rw [convexBodyDualSupport, ← hsum, map_add]
    exact add_le_add
      (le_convexBodyDualSupport first functional hfirst)
      (le_convexBodyDualSupport second functional hsecond)
  · have hsum :
        convexBodySupportPoint first functional +
            convexBodySupportPoint second functional ∈ first + second := by
      change convexBodySupportPoint first functional +
          convexBodySupportPoint second functional ∈
        (first : Set (E n)) + (second : Set (E n))
      exact ⟨convexBodySupportPoint first functional,
        convexBodySupportPoint_mem first functional,
        convexBodySupportPoint second functional,
        convexBodySupportPoint_mem second functional, rfl⟩
    calc
      convexBodyDualSupport first functional +
          convexBodyDualSupport second functional =
          functional
            (convexBodySupportPoint first functional +
              convexBodySupportPoint second functional) := by
            simp only [convexBodyDualSupport, map_add]
      _ ≤ convexBodyDualSupport (first + second) functional :=
        le_convexBodyDualSupport (first + second) functional hsum

theorem convexBody_eq_of_dualSupport_eq {n : ℕ}
    {first second : ConvexBody (E n)}
    (hsupport : ∀ functional : StrongDual ℝ (E n),
      convexBodyDualSupport first functional =
        convexBodyDualSupport second functional) :
    first = second := by
  apply ConvexBody.ext
  apply Set.Subset.antisymm
  · intro point hpoint
    by_contra hnot
    obtain ⟨functional, level, hsecond, hpointLevel⟩ :=
      geometric_hahn_banach_closed_point second.convex second.isClosed hnot
    have hsupport_lt : convexBodyDualSupport second functional < level := by
      exact hsecond _ (convexBodySupportPoint_mem second functional)
    have hpoint_le := le_convexBodyDualSupport first functional hpoint
    rw [hsupport functional] at hpoint_le
    exact (not_lt_of_ge hpoint_le) (hsupport_lt.trans hpointLevel)
  · intro point hpoint
    by_contra hnot
    obtain ⟨functional, level, hfirst, hpointLevel⟩ :=
      geometric_hahn_banach_closed_point first.convex first.isClosed hnot
    have hsupport_lt : convexBodyDualSupport first functional < level := by
      exact hfirst _ (convexBodySupportPoint_mem first functional)
    have hpoint_le := le_convexBodyDualSupport second functional hpoint
    rw [← hsupport functional] at hpoint_le
    exact (not_lt_of_ge hpoint_le) (hsupport_lt.trans hpointLevel)

theorem convexBodyDualSupport_negBody {n : ℕ} (body : ConvexBody (E n))
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (negBody body) functional =
      convexBodyDualSupport body (-functional) := by
  apply le_antisymm
  · have hpoint := convexBodySupportPoint_mem (negBody body) functional
    have hnegPoint : -convexBodySupportPoint (negBody body) functional ∈ body := by
      change convexBodySupportPoint (negBody body) functional ∈
        -(body : Set (E n)) at hpoint
      exact Set.mem_neg.mp hpoint
    have hle := le_convexBodyDualSupport body (-functional) hnegPoint
    calc
      convexBodyDualSupport (negBody body) functional =
          functional (convexBodySupportPoint (negBody body) functional) := rfl
      _ = (-functional) (-convexBodySupportPoint (negBody body) functional) := by
        simp
      _ ≤ convexBodyDualSupport body (-functional) := hle
  · have hpoint : -convexBodySupportPoint body (-functional) ∈ negBody body := by
      change -convexBodySupportPoint body (-functional) ∈ -(body : Set (E n))
      rw [Set.mem_neg, neg_neg]
      exact convexBodySupportPoint_mem body (-functional)
    have hle := le_convexBodyDualSupport (negBody body) functional hpoint
    calc
      convexBodyDualSupport body (-functional) =
          (-functional) (convexBodySupportPoint body (-functional)) := rfl
      _ = functional (-convexBodySupportPoint body (-functional)) := by simp
      _ ≤ convexBodyDualSupport (negBody body) functional := hle

@[simp] theorem dist_negBody {n : ℕ} (first second : ConvexBody (E n)) :
    dist (negBody first) (negBody second) = dist first second := by
  change Metric.hausdorffDist (negBody first : Set (E n))
      (negBody second : Set (E n)) =
    Metric.hausdorffDist (first : Set (E n)) (second : Set (E n))
  rw [negBody_image, negBody_image,
    Metric.hausdorffDist_image (LinearIsometryEquiv.neg ℝ).isometry]

theorem isometry_negBody (n : ℕ) :
    Isometry (@negBody n) :=
  Isometry.of_dist_eq fun first second => dist_negBody first second

noncomputable abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : E n) 1

noncomputable def sphereSurfaceMeasure (n : ℕ) : Measure (UnitSphere n) :=
  volume.toSphere

noncomputable def sphereCosineTransform {n : ℕ}
    (density : C(UnitSphere n, ℝ)) (functional : StrongDual ℝ (E n)) : ℝ :=
  ∫ direction : UnitSphere n,
    |functional direction.1| * density direction ∂sphereSurfaceMeasure n

theorem sphereCosineIntegrable {n : ℕ} (density : C(UnitSphere n, ℝ))
    (functional : StrongDual ℝ (E n)) :
    Integrable (fun direction : UnitSphere n =>
      |functional direction.1| * density direction)
      (sphereSurfaceMeasure n) := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure n) := by
    unfold sphereSurfaceMeasure
    infer_instance
  have hcontinuous : Continuous
      (fun direction : UnitSphere n =>
        |functional direction.1| * density direction) := by
    fun_prop
  have hintegrable := hcontinuous.continuousOn.integrableOn_compact
    (μ := sphereSurfaceMeasure n) isCompact_univ
  exact integrableOn_univ.mp hintegrable

theorem sphereCosineTransform_add {n : ℕ}
    (first second : C(UnitSphere n, ℝ))
    (functional : StrongDual ℝ (E n)) :
    sphereCosineTransform (first + second) functional =
      sphereCosineTransform first functional +
        sphereCosineTransform second functional := by
  simp only [sphereCosineTransform, ContinuousMap.add_apply, mul_add]
  exact integral_add
    (sphereCosineIntegrable first functional)
    (sphereCosineIntegrable second functional)

theorem sphereCosineTransform_neg_functional {n : ℕ}
    (density : C(UnitSphere n, ℝ)) (functional : StrongDual ℝ (E n)) :
    sphereCosineTransform density (-functional) =
      sphereCosineTransform density functional := by
  simp only [sphereCosineTransform, neg_apply, abs_neg]

noncomputable def constantSphereDensity (n : ℕ) (value : ℝ) :
    C(UnitSphere n, ℝ) :=
  ContinuousMap.const _ value

noncomputable def shiftedSphereDensity {n : ℕ}
    (density : C(UnitSphere n, ℝ)) (offset : ℝ) : C(UnitSphere n, ℝ) :=
  constantSphereDensity n offset + density

@[simp] theorem shiftedSphereDensity_apply {n : ℕ}
    (density : C(UnitSphere n, ℝ)) (offset : ℝ) (direction : UnitSphere n) :
    shiftedSphereDensity density offset direction = offset + density direction :=
  rfl

structure CosineZonoidApproximation {n : ℕ}
    (density : C(UnitSphere n, ℝ)) where
  nonnegative : ∀ direction, 0 ≤ density direction
  body : ConvexBody (E n)
  approximants : ℕ → ConvexBody (E n)
  approximants_zonotope : ∀ index, IsZonotopeBody (approximants index)
  approximants_tendsto : Tendsto approximants atTop (𝓝 body)
  support_eq : ∀ functional : StrongDual ℝ (E n),
    convexBodyDualSupport body functional =
      sphereCosineTransform density functional

theorem CosineZonoidApproximation.isZonoidBody {n : ℕ}
    {density : C(UnitSphere n, ℝ)}
    (approximation : CosineZonoidApproximation density) :
    IsZonoidBody approximation.body :=
  ⟨approximation.approximants, approximation.approximants_zonotope,
    approximation.approximants_tendsto⟩

structure SmoothCenteredCosineCertificate {n : ℕ}
    (body : ConvexBody (E n)) where
  density : C(UnitSphere n, ℝ)
  offset : ℝ
  offset_nonnegative : 0 ≤ offset
  shifted_nonnegative : ∀ direction, 0 ≤ offset + density direction
  support_eq : ∀ functional : StrongDual ℝ (E n),
    convexBodyDualSupport body functional =
      sphereCosineTransform density functional
  constant_approximation :
    CosineZonoidApproximation (constantSphereDensity n offset)
  shifted_approximation :
    CosineZonoidApproximation (shiftedSphereDensity density offset)

theorem SmoothCenteredCosineCertificate.exists_zonoid_difference {n : ℕ}
    {body : ConvexBody (E n)}
    (certificate : SmoothCenteredCosineCertificate body) :
    ∃ first second : ConvexBody (E n),
      IsZonoidBody first ∧ IsZonoidBody second ∧ body + first = second := by
  refine ⟨certificate.constant_approximation.body,
    certificate.shifted_approximation.body,
    certificate.constant_approximation.isZonoidBody,
    certificate.shifted_approximation.isZonoidBody, ?_⟩
  apply convexBody_eq_of_dualSupport_eq
  intro functional
  rw [convexBodyDualSupport_add, certificate.support_eq,
    certificate.constant_approximation.support_eq,
    certificate.shifted_approximation.support_eq,
    shiftedSphereDensity, sphereCosineTransform_add]
  ac_rfl

def IsSmoothCenteredCosineBody {n : ℕ} (body : ConvexBody (E n)) : Prop :=
  ∃ (density : C(UnitSphere n, ℝ)) (offset : ℝ),
    0 ≤ offset ∧
      (∀ direction, 0 ≤ offset + density direction) ∧
      ∀ functional : StrongDual ℝ (E n),
        convexBodyDualSupport body functional =
          sphereCosineTransform density functional

theorem IsSmoothCenteredCosineBody.isOriginSymmetric {n : ℕ}
    {body : ConvexBody (E n)} (hbody : IsSmoothCenteredCosineBody body) :
    negBody body = body := by
  obtain ⟨density, _offset, _hoffset, _hshifted, hsupport⟩ := hbody
  apply convexBody_eq_of_dualSupport_eq
  intro functional
  rw [convexBodyDualSupport_negBody, hsupport, hsupport,
    sphereCosineTransform_neg_functional]

def IsSmoothCenteredCosineApproximable {n : ℕ}
    (body : ConvexBody (E n)) : Prop :=
  ∃ approximants : ℕ → ConvexBody (E n),
    (∀ index, IsSmoothCenteredCosineBody (approximants index)) ∧
      Tendsto approximants atTop (𝓝 body)

theorem IsSmoothCenteredCosineBody.isApproximable {n : ℕ}
    {body : ConvexBody (E n)} (hbody : IsSmoothCenteredCosineBody body) :
    IsSmoothCenteredCosineApproximable body :=
  ⟨fun _ => body, fun _ => hbody, tendsto_const_nhds⟩

theorem IsSmoothCenteredCosineApproximable.isOriginSymmetric {n : ℕ}
    {body : ConvexBody (E n)}
    (hbody : IsSmoothCenteredCosineApproximable body) :
    negBody body = body := by
  obtain ⟨approximants, hsmooth, happroximants⟩ := hbody
  have hneg : Tendsto (fun index => negBody (approximants index)) atTop
      (𝓝 (negBody body)) :=
    (isometry_negBody n).continuous.continuousAt.tendsto.comp happroximants
  have hfunctions : (fun index => negBody (approximants index)) = approximants := by
    funext index
    exact (hsmooth index).isOriginSymmetric
  rw [hfunctions] at hneg
  exact tendsto_nhds_unique hneg happroximants

end Submission
