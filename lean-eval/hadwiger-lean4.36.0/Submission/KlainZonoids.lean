import Submission.KlainPolytopeSegmentCertificate

open LeanEval.ConvexGeometry
open Filter
open scoped Classical Pointwise Topology

namespace Submission

noncomputable def addSegments {n : ℕ} :
    ConvexBody (E n) → List (E n) → ConvexBody (E n)
  | body, [] => body
  | body, segment :: segments => segmentSweep (addSegments body segments) segment

@[simp] theorem addSegments_nil {n : ℕ} (body : ConvexBody (E n)) :
    addSegments body [] = body := rfl

@[simp] theorem addSegments_cons {n : ℕ} (body : ConvexBody (E n))
    (segment : E n) (segments : List (E n)) :
    addSegments body (segment :: segments) =
      segmentSweep (addSegments body segments) segment := rfl

theorem addSegments_eq_add {n : ℕ} (body : ConvexBody (E n))
    (segments : List (E n)) :
    addSegments body segments = body + addSegments 0 segments := by
  induction segments with
  | nil => simp
  | cons segment segments ih =>
      rw [addSegments_cons, addSegments_cons, segmentSweep, segmentSweep, ih]
      ac_rfl

noncomputable def zonotopeBody {n : ℕ} (segments : List (E n))
    (translation : E n) : ConvexBody (E n) :=
  translateBody (addSegments 0 segments) translation

def IsZonotopeBody {n : ℕ} (body : ConvexBody (E n)) : Prop :=
  ∃ (segments : List (E n)) (translation : E n),
    body = zonotopeBody segments translation

theorem add_translateBody {n : ℕ} (first second : ConvexBody (E n))
    (translation : E n) :
    first + translateBody second translation =
      translateBody (first + second) translation := by
  apply ConvexBody.ext
  ext point
  simp only [ConvexBody.coe_add, coe_translateBody, Set.mem_add, Set.mem_image]
  constructor
  · rintro ⟨firstPoint, hfirst, translatedPoint,
      ⟨secondPoint, hsecond, rfl⟩, rfl⟩
    exact ⟨firstPoint + secondPoint,
      ⟨firstPoint, hfirst, secondPoint, hsecond, rfl⟩, by abel⟩
  · rintro ⟨sumPoint,
      ⟨firstPoint, hfirst, secondPoint, hsecond, rfl⟩, rfl⟩
    exact ⟨firstPoint, hfirst, secondPoint + translation,
      ⟨secondPoint, hsecond, rfl⟩, by abel⟩

theorem add_zonotopeBody {n : ℕ} (body : ConvexBody (E n))
    (segments : List (E n)) (translation : E n) :
    body + zonotopeBody segments translation =
      translateBody (addSegments body segments) translation := by
  rw [zonotopeBody, add_translateBody]
  congr 1
  exact (addSegments_eq_add body segments).symm

theorem normalizeSimpleValuation_addSegments_eq {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (body : ConvexBody (E (n + 1))) (segments : List (E (n + 1))) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
        (addSegments body segments) =
      (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) body := by
  induction segments with
  | nil => rfl
  | cons segment segments ih =>
      rw [addSegments_cons,
        normalizeSimpleValuation_segmentSweep_eq hlower f hsimple segment,
        ih]

theorem normalizeSimpleValuation_add_zonotopeBody_eq {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (body : ConvexBody (E (n + 1))) (segments : List (E (n + 1)))
    (translation : E (n + 1)) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
        (body + zonotopeBody segments translation) =
      (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) body := by
  rw [add_zonotopeBody, valuation_translateBody,
    normalizeSimpleValuation_addSegments_eq hlower f hsimple]

theorem normalizeSimpleValuation_add_zonotope_eq {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (body zonotope : ConvexBody (E (n + 1)))
    (hzonotope : IsZonotopeBody zonotope) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
        (body + zonotope) =
      (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) body := by
  obtain ⟨segments, translation, rfl⟩ := hzonotope
  exact normalizeSimpleValuation_add_zonotopeBody_eq
    hlower f hsimple body segments translation

theorem dist_const_add_convexBody_le {n : ℕ}
    (fixed first second : ConvexBody (E n)) :
    dist (fixed + first) (fixed + second) ≤ dist first second := by
  change Metric.hausdorffDist
      ((fixed + first : ConvexBody (E n)) : Set (E n))
      ((fixed + second : ConvexBody (E n)) : Set (E n)) ≤
    Metric.hausdorffDist (first : Set (E n)) (second : Set (E n))
  apply Metric.hausdorffDist_le_of_mem_dist Metric.hausdorffDist_nonneg
  · intro point hpoint
    obtain ⟨fixedPoint, hfixed, firstPoint, hfirst, rfl⟩ := hpoint
    obtain ⟨secondPoint, hsecond, hdist⟩ :=
      second.isCompact.exists_infDist_eq_dist second.nonempty firstPoint
    refine ⟨fixedPoint + secondPoint,
      ⟨fixedPoint, hfixed, secondPoint, hsecond, rfl⟩, ?_⟩
    rw [dist_add_left, ← hdist]
    exact Metric.infDist_le_hausdorffDist_of_mem hfirst
      ConvexBody.hausdorffEDist_ne_top
  · intro point hpoint
    obtain ⟨fixedPoint, hfixed, secondPoint, hsecond, rfl⟩ := hpoint
    obtain ⟨firstPoint, hfirst, hdist⟩ :=
      first.isCompact.exists_infDist_eq_dist first.nonempty secondPoint
    refine ⟨fixedPoint + firstPoint,
      ⟨fixedPoint, hfixed, firstPoint, hfirst, rfl⟩, ?_⟩
    rw [dist_add_left, ← hdist, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hsecond
      ConvexBody.hausdorffEDist_ne_top

theorem lipschitzWith_const_add_convexBody {n : ℕ}
    (fixed : ConvexBody (E n)) :
    LipschitzWith 1 (fun body : ConvexBody (E n) => fixed + body) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro first second
  simpa only [NNReal.coe_one, one_mul] using
    dist_const_add_convexBody_le fixed first second

def IsZonoidBody {n : ℕ} (body : ConvexBody (E n)) : Prop :=
  ∃ approximants : ℕ → ConvexBody (E n),
    (∀ index, IsZonotopeBody (approximants index)) ∧
      Tendsto approximants atTop (𝓝 body)

theorem IsZonotopeBody.isZonoidBody {n : ℕ} {body : ConvexBody (E n)}
    (hbody : IsZonotopeBody body) : IsZonoidBody body := by
  refine ⟨fun _ => body, fun _ => hbody, tendsto_const_nhds⟩

theorem normalizeSimpleValuation_add_zonoid_eq {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (body zonoid : ConvexBody (E (n + 1)))
    (hzonoid : IsZonoidBody zonoid) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
        (body + zonoid) =
      (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) body := by
  obtain ⟨approximants, hzonotopes, happroximants⟩ := hzonoid
  have hadd : Tendsto (fun index => body + approximants index) atTop
      (𝓝 (body + zonoid)) :=
    (lipschitzWith_const_add_convexBody body).continuous.continuousAt.tendsto.comp
      happroximants
  have hvalues : Tendsto
      (fun index =>
        (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
          (body + approximants index))
      atTop
      (𝓝 ((normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
        (body + zonoid))) :=
    (normalizeSimpleValuation f).2.1.continuousAt.tendsto.comp hadd
  have hfunctions :
      (fun index =>
        (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
          (body + approximants index)) =
        (fun _ =>
          (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) body) := by
    funext index
    exact normalizeSimpleValuation_add_zonotope_eq
      hlower f hsimple body (approximants index) (hzonotopes index)
  rw [hfunctions] at hvalues
  exact tendsto_nhds_unique hvalues tendsto_const_nhds

theorem affineSpan_zero_convexBody_ne_top {n : ℕ} :
    affineSpan ℝ ((0 : ConvexBody (E (n + 1))) : Set (E (n + 1))) ≠ ⊤ := by
  let direction : E (n + 1) := EuclideanSpace.single (Fin.last n) 1
  have hdirection : direction ≠ 0 := by
    intro hzero
    have hnorm : ‖direction‖ = 0 := by rw [hzero, norm_zero]
    dsimp only [direction] at hnorm
    rw [PiLp.norm_single 2 (fun _ : Fin (n + 1) => ℝ), norm_one] at hnorm
    exact one_ne_zero hnorm
  intro htop
  have hmem : direction ∈
      affineSpan ℝ ((0 : ConvexBody (E (n + 1))) : Set (E (n + 1))) := by
    rw [htop]
    exact AffineSubspace.mem_top ℝ _ _
  apply hdirection
  apply (AffineSubspace.mem_affineSpan_singleton ℝ (E (n + 1))).mp
  rw [ConvexBody.coe_zero, ← Set.singleton_zero] at hmem
  exact hmem

theorem normalizeSimpleValuation_zonoid_eq_zero {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (zonoid : ConvexBody (E (n + 1))) (hzonoid : IsZonoidBody zonoid) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) zonoid = 0 := by
  calc
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) zonoid =
        (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
          (0 : ConvexBody (E (n + 1))) := by
      simpa only [zero_add] using
        (normalizeSimpleValuation_add_zonoid_eq hlower f hsimple
          (0 : ConvexBody (E (n + 1))) zonoid hzonoid)
    _ = 0 := normalizeSimpleValuation_isSimple f hsimple
      (0 : ConvexBody (E (n + 1))) affineSpan_zero_convexBody_ne_top

end Submission
