import Submission.KlainSegmentSweep
import Submission.PolytopeApproximation

open LeanEval.ConvexGeometry
open Filter
open scoped Classical NNReal Pointwise RealInnerProductSpace Topology

namespace Submission

noncomputable def segmentLinearMap {n : ℕ} (segment : E n) : ℝ →ₗ[ℝ] E n where
  toFun t := t • segment
  map_add' s t := add_smul s t segment
  map_smul' s t := by
    simp only [RingHom.id_apply]
    module

@[simp] theorem segmentLinearMap_apply {n : ℕ} (segment : E n) (t : ℝ) :
    segmentLinearMap segment t = t • segment := rfl

noncomputable def segmentBody {n : ℕ} (segment : E n) : ConvexBody (E n) where
  carrier := segmentLinearMap segment '' Set.Icc 0 1
  convex' := (convex_Icc (0 : ℝ) 1).linear_image (segmentLinearMap segment)
  isCompact' := isCompact_Icc.image
    (segmentLinearMap segment).continuous_of_finiteDimensional
  nonempty' := ⟨0, ⟨0, by simp, by simp⟩⟩

@[simp] theorem coe_segmentBody {n : ℕ} (segment : E n) :
    (segmentBody segment : Set (E n)) =
      (fun t : ℝ => t • segment) '' Set.Icc 0 1 := rfl

theorem coe_segmentBody_eq_segment {n : ℕ} (segmentVector : E n) :
    (segmentBody segmentVector : Set (E n)) =
      segment ℝ 0 segmentVector := by
  rw [coe_segmentBody, segment_eq_image_lineMap]
  apply Set.image_congr
  intro t ht
  rw [AffineMap.lineMap_apply_module']
  simp

@[simp] theorem zero_mem_segmentBody {n : ℕ} (segment : E n) :
    (0 : E n) ∈ segmentBody segment := by
  exact ⟨0, by simp, by simp⟩

@[simp] theorem segment_mem_segmentBody {n : ℕ} (segment : E n) :
    segment ∈ segmentBody segment := by
  exact ⟨1, by simp, by simp⟩

noncomputable def segmentSweep {n : ℕ} (K : ConvexBody (E n))
    (segment : E n) : ConvexBody (E n) :=
  K + segmentBody segment

@[simp] theorem coe_segmentSweep {n : ℕ} (K : ConvexBody (E n))
    (segment : E n) :
    (segmentSweep K segment : Set (E n)) =
      (K : Set (E n)) + (segmentBody segment : Set (E n)) := by
  rfl

theorem mem_segmentSweep_iff {n : ℕ} (K : ConvexBody (E n))
    (segment y : E n) :
    y ∈ segmentSweep K segment ↔
      ∃ x ∈ K, ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • segment := by
  rw [show y ∈ segmentSweep K segment ↔
      y ∈ (segmentSweep K segment : Set (E n)) by rfl,
    coe_segmentSweep]
  constructor
  · rintro ⟨x, hx, z, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨x, hx, t, ht, rfl⟩
  · rintro ⟨x, hx, t, ht, rfl⟩
    exact ⟨x, hx, t • segment, ⟨t, ht, rfl⟩, rfl⟩

theorem continuous_segmentSweep {n : ℕ} (segment : E n) :
    Continuous (fun K : ConvexBody (E n) => segmentSweep K segment) := by
  simpa only [segmentSweep] using continuous_add_right (segmentBody segment)

theorem tendsto_segmentSweep {n : ℕ} {α : Type*} {l : Filter α}
    {K : ConvexBody (E n)} {bodies : α → ConvexBody (E n)}
    (hbodies : Tendsto bodies l (𝓝 K)) (segment : E n) :
    Tendsto (fun i => segmentSweep (bodies i) segment) l
      (𝓝 (segmentSweep K segment)) :=
  (continuous_segmentSweep segment).continuousAt.tendsto.comp hbodies

theorem simpleValuation_segmentSweep_eq_of_certificate {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (K : ConvexBody (E (n + 1))) (segment : E (n + 1))
    (certificate : SegmentSweepCertificate K (segmentSweep K segment)) :
    (f : ConvexBody (E (n + 1)) → ℝ) (segmentSweep K segment) =
      (f : ConvexBody (E (n + 1)) → ℝ) K :=
  certificate.simpleValuation_eq_base hlower f hsimple hcube

theorem simpleValuation_segmentSweep_eq_of_polytope_invariance {n : ℕ}
    (f : valuations (n + 1)) (segment : E (n + 1))
    (hpoly : ∀ P : ConvexBody (E (n + 1)), IsPolytopeBody P →
      (f : ConvexBody (E (n + 1)) → ℝ) (segmentSweep P segment) =
        (f : ConvexBody (E (n + 1)) → ℝ) P) :
    ∀ K : ConvexBody (E (n + 1)),
      (f : ConvexBody (E (n + 1)) → ℝ) (segmentSweep K segment) =
        (f : ConvexBody (E (n + 1)) → ℝ) K := by
  intro K
  obtain ⟨P, hpolyP, hP⟩ := exists_polytopeBody_tendsto K
  have hsweep : Tendsto (fun m => segmentSweep (P m) segment) atTop
      (𝓝 (segmentSweep K segment)) := tendsto_segmentSweep hP segment
  have hleft : Tendsto
      (fun m => (f : ConvexBody (E (n + 1)) → ℝ) (segmentSweep (P m) segment))
      atTop (𝓝 ((f : ConvexBody (E (n + 1)) → ℝ) (segmentSweep K segment))) :=
    f.2.1.continuousAt.tendsto.comp hsweep
  have hright : Tendsto (fun m => (f : ConvexBody (E (n + 1)) → ℝ) (P m))
      atTop (𝓝 ((f : ConvexBody (E (n + 1)) → ℝ) K)) :=
    f.2.1.continuousAt.tendsto.comp hP
  have hfunctions :
      (fun m => (f : ConvexBody (E (n + 1)) → ℝ) (segmentSweep (P m) segment)) =
        (fun m => (f : ConvexBody (E (n + 1)) → ℝ) (P m)) := by
    funext m
    exact hpoly (P m) (hpolyP m)
  rw [hfunctions] at hleft
  exact tendsto_nhds_unique hleft hright

theorem simpleValuation_segmentSweep_eq_of_polytope_certificates {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (segment : E (n + 1))
    (certificates : ∀ P : ConvexBody (E (n + 1)), IsPolytopeBody P →
      SegmentSweepCertificate P (segmentSweep P segment)) :
    ∀ K : ConvexBody (E (n + 1)),
      (f : ConvexBody (E (n + 1)) → ℝ) (segmentSweep K segment) =
        (f : ConvexBody (E (n + 1)) → ℝ) K := by
  apply simpleValuation_segmentSweep_eq_of_polytope_invariance f segment
  intro P hP
  exact simpleValuation_segmentSweep_eq_of_certificate hlower f hsimple hcube
    P segment (certificates P hP)

theorem normalizeSimpleValuation_segmentSweep_eq_of_polytope_certificates {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (segment : E (n + 1))
    (certificates : ∀ P : ConvexBody (E (n + 1)), IsPolytopeBody P →
      SegmentSweepCertificate P (segmentSweep P segment)) :
    ∀ K : ConvexBody (E (n + 1)),
      (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
          (segmentSweep K segment) =
        (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) K :=
  simpleValuation_segmentSweep_eq_of_polytope_certificates hlower
    (normalizeSimpleValuation f) (normalizeSimpleValuation_isSimple f hsimple)
    (normalizeSimpleValuation_cube f) segment certificates

end Submission
