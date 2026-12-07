import Submission.IntrinsicVolumes

open LeanEval.ConvexGeometry
open scoped Classical

namespace Submission

noncomputable def hyperplaneEmbeddingLinearMap (n : ℕ) : E n →ₗ[ℝ] E (n + 1) where
  toFun x := WithLp.toLp 2 (Fin.lastCases 0 (fun i ↦ x i))
  map_add' x y := by
    apply PiLp.ext
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  map_smul' c x := by
    apply PiLp.ext
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

noncomputable def hyperplaneEmbedding (n : ℕ) : E n →ₗᵢ[ℝ] E (n + 1) :=
  LinearIsometry.mk (hyperplaneEmbeddingLinearMap n) (fun x ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp [hyperplaneEmbeddingLinearMap])

@[simp]
theorem hyperplaneEmbedding_apply_castSucc (n : ℕ) (x : E n) (i : Fin n) :
    hyperplaneEmbedding n x i.castSucc = x i := by
  simp [hyperplaneEmbedding, hyperplaneEmbeddingLinearMap]

@[simp]
theorem hyperplaneEmbedding_apply_last (n : ℕ) (x : E n) :
    hyperplaneEmbedding n x (Fin.last n) = 0 := by
  simp [hyperplaneEmbedding, hyperplaneEmbeddingLinearMap]

noncomputable def hyperplaneProjectionLinearMap (n : ℕ) : E (n + 1) →ₗ[ℝ] E n where
  toFun x := WithLp.toLp 2 (fun i ↦ x i.castSucc)
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp
  map_smul' c x := by
    apply PiLp.ext
    intro i
    simp

@[simp]
theorem hyperplaneProjection_embedding (n : ℕ) (x : E n) :
    hyperplaneProjectionLinearMap n (hyperplaneEmbedding n x) = x := by
  apply PiLp.ext
  intro i
  exact hyperplaneEmbedding_apply_castSucc n x i

theorem hyperplaneEmbedding_projection_of_last_eq_zero (n : ℕ) (x : E (n + 1))
    (hx : x (Fin.last n) = 0) :
    hyperplaneEmbedding n (hyperplaneProjectionLinearMap n x) = x := by
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using hx.symm
  · simp [hyperplaneProjectionLinearMap]

noncomputable def hyperplaneRangeEquiv (n : ℕ) :
    E n ≃ₗᵢ[ℝ] (hyperplaneEmbedding n).toLinearMap.range := by
  let embeddingToRange : E n →ₗᵢ[ℝ] (hyperplaneEmbedding n).toLinearMap.range :=
    LinearIsometry.mk (hyperplaneEmbedding n).toLinearMap.rangeRestrict (fun x ↦ by simp)
  exact LinearIsometryEquiv.ofSurjective embeddingToRange (by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩)

noncomputable def extendHyperplaneIsometry (n : ℕ) (e : E n ≃ₗᵢ[ℝ] E n) :
    E (n + 1) ≃ₗᵢ[ℝ] E (n + 1) := by
  let onHyperplane : (hyperplaneEmbedding n).toLinearMap.range →ₗᵢ[ℝ] E (n + 1) :=
    (hyperplaneEmbedding n).comp
      (e.toLinearIsometry.comp (hyperplaneRangeEquiv n).symm.toLinearIsometry)
  let extension : E (n + 1) →ₗᵢ[ℝ] E (n + 1) := onHyperplane.extend
  exact LinearIsometryEquiv.ofSurjective extension
    (LinearMap.injective_iff_surjective.mp extension.injective)

theorem extendHyperplaneIsometry_apply (n : ℕ) (e : E n ≃ₗᵢ[ℝ] E n) (x : E n) :
    extendHyperplaneIsometry n e (hyperplaneEmbedding n x) =
      hyperplaneEmbedding n (e x) := by
  let sx : (hyperplaneEmbedding n).toLinearMap.range :=
    ⟨hyperplaneEmbedding n x, ⟨x, rfl⟩⟩
  change ((hyperplaneEmbedding n).comp
    (e.toLinearIsometry.comp (hyperplaneRangeEquiv n).symm.toLinearIsometry)).extend
      (sx : E (n + 1)) = _
  rw [LinearIsometry.extend_apply]
  change hyperplaneEmbedding n (e ((hyperplaneRangeEquiv n).symm sx)) = _
  congr 2
  apply (hyperplaneRangeEquiv n).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

noncomputable def hyperplaneBody {n : ℕ} (K : ConvexBody (E n)) :
    ConvexBody (E (n + 1)) where
  carrier := hyperplaneEmbedding n '' (K : Set (E n))
  convex' := K.convex.linear_image (hyperplaneEmbedding n).toLinearMap
  isCompact' := K.isCompact.image (hyperplaneEmbedding n).continuous
  nonempty' := K.nonempty.image _

@[simp]
theorem coe_hyperplaneBody {n : ℕ} (K : ConvexBody (E n)) :
    (hyperplaneBody K : Set (E (n + 1))) =
      hyperplaneEmbedding n '' (K : Set (E n)) :=
  rfl

theorem dist_hyperplaneBody {n : ℕ} (K L : ConvexBody (E n)) :
    dist (hyperplaneBody K) (hyperplaneBody L) = dist K L := by
  exact Metric.hausdorffDist_image (hyperplaneEmbedding n).isometry

theorem continuous_hyperplaneBody {n : ℕ} :
    Continuous (hyperplaneBody : ConvexBody (E n) → ConvexBody (E (n + 1))) := by
  rw [Metric.continuous_iff]
  intro K ε hε
  exact ⟨ε, hε, fun L hLK ↦ by simpa only [dist_hyperplaneBody] using hLK⟩

noncomputable def lowerHyperplaneBody {n : ℕ} (K : ConvexBody (E (n + 1))) :
    ConvexBody (E n) where
  carrier := hyperplaneProjectionLinearMap n '' (K : Set (E (n + 1)))
  convex' := K.convex.linear_image (hyperplaneProjectionLinearMap n)
  isCompact' := K.isCompact.image
    (hyperplaneProjectionLinearMap n).continuous_of_finiteDimensional
  nonempty' := K.nonempty.image _

theorem hyperplaneBody_lowerHyperplaneBody {n : ℕ} (K : ConvexBody (E (n + 1)))
    (hK : ∀ x ∈ K, x (Fin.last n) = 0) :
    hyperplaneBody (lowerHyperplaneBody K) = K := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hzK, rfl⟩, rfl⟩
    simpa only [hyperplaneEmbedding_projection_of_last_eq_zero n z (hK z hzK)] using hzK
  · intro hxK
    refine ⟨hyperplaneProjectionLinearMap n x, ⟨x, hxK, rfl⟩, ?_⟩
    exact hyperplaneEmbedding_projection_of_last_eq_zero n x (hK x hxK)

noncomputable def hyperplaneIsometryOfNormal (n : ℕ) {v : E (n + 1)} (hv : v ≠ 0) :
    E (n + 1) ≃ₗᵢ[ℝ] E (n + 1) := by
  letI : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨by simp⟩
  let source : Submodule ℝ (E (n + 1)) := (ℝ ∙ v)ᗮ
  let coordinates : source ≃ₗᵢ[ℝ] E n :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n hv).repr
  let onSource : source →ₗᵢ[ℝ] E (n + 1) :=
    (hyperplaneEmbedding n).comp coordinates.toLinearIsometry
  let extension : E (n + 1) →ₗᵢ[ℝ] E (n + 1) := onSource.extend
  exact LinearIsometryEquiv.ofSurjective extension
    (LinearMap.injective_iff_surjective.mp extension.injective)

theorem hyperplaneIsometryOfNormal_apply_last (n : ℕ) {v : E (n + 1)} (hv : v ≠ 0)
    (x : E (n + 1)) (hx : x ∈ (ℝ ∙ v)ᗮ) :
    hyperplaneIsometryOfNormal n hv x (Fin.last n) = 0 := by
  letI : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨by simp⟩
  let sx : (ℝ ∙ v)ᗮ := ⟨x, hx⟩
  change (((hyperplaneEmbedding n).comp
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n hv).repr.toLinearIsometry).extend
      (sx : E (n + 1))) (Fin.last n) = 0
  rw [LinearIsometry.extend_apply]
  exact hyperplaneEmbedding_apply_last n _

noncomputable def linearIsometryBody {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n)
    (K : ConvexBody (E n)) : ConvexBody (E n) where
  carrier := e '' (K : Set (E n))
  convex' := K.convex.linear_image e.toLinearMap
  isCompact' := K.isCompact.image e.continuous
  nonempty' := K.nonempty.image _

@[simp]
theorem coe_linearIsometryBody {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n)
    (K : ConvexBody (E n)) :
    (linearIsometryBody e K : Set (E n)) = e '' (K : Set (E n)) :=
  rfl

theorem hyperplaneBody_union_inter {n : ℕ} (A B C D : ConvexBody (E n))
    (hU : (A : Set (E n)) = (C : Set (E n)) ∪ (D : Set (E n)))
    (hI : (B : Set (E n)) = (C : Set (E n)) ∩ (D : Set (E n))) :
    (hyperplaneBody A : Set (E (n + 1))) =
        (hyperplaneBody C : Set (E (n + 1))) ∪
          (hyperplaneBody D : Set (E (n + 1))) ∧
      (hyperplaneBody B : Set (E (n + 1))) =
        (hyperplaneBody C : Set (E (n + 1))) ∩
          (hyperplaneBody D : Set (E (n + 1))) := by
  constructor
  · simp only [coe_hyperplaneBody, hU, Set.image_union]
  · simp only [coe_hyperplaneBody, hI,
      Set.image_inter (hyperplaneEmbedding n).injective]

theorem hyperplaneBody_linearIsometry {n : ℕ} (A B : ConvexBody (E n))
    (e : E n ≃ₗᵢ[ℝ] E n) (hB : (B : Set (E n)) = e '' (A : Set (E n))) :
    (hyperplaneBody B : Set (E (n + 1))) =
      extendHyperplaneIsometry n e '' (hyperplaneBody A : Set (E (n + 1))) := by
  rw [coe_hyperplaneBody, hB, coe_hyperplaneBody]
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨hyperplaneEmbedding n x, ⟨x, hx, rfl⟩,
      extendHyperplaneIsometry_apply n e x⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, (extendHyperplaneIsometry_apply n e x).symm⟩

theorem hyperplaneBody_translation {n : ℕ} (A B : ConvexBody (E n))
    (t : E n) (hB : (B : Set (E n)) = (fun x ↦ x + t) '' (A : Set (E n))) :
    (hyperplaneBody B : Set (E (n + 1))) =
      (fun x ↦ x + hyperplaneEmbedding n t) ''
        (hyperplaneBody A : Set (E (n + 1))) := by
  rw [coe_hyperplaneBody, hB, coe_hyperplaneBody, Set.image_image, Set.image_image]
  apply Set.image_congr
  intro x hx
  exact map_add (hyperplaneEmbedding n) x t

noncomputable def restrictValuation (n : ℕ) : valuations (n + 1) →ₗ[ℝ] valuations n where
  toFun f := ⟨fun K ↦ (f : ConvexBody (E (n + 1)) → ℝ) (hyperplaneBody K), by
    rcases f.2 with ⟨hfcontinuous, hfadditive, hflinear, hftranslation⟩
    refine ⟨hfcontinuous.comp continuous_hyperplaneBody, ?_, ?_, ?_⟩
    · intro A B C D hU hI
      obtain ⟨hhyperU, hhyperI⟩ := hyperplaneBody_union_inter A B C D hU hI
      exact hfadditive _ _ _ _ hhyperU hhyperI
    · intro A B e hB
      exact hflinear _ _ (extendHyperplaneIsometry n e)
        (hyperplaneBody_linearIsometry A B e hB)
    · intro A B t hB
      exact hftranslation _ _ (hyperplaneEmbedding n t)
        (hyperplaneBody_translation A B t hB)⟩
  map_add' f g := rfl
  map_smul' c f := rfl

@[simp]
theorem restrictValuation_apply {n : ℕ} (f : valuations (n + 1))
    (K : ConvexBody (E n)) :
    (restrictValuation n f : ConvexBody (E n) → ℝ) K =
      (f : ConvexBody (E (n + 1)) → ℝ) (hyperplaneBody K) :=
  rfl

def IsSimpleValuation {n : ℕ} (f : ConvexBody (E n) → ℝ) : Prop :=
  ∀ K : ConvexBody (E n), affineSpan ℝ (K : Set (E n)) ≠ ⊤ → f K = 0

theorem convexBodyVolume_eq_zero_of_affineSpan_ne_top {n : ℕ}
    (K : ConvexBody (E n)) (hK : affineSpan ℝ (K : Set (E n)) ≠ ⊤) :
    Helpers.convexBodyVolume K = 0 := by
  unfold Helpers.convexBodyVolume
  have hzero : MeasureTheory.volume (K : Set (E n)) = 0 :=
    MeasureTheory.measure_mono_null (subset_affineSpan ℝ (K : Set (E n)))
      (MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume _ hK)
  exact (MeasureTheory.measureReal_eq_zero_iff (Helpers.volume_ne_top K)).2 hzero

theorem intrinsicValuation_top_isSimple (n : ℕ) :
    IsSimpleValuation (intrinsicValuation n (Fin.last n) : ConvexBody (E n) → ℝ) := by
  intro K hK
  rw [intrinsicValuation_apply, intrinsicVolumeCandidate_top]
  exact convexBodyVolume_eq_zero_of_affineSpan_ne_top K hK

theorem restrictValuation_intrinsicValuation_top (n : ℕ) :
    restrictValuation n (intrinsicValuation (n + 1) (Fin.last (n + 1))) = 0 := by
  ext K
  rw [restrictValuation_apply, intrinsicValuation_apply, intrinsicVolumeCandidate_top]
  apply convexBodyVolume_eq_zero_of_affineSpan_ne_top
  intro htop
  have hsubset : (hyperplaneBody K : Set (E (n + 1))) ⊆
      (hyperplaneEmbedding n).toLinearMap.range := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  let lastVector : E (n + 1) := EuclideanSpace.single (Fin.last n) 1
  have hlastAffine : lastVector ∈ affineSpan ℝ (hyperplaneBody K : Set (E (n + 1))) := by
    rw [htop]
    exact AffineSubspace.mem_top ℝ _ _
  have hspanle : affineSpan ℝ (hyperplaneBody K : Set (E (n + 1))) ≤
      (hyperplaneEmbedding n).toLinearMap.range.toAffineSubspace :=
    affineSpan_le.2 hsubset
  have hlastRange : lastVector ∈ (hyperplaneEmbedding n).toLinearMap.range := by
    exact hspanle hlastAffine
  obtain ⟨x, hx⟩ := hlastRange
  have hcoordinate := congrArg (fun y : E (n + 1) ↦ y (Fin.last n)) hx
  simpa [lastVector] using hcoordinate.symm

theorem ker_restrictValuation_isSimple (n : ℕ) (f : valuations (n + 1))
    (hf : f ∈ LinearMap.ker (restrictValuation n)) :
    IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ) := by
  intro K hK
  rcases f.2 with ⟨_, _, hflinear, hftranslation⟩
  obtain ⟨p, hpK⟩ := K.nonempty
  let affineHull := affineSpan ℝ (K : Set (E (n + 1)))
  have haffineHullNonempty : (affineHull : Set (E (n + 1))).Nonempty :=
    ⟨p, subset_affineSpan ℝ (K : Set (E (n + 1))) hpK⟩
  have hdirection : affineHull.direction ≠ ⊤ := by
    intro htop
    apply hK
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty haffineHullNonempty).mp htop
  have horthogonal : affineHull.directionᗮ ≠ ⊥ := by
    intro hbot
    exact hdirection (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨v, hvorthogonal, hv⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot horthogonal
  let translated := translateBody K (-p)
  let e := hyperplaneIsometryOfNormal n hv
  let transformed := linearIsometryBody e translated
  have htranslatedNormal : ∀ x ∈ translated, x ∈ (ℝ ∙ v)ᗮ := by
    rintro x ⟨y, hyK, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simpa only [← sub_eq_add_neg, vsub_eq_sub] using Submodule.inner_right_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ (K : Set (E (n + 1))) hyK)
        (subset_affineSpan ℝ (K : Set (E (n + 1))) hpK)) hvorthogonal
  have htransformedLast : ∀ x ∈ transformed, x (Fin.last n) = 0 := by
    rintro x ⟨y, hy, rfl⟩
    exact hyperplaneIsometryOfNormal_apply_last n hv y (htranslatedNormal y hy)
  let lower := lowerHyperplaneBody transformed
  have hhyperplane : hyperplaneBody lower = transformed :=
    hyperplaneBody_lowerHyperplaneBody transformed htransformedLast
  have hrestricted :
      (f : ConvexBody (E (n + 1)) → ℝ) (hyperplaneBody lower) = 0 := by
    have hfzero : restrictValuation n f = 0 := LinearMap.mem_ker.mp hf
    have happly := congrArg
      (fun g : valuations n ↦ (g : ConvexBody (E n) → ℝ) lower) hfzero
    simpa only [restrictValuation_apply, Submodule.coe_zero, Pi.zero_apply] using happly
  calc
    (f : ConvexBody (E (n + 1)) → ℝ) K =
        (f : ConvexBody (E (n + 1)) → ℝ) translated :=
      hftranslation K translated (-p) rfl
    _ = (f : ConvexBody (E (n + 1)) → ℝ) transformed :=
      (hflinear translated transformed e rfl).symm
    _ = (f : ConvexBody (E (n + 1)) → ℝ) (hyperplaneBody lower) :=
      congrArg (f : ConvexBody (E (n + 1)) → ℝ) hhyperplane.symm
    _ = 0 := hrestricted

end Submission
