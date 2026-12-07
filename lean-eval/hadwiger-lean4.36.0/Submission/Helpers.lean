import ChallengeDeps

open LeanEval.ConvexGeometry
open MeasureTheory
open scoped NNReal Pointwise

namespace Submission.Helpers

noncomputable def unitBall (n : ℕ) : ConvexBody (E n) where
  carrier := Metric.closedBall 0 1
  convex' := convex_closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  nonempty' := ⟨0, by simp⟩

@[simp]
theorem coe_unitBall (n : ℕ) :
    (unitBall n : Set (E n)) = Metric.closedBall 0 1 :=
  rfl

@[simp]
theorem zero_mem_unitBall (n : ℕ) : (0 : E n) ∈ unitBall n := by
  change (0 : E n) ∈ Metric.closedBall 0 1
  simp

noncomputable def parallelBody {n : ℕ} (K : ConvexBody (E n)) (r : ℝ≥0) :
    ConvexBody (E n) :=
  K + r • unitBall n

@[simp]
theorem coe_parallelBody {n : ℕ} (K : ConvexBody (E n)) (r : ℝ≥0) :
    (parallelBody K r : Set (E n)) =
      (K : Set (E n)) + r • (Metric.closedBall 0 1 : Set (E n)) := by
  simp [parallelBody]

@[simp]
theorem parallelBody_zero {n : ℕ} (K : ConvexBody (E n)) :
    parallelBody K 0 = K := by
  apply ConvexBody.ext
  simp [parallelBody]

theorem parallelBody_unitBall (n : ℕ) (r : ℝ≥0) :
    parallelBody (unitBall n) r = (1 + r) • unitBall n := by
  apply ConvexBody.ext
  simp only [coe_parallelBody, coe_unitBall, ConvexBody.coe_smul']
  simp only [NNReal.smul_def]
  rw [smul_unitClosedBall, smul_unitClosedBall,
    closedBall_add_closedBall zero_le_one (norm_nonneg _) 0 0]
  rw [zero_add]
  congr 1
  calc
    1 + ‖(r : ℝ)‖ = 1 + (r : ℝ) := by rw [Real.norm_of_nonneg r.coe_nonneg]
    _ = ((1 + r : ℝ≥0) : ℝ) := by norm_cast
    _ = ‖((1 + r : ℝ≥0) : ℝ)‖ :=
      (Real.norm_of_nonneg (NNReal.coe_nonneg (1 + r))).symm

theorem parallelBody_scaled_unitBall (n : ℕ) (s r : ℝ≥0) :
    parallelBody (s • unitBall n) r = (s + r) • unitBall n := by
  unfold parallelBody
  exact (add_smul s r (unitBall n)).symm

noncomputable def convexBodyVolume {n : ℕ} (K : ConvexBody (E n)) : ℝ :=
  volume.real (K : Set (E n))

theorem volume_ne_top {n : ℕ} (K : ConvexBody (E n)) :
    volume (K : Set (E n)) ≠ ⊤ :=
  K.isCompact.measure_ne_top

@[simp]
theorem convexBodyVolume_nonneg {n : ℕ} (K : ConvexBody (E n)) :
    0 ≤ convexBodyVolume K :=
  measureReal_nonneg

@[simp]
theorem ofReal_convexBodyVolume {n : ℕ} (K : ConvexBody (E n)) :
    ENNReal.ofReal (convexBodyVolume K) = volume (K : Set (E n)) := by
  exact ofReal_measureReal (volume_ne_top K)

theorem convexBodyVolume_unitBall_pos (n : ℕ) :
    0 < convexBodyVolume (unitBall n) := by
  apply ENNReal.toReal_pos
  · exact (Measure.measure_pos_of_nonempty_interior volume
      ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩).ne'
  · exact volume_ne_top (unitBall n)

theorem volume_image_add {n : ℕ} (K : ConvexBody (E n)) (t : E n) :
    volume ((fun x ↦ x + t) '' (K : Set (E n))) = volume (K : Set (E n)) := by
  rw [Set.image_add_right, measure_preimage_add_right]

theorem volume_image_linearIsometry {n : ℕ} (K : ConvexBody (E n))
    (e : E n ≃ₗᵢ[ℝ] E n) :
    volume (e '' (K : Set (E n))) = volume (K : Set (E n)) := by
  change volume (e.toMeasurableEquiv '' (K : Set (E n))) = volume (K : Set (E n))
  rw [e.toMeasurableEquiv.image_eq_preimage_symm]
  exact e.symm.measurePreserving.measure_preimage K.isCompact.nullMeasurableSet

theorem convexBodyVolume_of_set_eq {n : ℕ} {K L : ConvexBody (E n)}
    (h : (K : Set (E n)) = (L : Set (E n))) :
    convexBodyVolume K = convexBodyVolume L := by
  simp only [convexBodyVolume, h]

theorem convexBodyVolume_translation_invariant {n : ℕ} (A B : ConvexBody (E n))
    (t : E n) (hB : (B : Set (E n)) = (fun x ↦ x + t) '' (A : Set (E n))) :
    convexBodyVolume A = convexBodyVolume B := by
  unfold convexBodyVolume Measure.real
  rw [hB, volume_image_add A t]

theorem parallelBody_translation_set {n : ℕ} (A B : ConvexBody (E n))
    (t : E n) (hB : (B : Set (E n)) = (fun x ↦ x + t) '' (A : Set (E n)))
    (r : ℝ≥0) :
    (parallelBody B r : Set (E n)) =
      (fun x ↦ x + t) '' (parallelBody A r : Set (E n)) := by
  rw [coe_parallelBody, hB, coe_parallelBody]
  ext x
  simp only [Set.mem_add, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, y, hy, rfl⟩
    refine ⟨a + y, ⟨a, ha, y, hy, rfl⟩, ?_⟩
    abel
  · rintro ⟨_, ⟨a, ha, y, hy, rfl⟩, rfl⟩
    refine ⟨a + t, ⟨a, ha, rfl⟩, y, hy, ?_⟩
    abel

theorem parallelBodyVolume_translation_invariant {n : ℕ} (A B : ConvexBody (E n))
    (t : E n) (hB : (B : Set (E n)) = (fun x ↦ x + t) '' (A : Set (E n)))
    (r : ℝ≥0) :
    convexBodyVolume (parallelBody A r) = convexBodyVolume (parallelBody B r) :=
  convexBodyVolume_translation_invariant _ _ t (parallelBody_translation_set A B t hB r)

theorem linearIsometry_image_nnreal_smul {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n)
    (r : ℝ≥0) (s : Set (E n)) :
    e '' (r • s) = r • (e '' s) := by
  ext x
  simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨e y, ⟨y, hy, rfl⟩,
      by simpa only [NNReal.smul_def] using (e.map_smul (r : ℝ) y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r • y, ⟨y, hy, rfl⟩, by simpa only [NNReal.smul_def] using e.map_smul (r : ℝ) y⟩

theorem linearIsometry_image_unitBall {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) :
    e '' (unitBall n : Set (E n)) = (unitBall n : Set (E n)) := by
  simp [e.image_closedBall]

theorem linearIsometry_image_scaled_unitBall {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n)
    (r : ℝ≥0) :
    e '' (r • (unitBall n : Set (E n))) = r • (unitBall n : Set (E n)) := by
  rw [linearIsometry_image_nnreal_smul, linearIsometry_image_unitBall]

theorem parallelBody_linearIsometry_set {n : ℕ} (A B : ConvexBody (E n))
    (e : E n ≃ₗᵢ[ℝ] E n) (hB : (B : Set (E n)) = e '' (A : Set (E n)))
    (r : ℝ≥0) :
    (parallelBody B r : Set (E n)) = e '' (parallelBody A r : Set (E n)) := by
  change (B : Set (E n)) + r • (unitBall n : Set (E n)) =
    e '' ((A : Set (E n)) + r • (unitBall n : Set (E n)))
  rw [hB, Set.image_add,
    linearIsometry_image_scaled_unitBall]

theorem convexBodyVolume_linearIsometry_invariant {n : ℕ} (A B : ConvexBody (E n))
    (e : E n ≃ₗᵢ[ℝ] E n) (hB : (B : Set (E n)) = e '' (A : Set (E n))) :
    convexBodyVolume B = convexBodyVolume A := by
  unfold convexBodyVolume Measure.real
  rw [hB, volume_image_linearIsometry A e]

theorem parallelBodyVolume_linearIsometry_invariant {n : ℕ}
    (A B : ConvexBody (E n)) (e : E n ≃ₗᵢ[ℝ] E n)
    (hB : (B : Set (E n)) = e '' (A : Set (E n))) (r : ℝ≥0) :
    convexBodyVolume (parallelBody B r) = convexBodyVolume (parallelBody A r) :=
  convexBodyVolume_linearIsometry_invariant _ _ e
    (parallelBody_linearIsometry_set A B e hB r)

theorem convexBodyVolume_smul {n : ℕ} (K : ConvexBody (E n)) (r : ℝ≥0) :
    convexBodyVolume (r • K) = (r : ℝ) ^ n * convexBodyVolume K := by
  simp [convexBodyVolume, Measure.real, Measure.addHaar_nnreal_smul]

theorem convexBodyVolume_additive {n : ℕ} (A B C D : ConvexBody (E n))
    (hU : (A : Set (E n)) = (C : Set (E n)) ∪ (D : Set (E n)))
    (hI : (B : Set (E n)) = (C : Set (E n)) ∩ (D : Set (E n))) :
    convexBodyVolume A + convexBodyVolume B = convexBodyVolume C + convexBodyVolume D := by
  unfold convexBodyVolume
  rw [hU, hI]
  exact measureReal_union_add_inter D.isClosed.measurableSet (volume_ne_top C) (volume_ne_top D)

noncomputable def eulerValuation (n : ℕ) : valuations n :=
  ⟨fun _ ↦ 1, by
    refine ⟨continuous_const, ?_, ?_, ?_⟩
    · intros
      norm_num
    · intros
      rfl
    · intros
      rfl⟩

@[simp]
theorem eulerValuation_apply {n : ℕ} (K : ConvexBody (E n)) :
    (eulerValuation n : ConvexBody (E n) → ℝ) K = 1 :=
  rfl

theorem eulerValuation_ne_zero (n : ℕ) : eulerValuation n ≠ 0 := by
  intro h
  have := congrArg (fun f : valuations n ↦ (f : ConvexBody (E n) → ℝ) (unitBall n)) h
  change (1 : ℝ) = 0 at this
  exact one_ne_zero this

theorem eulerValuation_linearIndependent (n : ℕ) :
    LinearIndependent ℝ (fun _ : Fin 1 ↦ eulerValuation n) := by
  rw [linearIndependent_unique_iff]
  exact eulerValuation_ne_zero n

end Submission.Helpers
