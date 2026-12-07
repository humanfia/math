import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.TensorCompactness

open Bundle Finset Set Filter
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry
open Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__PIC2__curvature_compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

noncomputable abbrev UnitCoefficients (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

abbrev UnitTupleParameters (m : ℕ) :=
  frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)) ×
    (Fin m → UnitCoefficients (Module.finrank ℝ E))

noncomputable def tupleFields {m : ℕ} (p : UnitTupleParameters (I := I) (M := M) m)
    (i : Fin m) : Fields I M :=
  combination (frameRepresentative p.1) (p.2 i).val

lemma tupleFields_unit {m : ℕ} (p : UnitTupleParameters (I := I) (M := M) m) (i : Fin m) :
    inner ℝ (tupleFields p i p.1.val.1) (tupleFields p i p.1.val.1) = 1 := by
  change metricForm p.1.val.1 (combination _ _) (combination _ _) = 1
  rw [bilinear_combination_orthonormal _ _ (frameRepresentative_isFrame p.1)]
  have hp : ‖(p.2 i).val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using (p.2 i).property
  have hs := EuclideanSpace.real_norm_sq_eq (p.2 i).val
  rw [hp] at hs
  simpa [pow_two] using hs.symm

variable {κ : Type} [Fintype κ]
  (F : SmoothSpanningFrame (I := I) (M := M) κ)

include F in
lemma tensor_tuple_expansion {k m : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (idx : Fin k → Fin m) (p : UnitTupleParameters (I := I) (M := M) m) :
    T (fun i => tupleFields p (idx i)) p.1.val.1 =
      ∑ J : Fin k → Fin (Module.finrank ℝ E), (∏ i, (p.2 (idx i)).val (J i)) *
        frameFunction (fun X x => T (fun i => X (J i)) x) p.1 := by
  rw [← pointTensor_fields F T]
  change pointTensor F T p.1.val.1
    (fun i => combination (frameRepresentative p.1) (p.2 (idx i)).val p.1.val.1) = _
  simp only [combination_apply]
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [MultilinearMap.map_smul_univ]
  rw [pointTensor_fields F T]
  rfl

include F in
lemma continuous_tensor_tuple {k m : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (idx : Fin k → Fin m) :
    Continuous (fun p : UnitTupleParameters (I := I) (M := M) m =>
      T (fun i => tupleFields p (idx i)) p.1.val.1) := by
  simp_rw [tensor_tuple_expansion F T idx]
  apply continuous_finsetSum
  intro J _
  apply Continuous.fun_mul
  · apply continuous_finsetProd
    intro i _
    exact (EuclideanSpace.proj (J i)).continuous.comp
      (continuous_subtype_val.comp ((continuous_apply (idx i)).comp continuous_snd))
  · exact (continuous_tensor_frame F T J).comp continuous_fst

/-- These compact parameters represent every tuple of unit tangent vectors. -/
lemma tuple_parameters_surjective {m : ℕ} (X : Fin m → Fields I M) (x : M)
    (hX : ∀ i, inner ℝ (X i x) (X i x) = 1) :
    ∃ p : UnitTupleParameters (I := I) (M := M) m,
      p.1.val.1 = x ∧ ∀ i, HEq (tupleFields p i p.1.val.1) (X i x) := by
  classical
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    stdOrthonormalBasis ℝ (TangentSpace I x)
  let z : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)) :=
    ⟨(x, fun j => TotalSpace.mk' E x (b j)), packedVectors_mem_frameSet b (by
      intro i j
      by_cases hij : i = j <;> simp [hij, b.inner_eq_ite])⟩
  have hb (j : Fin (Module.finrank ℝ E)) : frameRepresentative z j x = b j := by
    apply TotalSpace.mk_injective (F := E) x
    exact congrFun (congrArg Prod.snd (packedFrame_representative z)) j
  let a : Fin m → UnitCoefficients (Module.finrank ℝ E) := fun i =>
    ⟨b.repr (X i x), by
      rw [Metric.mem_sphere, dist_zero_right, b.repr.norm_map]
      have hh := hX i
      rw [real_inner_self_eq_norm_sq] at hh
      nlinarith [norm_nonneg (X i x)]⟩
  refine ⟨(z, a), rfl, ?_⟩
  intro i
  apply heq_of_eq
  change combination (frameRepresentative z) (b.repr (X i x)) x = X i x
  rw [combination_apply]
  simp_rw [hb]
  exact b.sum_repr (X i x)

variable [CompactSpace M]

lemma compact_unitTupleParameters (m : ℕ) :
    CompactSpace (UnitTupleParameters (I := I) (M := M) m) := by
  letI : CompactSpace (frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E))) :=
    isCompact_iff_compactSpace.mp (isCompact_frameSet (I := I) (M := M))
  letI : CompactSpace (UnitCoefficients (Module.finrank ℝ E)) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact inferInstance


include F in
/-- A difference of two tensor evaluations attains its maximum over all unit tuples. -/
lemma exists_tensor_max {k : ℕ} (S : SmoothTensor (I := I) (M := M) (k + 1))
    (T : SmoothTensor (I := I) (M := M) k) (r : ℝ)
    (X₀ : Fin (k + 1) → Fields I M) (x₀ : M)
    (hX₀ : ∀ i, inner ℝ (X₀ i x₀) (X₀ i x₀) = 1) :
    ∃ (x : M) (X : Fin (k + 1) → Fields I M),
      (∀ i, inner ℝ (X i x) (X i x) = 1) ∧
      ∀ (y : M) (Y : Fin (k + 1) → Fields I M),
        (∀ i, inner ℝ (Y i y) (Y i y) = 1) →
        S Y y - r * T (Fin.tail Y) y ≤ S X x - r * T (Fin.tail X) x := by
  classical
  letI := compact_unitTupleParameters (I := I) (M := M) (k + 1)
  let f : UnitTupleParameters (I := I) (M := M) (k + 1) → ℝ :=
    fun p => S (tupleFields p) p.1.val.1 - r * T (Fin.tail (tupleFields p)) p.1.val.1
  have hf : Continuous f :=
    (continuous_tensor_tuple F S id).sub
      (continuous_const.mul (continuous_tensor_tuple F T Fin.succ))
  obtain ⟨p₀, -, -⟩ := tuple_parameters_surjective X₀ x₀ hX₀
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn (s := Set.univ) ⟨p₀, trivial⟩ hf.continuousOn
  refine ⟨p.1.val.1, tupleFields p, tupleFields_unit p, ?_⟩
  intro y Y hY
  obtain ⟨q, hq, heq⟩ := tuple_parameters_surjective Y y hY
  have hval : f q = S Y y - r * T (Fin.tail Y) y := by
    dsimp only [f]
    subst y
    have he : ∀ i, tupleFields q i q.1.val.1 = Y i q.1.val.1 := fun i => eq_of_heq (heq i)
    rw [smoothTensor_congr F S _ Y _ he,
      smoothTensor_congr F T (Fin.tail (tupleFields q)) (Fin.tail Y) _ (fun i => he i.succ)]
  rw [← hval]
  exact hp (Set.mem_univ q)

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
