import ChallengeDeps
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature

open LeanEval.Geometry.WeakMorseInequality
open scoped Manifold ContDiff Topology

namespace Submission

noncomputable def localHessianBilin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) : LinearMap.BilinForm ℝ E :=
  (ContinuousLinearMap.coeLM ℝ).comp
    (((continuousMultilinearCurryFin1 ℝ E ℝ).toLinearIsometry.toContinuousLinearMap.comp
      (localHessian I f x).curryLeft).toLinearMap)

@[simp]
theorem localHessianBilin_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) (v w : E) :
    localHessianBilin I f x v w = localHessian I f x ![v, w] := by
  simp [localHessianBilin, continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.curryLeft_apply]

noncomputable def localHessianQuadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) : QuadraticForm ℝ E :=
  (localHessianBilin I f x).toQuadraticMap

@[simp]
theorem localHessianQuadratic_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) (v : E) :
    localHessianQuadratic I f x v = localHessian I f x ![v, v] := by
  simp [localHessianQuadratic, LinearMap.BilinMap.toQuadraticMap_apply]

theorem contDiffAt_localRepresentation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  have h := hf.smooth.contMDiffAt (x := x)
  rw [contMDiffAt_iff_source, I.range_eq_univ, contMDiffWithinAt_univ] at h
  exact h.contDiffAt

theorem localHessian_symmetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M) (v w : E) :
    localHessian I f x ![v, w] = localHessian I f x ![w, v] := by
  apply ((contDiffAt_localRepresentation hf x).isSymmSndFDerivAt ?_).iteratedFDeriv_cons
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

theorem localHessianBilin_symmetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M) (v w : E) :
    localHessianBilin I f x v w = localHessianBilin I f x w v := by
  simpa using localHessian_symmetric hf x v w

theorem localHessianBilin_separatingLeft
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {x : M} (hx : IsCriticalPoint I f x) :
    (localHessianBilin I f x).SeparatingLeft := by
  intro v hv
  exact (hf.nondegenerate x hx).2 v fun w => by simpa using hv w

theorem localHessianQuadratic_associated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M) :
    QuadraticMap.associated (localHessianQuadratic I f x) = localHessianBilin I f x := by
  exact QuadraticMap.associated_left_inverse ℝ (localHessianBilin_symmetric hf x)

theorem localHessianQuadratic_separatingLeft
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {x : M} (hx : IsCriticalPoint I f x) :
    (QuadraticMap.associated (localHessianQuadratic I f x)).SeparatingLeft := by
  rw [localHessianQuadratic_associated hf]
  exact localHessianBilin_separatingLeft hf hx

theorem morseIndex_le_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) : morseIndex I f x ≤ Module.finrank ℝ E := by
  unfold morseIndex
  apply csSup_le
  · refine ⟨0, ⊥, ?_, ?_⟩
    · exact finrank_bot ℝ E
    · simp
  · rintro _ ⟨subspace, rfl, _⟩
    exact subspace.finrank_le

structure MorseIndexSubspace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) where
  negative : Submodule ℝ E
  finrank_negative : Module.finrank ℝ negative = morseIndex I f x
  negative_definite :
    ∀ v ∈ negative, v ≠ 0 → localHessian I f x ![v, v] < 0

theorem exists_morseIndexSubspace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) : Nonempty (MorseIndexSubspace I f x) := by
  let dimensions : Set ℕ := {k | ∃ subspace : Submodule ℝ E,
    Module.finrank ℝ subspace = k ∧
      ∀ v ∈ subspace, v ≠ 0 → localHessian I f x ![v, v] < 0}
  have dimensions_nonempty : dimensions.Nonempty := by
    refine ⟨0, ⊥, ?_, ?_⟩
    · exact finrank_bot ℝ E
    · simp
  have dimensions_bounded : BddAbove dimensions := by
    refine ⟨Module.finrank ℝ E, ?_⟩
    rintro _ ⟨subspace, rfl, _⟩
    exact subspace.finrank_le
  obtain ⟨negative, finrank_negative, negative_definite⟩ :=
    Nat.sSup_mem dimensions_nonempty dimensions_bounded
  exact ⟨⟨negative, by simpa [morseIndex, dimensions] using finrank_negative,
    negative_definite⟩⟩

theorem neg_localHessianQuadratic_restrict_posDef_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) (subspace : Submodule ℝ E) :
    ((-localHessianQuadratic I f x).restrict subspace).PosDef ↔
      ∀ v ∈ subspace, v ≠ 0 → localHessian I f x ![v, v] < 0 := by
  constructor
  · intro h v hv hv0
    have hpositive := h ⟨v, hv⟩ (by simpa using hv0)
    simpa using hpositive
  · intro h v hv0
    have hnegative := h v.1 v.2 (by simpa using hv0)
    simpa using hnegative

theorem morseIndex_eq_sigNeg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) :
    morseIndex I f x = sigNeg (localHessianQuadratic I f x) := by
  apply le_antisymm
  · obtain ⟨indexSubspace⟩ := exists_morseIndexSubspace I f x
    rw [← indexSubspace.finrank_negative]
    apply le_sigNeg_of_negDef
    exact (neg_localHessianQuadratic_restrict_posDef_iff I f x _).2
      indexSubspace.negative_definite
  · obtain ⟨negative, finrank_negative, negative_definite⟩ :=
      exists_finrank_eq_sigNeg_and_negDef (localHessianQuadratic I f x)
    rw [← finrank_negative]
    unfold morseIndex
    apply le_csSup
    · refine ⟨Module.finrank ℝ E, ?_⟩
      rintro _ ⟨subspace, rfl, _⟩
      exact subspace.finrank_le
    · exact ⟨negative, rfl,
        (neg_localHessianQuadratic_restrict_posDef_iff I f x negative).1 negative_definite⟩

structure MorseHessianSplitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) where
  weights : Fin (Module.finrank ℝ E) → ℝ
  weights_sign : ∀ i, weights i = -1 ∨ weights i = 1
  isometry : (localHessianQuadratic I f x).IsometryEquiv
    (QuadraticMap.weightedSumSquares ℝ weights)
  negative_count : {i | weights i < 0}.ncard = morseIndex I f x

theorem exists_morseHessianSplitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {x : M} (hx : IsCriticalPoint I f x) :
    Nonempty (MorseHessianSplitting I f x) := by
  obtain ⟨weights, weights_sign, equivalent⟩ :=
    QuadraticForm.equivalent_one_neg_one_weighted_sum_squared
      (localHessianQuadratic I f x) (localHessianQuadratic_separatingLeft hf hx)
  have negative_count :=
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares equivalent
  obtain ⟨isometry⟩ := equivalent
  refine ⟨⟨weights, weights_sign, isometry, ?_⟩⟩
  · exact ((morseIndex_eq_sigNeg I f x).trans negative_count).symm

namespace MorseHessianSplitting

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M}

noncomputable def negativeIndices (splitting : MorseHessianSplitting I f x) :
    Finset (Fin (Module.finrank ℝ E)) :=
  Finset.univ.filter fun i => splitting.weights i < 0

noncomputable def positiveIndices (splitting : MorseHessianSplitting I f x) :
    Finset (Fin (Module.finrank ℝ E)) :=
  Finset.univ.filter fun i => 0 < splitting.weights i

theorem weightedSumSquares_eq_standard (splitting : MorseHessianSplitting I f x)
    (z : Fin (Module.finrank ℝ E) → ℝ) :
    QuadraticMap.weightedSumSquares ℝ splitting.weights z =
      -(∑ i ∈ splitting.negativeIndices, z i ^ 2) +
        ∑ i ∈ splitting.positiveIndices, z i ^ 2 := by
  classical
  rw [QuadraticMap.weightedSumSquares_apply, ← Finset.sum_neg_distrib]
  simp only [negativeIndices, positiveIndices]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases splitting.weights_sign i with h | h
  · norm_num [h, pow_two]
  · norm_num [h, pow_two]

theorem negativeIndices_card (splitting : MorseHessianSplitting I f x) :
    splitting.negativeIndices.card = morseIndex I f x := by
  classical
  rw [← Set.ncard_coe_finset]
  simpa [negativeIndices] using splitting.negative_count

theorem indices_disjoint (splitting : MorseHessianSplitting I f x) :
    Disjoint splitting.negativeIndices splitting.positiveIndices := by
  classical
  rw [Finset.disjoint_left]
  simp [negativeIndices, positiveIndices]
  intro i hi
  exact hi.le

theorem indices_union (splitting : MorseHessianSplitting I f x) :
    splitting.negativeIndices ∪ splitting.positiveIndices = Finset.univ := by
  classical
  ext i
  simp only [negativeIndices, positiveIndices, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  rcases splitting.weights_sign i with h | h <;> norm_num [h]

theorem positiveIndices_card (splitting : MorseHessianSplitting I f x) :
    splitting.positiveIndices.card = Module.finrank ℝ E - morseIndex I f x := by
  classical
  have hcard := Finset.card_union_of_disjoint splitting.indices_disjoint
  rw [splitting.indices_union, Finset.card_univ, Fintype.card_fin,
    splitting.negativeIndices_card] at hcard
  omega

theorem mem_positiveIndices_iff_not_mem_negativeIndices
    (splitting : MorseHessianSplitting I f x) (i : Fin (Module.finrank ℝ E)) :
    i ∈ splitting.positiveIndices ↔ i ∉ splitting.negativeIndices := by
  rcases splitting.weights_sign i with h | h <;>
    norm_num [negativeIndices, positiveIndices, h]

noncomputable def negativeCoordinateEquiv
    (splitting : MorseHessianSplitting I f x) :
    ↥splitting.negativeIndices ≃ Fin (morseIndex I f x) :=
  Finset.equivFinOfCardEq splitting.negativeIndices_card

noncomputable def positiveCoordinateEquiv
    (splitting : MorseHessianSplitting I f x) :
    ↥splitting.positiveIndices ≃ Fin (Module.finrank ℝ E - morseIndex I f x) :=
  Finset.equivFinOfCardEq splitting.positiveIndices_card

noncomputable def signSplitEquiv (splitting : MorseHessianSplitting I f x) :
    (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ]
      ((↥splitting.negativeIndices → ℝ) × (↥splitting.positiveIndices → ℝ)) where
  toFun z := (fun i => z i, fun i => z i)
  invFun z i := if hi : i ∈ splitting.negativeIndices then z.1 ⟨i, hi⟩
    else z.2 ⟨i, (splitting.mem_positiveIndices_iff_not_mem_negativeIndices i).2 hi⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    funext i
    by_cases hi : i ∈ splitting.negativeIndices <;> simp [hi]
  right_inv z := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      have hi := (splitting.mem_positiveIndices_iff_not_mem_negativeIndices i).1 i.property
      simp [hi]

noncomputable def standardProductEquiv (splitting : MorseHessianSplitting I f x) :
    (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ]
      ((Fin (morseIndex I f x) → ℝ) ×
        (Fin (Module.finrank ℝ E - morseIndex I f x) → ℝ)) :=
  splitting.signSplitEquiv ≪≫ₗ LinearEquiv.prodCongr
    (LinearEquiv.piCongrLeft ℝ (fun _ : Fin (morseIndex I f x) => ℝ)
      splitting.negativeCoordinateEquiv)
    (LinearEquiv.piCongrLeft ℝ
      (fun _ : Fin (Module.finrank ℝ E - morseIndex I f x) => ℝ)
      splitting.positiveCoordinateEquiv)

theorem isometry_quadratic (splitting : MorseHessianSplitting I f x) (v : E) :
    QuadraticMap.weightedSumSquares ℝ splitting.weights (splitting.isometry v) =
      localHessianQuadratic I f x v :=
  splitting.isometry.map_app v

end MorseHessianSplitting

structure MorseNormalFormAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) where
  critical : IsCriticalPoint I f x
  splitting : MorseHessianSplitting I f x
  coordinates : OpenPartialHomeomorph E E
  center_mem_source : extChartAt I x x ∈ coordinates.source
  source_subset_chart_target : coordinates.source ⊆ (extChartAt I x).target
  center_to_zero : coordinates (extChartAt I x x) = 0
  smooth_coordinates : ContDiffOn ℝ ∞ coordinates coordinates.source
  smooth_coordinates_symm : ContDiffOn ℝ ∞ coordinates.symm coordinates.target
  normal_form : ∀ y ∈ coordinates.source,
    f ((extChartAt I x).symm y) =
      f x + (2 : ℝ)⁻¹ * QuadraticMap.weightedSumSquares ℝ splitting.weights
        (splitting.isometry (coordinates y))

theorem MorseNormalFormAt.normal_form_standard
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    {y : E} (hy : y ∈ normalForm.coordinates.source) :
    f ((extChartAt I x).symm y) = f x + (2 : ℝ)⁻¹ *
      (-(∑ i ∈ normalForm.splitting.negativeIndices,
          normalForm.splitting.isometry (normalForm.coordinates y) i ^ 2) +
        ∑ i ∈ normalForm.splitting.positiveIndices,
          normalForm.splitting.isometry (normalForm.coordinates y) i ^ 2) := by
  rw [normalForm.normal_form y hy,
    normalForm.splitting.weightedSumSquares_eq_standard]

noncomputable def MorseNormalFormAt.standardCoordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x) (y : E) :
    Fin (Module.finrank ℝ E) → ℝ :=
  fun i => (Real.sqrt 2)⁻¹ * normalForm.splitting.isometry (normalForm.coordinates y) i

noncomputable def MorseNormalFormAt.standardProductCoordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x) (y : E) :
    (Fin (morseIndex I f x) → ℝ) ×
      (Fin (Module.finrank ℝ E - morseIndex I f x) → ℝ) :=
  normalForm.splitting.standardProductEquiv (normalForm.standardCoordinates y)

theorem MorseNormalFormAt.normal_form_unit_standard
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    {y : E} (hy : y ∈ normalForm.coordinates.source) :
    f ((extChartAt I x).symm y) = f x -
      ∑ i ∈ normalForm.splitting.negativeIndices,
        normalForm.standardCoordinates y i ^ 2 +
      ∑ i ∈ normalForm.splitting.positiveIndices,
        normalForm.standardCoordinates y i ^ 2 := by
  rw [normalForm.normal_form_standard hy]
  have hsqrt : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hscale (a : ℝ) : ((Real.sqrt 2)⁻¹ * a) ^ 2 = (2 : ℝ)⁻¹ * a ^ 2 := by
    rw [mul_pow, inv_pow, hsqrt]
  simp_rw [standardCoordinates, hscale, ← Finset.mul_sum]
  ring

theorem MorseNormalFormAt.normal_form_standard_product
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    {y : E} (hy : y ∈ normalForm.coordinates.source) :
    f ((extChartAt I x).symm y) = f x -
      ∑ i, (normalForm.standardProductCoordinates y).1 i ^ 2 +
      ∑ i, (normalForm.standardProductCoordinates y).2 i ^ 2 := by
  rw [normalForm.normal_form_unit_standard hy]
  have hnegative :
      ∑ i ∈ normalForm.splitting.negativeIndices,
          normalForm.standardCoordinates y i ^ 2 =
        ∑ i, (normalForm.standardProductCoordinates y).1 i ^ 2 := by
    rw [← Finset.sum_coe_sort]
    rw [← (normalForm.splitting.negativeCoordinateEquiv.symm).sum_comp]
    simp [standardProductCoordinates, MorseHessianSplitting.standardProductEquiv,
      MorseHessianSplitting.signSplitEquiv, LinearEquiv.piCongrLeft]
  have hpositive :
      ∑ i ∈ normalForm.splitting.positiveIndices,
          normalForm.standardCoordinates y i ^ 2 =
        ∑ i, (normalForm.standardProductCoordinates y).2 i ^ 2 := by
    rw [← Finset.sum_coe_sort]
    rw [← (normalForm.splitting.positiveCoordinateEquiv.symm).sum_comp]
    simp [standardProductCoordinates, MorseHessianSplitting.standardProductEquiv,
      MorseHessianSplitting.signSplitEquiv, LinearEquiv.piCongrLeft]
  rw [hnegative, hpositive]

end Submission
