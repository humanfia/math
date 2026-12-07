import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Frames
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.TimeTransport
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CurvatureArrays

open Set Bundle
open scoped Topology ContDiff Manifold
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__PIC2__curvature_compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Point values of the representatives in the fixed initial frame bundle. -/
noncomputable def initialVectors
    (z : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)))
    (i : Fin (Module.finrank ℝ E)) : E := frameRepresentative (E := E) z i z.val.1

theorem initialVectors_packed
    (z : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)))
    (i : Fin (Module.finrank ℝ E)) :
    @TotalSpace.mk' M (TangentSpace I) E z.val.1 (initialVectors (E := E) z i) = z.val.2 i :=
  congrFun (congrArg Prod.snd (packedFrame_representative z)) i

theorem initialVectors_continuous (i : Fin (Module.finrank ℝ E)) :
    Continuous (fun z : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)) =>
      @TotalSpace.mk' M (TangentSpace I) E z.val.1 (initialVectors (E := E) z i)) := by
  simp only [initialVectors_packed]
  exact (continuous_apply i).comp continuous_subtype_val.snd

variable (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S)
    (b : ℝ) (hb : 0 ≤ b) (hsubset : Icc 0 b ⊆ S)

/-- Every initial frame is transported in its own tangent fiber. -/
noncomputable def movingVectors (t : ℝ)
    (z : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)))
    (i : Fin (Module.finrank ℝ E)) : E :=
  timeTransport g S hS hg b hb hsubset t z.val.1 (initialVectors (E := E) z i)

/-- Curvature array evaluated on the transported initial frame. -/
noncomputable def realizedCurvature
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (t : ℝ)
    (z : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E))) :
    Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
  intrinsicArray (metricAt (g t) z.val.1) (R t z.val.1)
    (movingVectors (E := E) g S hS hg b hb hsubset t z)

variable (h₀ : ∀ x (v w : TangentSpace I x), inner ℝ v w = (g 0).inner x v w)

include h₀ in
theorem movingVectors_orthonormal {t : ℝ} (ht : t ∈ Icc 0 b)
    (z : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)))
    (i j : Fin (Module.finrank ℝ E)) :
    (g t).inner z.val.1 (movingVectors (E := E) g S hS hg b hb hsubset t z i)
      (movingVectors (E := E) g S hS hg b hb hsubset t z j) = if i = j then 1 else 0 := by
  rw [movingVectors, movingVectors, timeTransport_preserves g S hS hg b hb hsubset _ ht,
    ← h₀]
  by_cases hij : i = j <;>
    simpa [metricForm_apply, initialVectors, hij] using frameRepresentative_isFrame (E := E) z i j

include h₀ in
/-- Every later orthonormal tuple is the transport of a frame in the fixed compact set. -/
theorem movingVectors_surjective {t : ℝ} (ht : t ∈ Icc 0 b) (x : M)
    (V : Fin (Module.finrank ℝ E) → E)
    (hV : ∀ i j, (g t).inner x (V i) (V j) = if i = j then 1 else 0) :
    ∃ z : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)),
      z.val.1 = x ∧ ∀ i, movingVectors (E := E) g S hS hg b hb hsubset t z i = V i := by
  choose v hv using fun i => (timeTransport_bijective g S hS hg b hb hsubset x ht).surjective (V i)
  have hvi (i j : Fin (Module.finrank ℝ E)) : @inner ℝ (TangentSpace I x) inferInstance (v i) (v j) =
      if i = j then 1 else 0 := by
    rw [h₀, ← timeTransport_preserves g S hS hg b hb hsubset x ht, hv i, hv j]
    exact hV i j
  let z : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)) :=
    ⟨(x, fun i => TotalSpace.mk' E x (v i)), packedVectors_mem_frameSet (E := E) (I := I) (x := x) v (by
      intro i j
      by_cases hij : i = j <;> simpa [hij] using hvi i j)⟩
  refine ⟨z, rfl, ?_⟩
  intro i
  have he : initialVectors (E := E) z i = v i :=
    TotalSpace.mk_injective (F := E) x (initialVectors_packed (E := E) z i)
  simpa only [movingVectors, he] using hv i

include h₀ in
/-- The exact range of the realization is the intrinsic orthonormal-frame range. -/
theorem realizedCurvature_range_intrinsic
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) {t : ℝ} (ht : t ∈ Icc 0 b) :
    range (realizedCurvature g S hS hg b hb hsubset R t) =
      {A | ∃ x : M, ∃ V : Fin (Module.finrank ℝ E) → E,
        (∀ i j, (g t).inner x (V i) (V j) = if i = j then 1 else 0) ∧
        intrinsicArray (metricAt (g t) x) (R t x) V = A} := by
  ext A
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.val.1, movingVectors (E := E) g S hS hg b hb hsubset t z,
      movingVectors_orthonormal g S hS hg b hb hsubset h₀ ht z, rfl⟩
  · rintro ⟨x, V, hV, rfl⟩
    obtain ⟨z, hzx, hzV⟩ := movingVectors_surjective g S hS hg b hb hsubset h₀ ht x V hV
    refine ⟨z, ?_⟩
    dsimp only [realizedCurvature]
    rw [funext hzV, hzx]

/-- Test-field representatives give exactly the same range as pointwise vectors. -/
theorem intrinsic_range_eq_test_fields
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hR : ∀ t ∈ S, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x)
    {t : ℝ} (ht : t ∈ S) :
    {A | ∃ x : M, ∃ V : Fin (Module.finrank ℝ E) → E,
      (∀ i j, (g t).inner x (V i) (V j) = if i = j then 1 else 0) ∧
      intrinsicArray (metricAt (g t) x) (R t x) V = A} =
    {A | ∃ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X i x))) ∧
      ∃ x, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) ∧
      (fun i j k l => (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t)
        (X i) (X j) (X l) x) (X k x)) = A} := by
  ext A
  constructor
  · rintro ⟨x, V, hV, rfl⟩
    choose X hX hXx using fun i =>
      Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (x := x) (V i)
    refine ⟨X, hX, x, ?_, ?_⟩
    · simpa only [hXx] using hV
    · funext i j k l
      rw [← hR t ht (X i) (X j) (X l) (hX i) (hX j) (hX l) x]
      simp only [intrinsicArray, metricAt, hXx]
      rfl
  · rintro ⟨X, hX, x, horth, rfl⟩
    refine ⟨x, fun i => X i x, horth, ?_⟩
    funext i j k l
    exact congrArg (fun v => (g t).inner x v (X k x))
      (hR t ht (X i) (X j) (X l) (hX i) (hX j) (hX l) x)

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
