import Submission.Obl.SphereFlow__PIC2__curvature_compact.LocalCompact

set_option linter.unusedSectionVars false

open Bundle Set Filter
open scoped Manifold ContDiff Topology Classical

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__PIC2__curvature_compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable {ι : Type*} [Fintype ι]

/-- A family of smooth fields, evaluated at one common base point. -/
def packedFrame (X : ι → Fields I M) (x : M) :
    M × (ι → TotalSpace E (TangentSpace I : M → Type _)) :=
  (x, fun i => TotalSpace.mk' E x (X i x))

/-- The orthonormal frame bundle embedded in the precise ambient space of o095. -/
def frameSet : Set (M × (ι → TotalSpace E (TangentSpace I : M → Type _))) :=
  {p | ∃ X : ι → Fields I M, IsFrame X p.1 ∧ packedFrame X p.1 = p}

/-- Every orthonormal tuple of tangent vectors is represented by smooth fields. -/
theorem packedVectors_mem_frameSet {x : M} (v : ι → TangentSpace I x)
    (hv : ∀ i j, inner ℝ (v i) (v j) = if i = j then 1 else 0) :
    (x, fun i => TotalSpace.mk' E x (v i)) ∈ frameSet (I := I) := by
  choose X hX hXx using fun i =>
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (v i)
  refine ⟨fun i => ⟨X i, hX i⟩, ?_, ?_⟩
  · intro i j
    change inner ℝ (X i x) (X j x) = _
    simpa only [hXx] using hv i j
  · change (x, fun i => TotalSpace.mk' E x (X i x)) = _
    simp only [hXx]

/-- Equal tuples in the ambient bundle have the same values at the base point. -/
theorem packedFrame_injective_at {X Y : ι → Fields I M} {x : M}
    (h : packedFrame X x = packedFrame Y x) : ∀ i, X i x = Y i x := by
  intro i
  apply TotalSpace.mk_injective (F := E) x
  exact congrFun (congrArg Prod.snd h) i

/-- A choice of smooth representatives of one orthonormal frame. -/
noncomputable def frameRepresentative
    (z : frameSet (I := I) (M := M) (ι := ι)) : ι → Fields I M :=
  z.property.choose

theorem frameRepresentative_isFrame (z : frameSet (I := I) (M := M) (ι := ι)) :
    IsFrame (frameRepresentative z) z.val.1 := z.property.choose_spec.1

theorem packedFrame_representative (z : frameSet (I := I) (M := M) (ι := ι)) :
    packedFrame (frameRepresentative z) z.val.1 = z.val := z.property.choose_spec.2

/-- Any function of a frame's pointwise values descends to the frame bundle. -/
noncomputable def frameFunction {V : Type*} (v : (ι → Fields I M) → M → V)
    (z : frameSet (I := I) (M := M) (ι := ι)) : V :=
  v (frameRepresentative z) z.val.1

theorem frameFunction_packed {V : Type*} (v : (ι → Fields I M) → M → V)
    (hv : ∀ (X Y : ι → Fields I M) (x : M), (∀ i, X i x = Y i x) → v X x = v Y x)
    (X : ι → Fields I M) (x : M) (hX : IsFrame X x) :
    frameFunction v ⟨packedFrame X x, X, hX, rfl⟩ = v X x := by
  apply hv
  apply packedFrame_injective_at
  exact packedFrame_representative ⟨packedFrame X x, X, hX, rfl⟩

/-- Descending a tensor to the bundle preserves exactly its frame-value range. -/
theorem range_frameFunction {V : Type*} (v : (ι → Fields I M) → M → V)
    (hv : ∀ (X Y : ι → Fields I M) (x : M), (∀ i, X i x = Y i x) → v X x = v Y x) :
    Set.range (frameFunction v) = {w | ∃ X x, IsFrame X x ∧ v X x = w} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨frameRepresentative z, z.val.1, frameRepresentative_isFrame z, rfl⟩
  · rintro ⟨X, x, hX, rfl⟩
    exact ⟨⟨packedFrame X x, X, hX, rfl⟩, frameFunction_packed v hv X x hX⟩

/-- Continuous parameterization of fiber vectors by coefficients of smooth fields. -/
theorem continuous_parameterVector (X : ι → Fields I M) (i : ι) :
    Continuous (fun p : M × (ι → ι → ℝ) =>
      TotalSpace.mk' E p.1 (combination X (p.2 i) p.1)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_fst, ?_⟩
  let e := trivializationAt E (TangentSpace I : M → Type _) p.1
  have hX (a : ι) : ContinuousAt (fun q : M × (ι → ι → ℝ) =>
      (e (TotalSpace.mk' E q.1 (X a q.1))).2) p := by
    have h := (FiberBundle.continuousAt_section E p.1).mp
      (X a).contMDiff.continuous.continuousAt
    exact h.comp continuousAt_fst
  have hc : ContinuousAt (fun q : M × (ι → ι → ℝ) =>
      ∑ a, q.2 i a • (e (TotalSpace.mk' E q.1 (X a q.1))).2) p := by
    apply tendsto_finsetSum
    intro a _
    exact (by fun_prop : ContinuousAt (fun q : M × (ι → ι → ℝ) => q.2 i a) p).smul (hX a)
  apply hc.congr_of_eventuallyEq
  have hb := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) p.1)
  filter_upwards [continuousAt_fst.tendsto.eventually hb] with q hq
  rw [combination_apply]
  have he (v : TangentSpace I q.1) :
      (e (TotalSpace.mk' E q.1 v)).2 = e.continuousLinearMapAt ℝ q.1 v :=
    (Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq v).symm
  change (e (TotalSpace.mk' E q.1 (∑ a, q.2 i a • X a q.1))).2 = _
  simp only [he, map_sum, map_smul]

/-- Continuous parameterization of tuples of fiber vectors. -/
theorem continuous_parameterFrame (X : ι → Fields I M) :
    Continuous (fun p : M × (ι → ι → ℝ) =>
      packedFrame (fun i => combination X (p.2 i)) p.1) :=
  continuous_fst.prodMk (continuous_pi (continuous_parameterVector X))

variable [CompactSpace M]

/-- Compactness of the full initial orthonormal frame bundle, including rank zero. -/
theorem isCompact_frameSet :
    IsCompact (frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E))) := by
  choose X S hS hSc C hC hrep using exists_local_parameters (I := I) (M := M)
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover S hS
  let A (x : M) :=
    (fun p : M × (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) =>
      packedFrame (fun i => combination (X x) (p.2 i)) p.1) ''
        parameterDomain (X x) (S x) (C x)
  have hA (x : M) : IsCompact (A x) :=
    (isCompact_parameterDomain (X x) (hSc x) (C x)).image (continuous_parameterFrame (X x))
  have heq : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)) = ⋃ x ∈ s, A x := by
    ext p
    constructor
    · rintro ⟨Y, hY, hYp⟩
      have hp : p.1 ∈ ⋃ x ∈ s, S x := by rw [hs]; trivial
      obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.mp hp
      choose B hB hBY using fun i => hrep x p.1 hpx (Y i p.1) (norm_of_isFrame hY i)
      have hB' : ‖B‖ ≤ C x := (pi_norm_le_iff_of_nonneg (hC x)).mpr hB
      have hframe : IsFrame (fun i => combination (X x) (B i)) p.1 := by
        intro i j
        simpa only [metricForm_apply, hBY] using hY i j
      apply Set.mem_iUnion₂.mpr
      refine ⟨x, hx, (p.1, B), ⟨⟨hpx, ?_⟩, hframe⟩, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_zero_right] using hB'
      · calc
          packedFrame (fun i => combination (X x) (B i)) p.1 = packedFrame Y p.1 := by
            simp only [packedFrame, hBY]
          _ = p := hYp
    · intro hp
      obtain ⟨x, hx, q, hq, rfl⟩ := Set.mem_iUnion₂.mp hp
      exact ⟨fun i => combination (X x) (q.2 i), hq.2, rfl⟩
  rw [heq]
  exact s.isCompact_biUnion (fun x _ => hA x)

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
