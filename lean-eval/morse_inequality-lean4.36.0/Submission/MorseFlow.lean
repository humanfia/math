import Submission.MorseFiltration
import Submission.ODELocalFlow
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Topology.Homotopy.Equiv

open LeanEval.Geometry.MorseInequalities
open scoped ContDiff ContinuousMap Manifold NNReal Topology

namespace Submission

noncomputable section

namespace MorseFlow

open MorseFiltration
open Function Manifold Set

set_option linter.style.haveILetI false

abbrev SublevelType {M : Type} (f : M → ℝ) (a : ℝ) :=
  ↥(CriticalValueFiltration.sublevel f a)

def closedBand {M : Type*} (f : M → ℝ) (a b : ℝ) : Set M :=
  f ⁻¹' Set.Icc a b

structure CriticalFreeBand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (a b : ℝ) : Prop where
  order : a < b
  isCompact_closedBand : IsCompact (closedBand f a b)
  noncritical : ∀ x : M, x ∈ closedBand f a b → ¬IsCriticalPoint I f x

theorem criticalFreeBand_of_transition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {a b : ℝ}
    (transition : data.IsCriticalFreeTransition a b) :
    CriticalFreeBand I f a b := by
  refine ⟨transition.1, ?_, ?_⟩
  · exact (isClosed_Icc.preimage hf.smooth.continuous).isCompact
  · intro x hx hcritical
    have hvalue : f x ∈ data.values :=
      (data.mem_values (f x)).mpr ⟨x, hcritical, rfl⟩
    exact transition.2 ⟨f x, hvalue⟩ hx

theorem criticalFreeBand_of_semanticCriticalFree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {a b : ℝ}
    (order : a < b) (interval : data.CriticalFreeInterval a b) :
    CriticalFreeBand I f a b :=
  criticalFreeBand_of_transition hf data ⟨order, interval⟩

def realMfderivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (NormedSpace.fromTangentSpace (f x)).toContinuousLinearMap.comp
    (mfderiv I 𝓘(ℝ) f x)

theorem contMDiffOn_trivializedConstantTangentSection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (x : M) (c : E) :
    let e := trivializationAt E (TangentSpace I) x
    ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, e.symmL ℝ y c⟩ : TangentBundle I M)) e.baseSet := by
  dsimp only
  let e := trivializationAt E (TangentSpace I) x
  rw [e.contMDiffOn_section_baseSet_iff]
  apply contMDiffOn_const.congr
  intro y hy
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy]
  exact e.continuousLinearMapAt_symmL (R := ℝ) hy c

theorem contMDiffOn_realMfderivAt_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {s : Set M}
    {field : ∀ x : M, TangentSpace I x}
    (hfield : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, field x⟩ : TangentBundle I M)) s) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => realMfderivAt I f x (field x)) s := by
  have htangent : ContMDiff I.tangent 𝓘(ℝ).tangent ∞ (tangentMap I 𝓘(ℝ) f) :=
    hf.contMDiff_tangentMap (m := ∞) (by simp)
  have happly := htangent.comp_contMDiffOn hfield
  have hsnd := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp_contMDiffOn happly
  apply hsnd.congr
  intro x _hx
  rfl

def descentFiber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) {a b : ℝ} (_band : CriticalFreeBand I f a b)
    (x : M) : Set (TangentSpace I x) :=
  {v | x ∈ closedBand f a b →
    realMfderivAt I f x v = -1}

theorem convex_descentFiber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) {a b : ℝ} (band : CriticalFreeBand I f a b) (x : M) :
    Convex ℝ (descentFiber I f band x) := by
  by_cases hx : x ∈ closedBand f a b
  · simp only [descentFiber, hx, true_implies]
    exact convex_hyperplane
      (realMfderivAt I f x).isLinear (-1)
  · simpa [descentFiber, hx] using (convex_univ : Convex ℝ (Set.univ : Set (TangentSpace I x)))

def HasLocalNormalizedDescentAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (f : M → ℝ) {a b : ℝ} (band : CriticalFreeBand I f a b) (x : M) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ field : ∀ y : M, TangentSpace I y,
    ContMDiffOn I I.tangent ∞ (fun y => (⟨y, field y⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, field y ∈ descentFiber I f band y

theorem realMfderivAt_ne_zero_of_noncritical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (hx : ¬IsCriticalPoint I f x) :
    realMfderivAt I f x ≠ 0 := by
  intro hzero
  apply hx
  unfold IsCriticalPoint
  ext v
  apply (NormedSpace.fromTangentSpace (f x)).injective
  change realMfderivAt I f x v = 0
  rw [hzero]
  rfl

theorem hasLocalNormalizedDescentAt_of_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {a b : ℝ}
    (band : CriticalFreeBand I f a b) {x : M} (hx : x ∈ closedBand f a b) :
    HasLocalNormalizedDescentAt I f band x := by
  have hderiv := realMfderivAt_ne_zero_of_noncritical (band.noncritical x hx)
  have hexists : ∃ v : TangentSpace I x, realMfderivAt I f x v ≠ 0 := by
    by_contra h
    apply hderiv
    ext v
    by_contra hv
    exact h ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hexists
  let e := trivializationAt E (TangentSpace I) x
  have hxbase : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  let c : E := e.continuousLinearMapAt ℝ x v
  let baseField : ∀ y : M, TangentSpace I y := fun y => e.symmL ℝ y c
  let denominator : M → ℝ := fun y => realMfderivAt I f y (baseField y)
  have hbase : ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, baseField y⟩ : TangentBundle I M)) e.baseSet := by
    simpa only [baseField, e] using
      (contMDiffOn_trivializedConstantTangentSection (I := I) x c)
  have hdenominator : ContMDiffOn I 𝓘(ℝ) ∞ denominator e.baseSet := by
    exact contMDiffOn_realMfderivAt_apply hf.smooth hbase
  have hbase_x : baseField x = v := by
    exact e.symmL_continuousLinearMapAt (R := ℝ) hxbase v
  have hdenominator_x : denominator x ≠ 0 := by
    simpa only [denominator, hbase_x] using hv
  have hdenominator_ne : {y | denominator y ≠ 0} ∈ 𝓝 x := by
    have hcont : ContinuousAt denominator x :=
      (hdenominator x hxbase).continuousWithinAt.continuousAt
        (e.open_baseSet.mem_nhds hxbase)
    exact hcont.eventually_ne hdenominator_x
  let U : Set M := e.baseSet ∩ {y | denominator y ≠ 0}
  let field : ∀ y : M, TangentSpace I y :=
    fun y => (-(denominator y)⁻¹) • baseField y
  refine ⟨U, Filter.inter_mem (e.open_baseSet.mem_nhds hxbase) hdenominator_ne, field, ?_, ?_⟩
  · have hbaseU := hbase.mono (Set.inter_subset_left : U ⊆ e.baseSet)
    have hdenominatorU := hdenominator.mono (Set.inter_subset_left : U ⊆ e.baseSet)
    have hinv : ContMDiffOn I 𝓘(ℝ) ∞ (fun y => -(denominator y)⁻¹) U :=
      (hdenominatorU.inv₀ fun y hy => hy.2).neg
    exact hinv.smul_section hbaseU
  · intro y hy _hyband
    rw [show field y = (-(denominator y)⁻¹) • baseField y by rfl, map_smul]
    change (-(denominator y)⁻¹) * denominator y = -1
    rw [neg_mul, inv_mul_cancel₀ hy.2]

theorem hasLocalNormalizedDescentAt_of_not_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {f : M → ℝ} {a b : ℝ} (band : CriticalFreeBand I f a b)
    {x : M} (hx : x ∉ closedBand f a b) :
    HasLocalNormalizedDescentAt I f band x := by
  let U := (closedBand f a b)ᶜ
  have hopen : IsOpen U := band.isCompact_closedBand.isClosed.isOpen_compl
  refine ⟨U, hopen.mem_nhds hx, fun _ => 0, ?_, ?_⟩
  · exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn
  · intro y hy hyband
    exact (hy hyband).elim

theorem hasLocalNormalizedDescentAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f) {a b : ℝ}
    (band : CriticalFreeBand I f a b) (x : M) :
    HasLocalNormalizedDescentAt I f band x := by
  by_cases hx : x ∈ closedBand f a b
  · exact hasLocalNormalizedDescentAt_of_mem hf band hx
  · exact hasLocalNormalizedDescentAt_of_not_mem band hx

structure NormalizedDescentField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (f : M → ℝ) {a b : ℝ} (band : CriticalFreeBand I f a b) where
  toFun : ∀ x : M, TangentSpace I x
  smooth : ContMDiff I I.tangent ∞
    (fun x => (⟨x, toFun x⟩ : TangentBundle I M))
  descent : ∀ x : M, x ∈ closedBand f a b →
    realMfderivAt I f x (toFun x) = -1

theorem exists_normalizedDescentField_of_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {f : M → ℝ} {a b : ℝ} (band : CriticalFreeBand I f a b)
    (hlocal : ∀ x : M, HasLocalNormalizedDescentAt I f band x) :
    Nonempty (NormalizedDescentField I f band) := by
  obtain ⟨field, hfield⟩ := exists_contMDiffSection_forall_mem_convex_of_local I
    (TangentSpace I : M → Type _) (descentFiber I f band)
    (convex_descentFiber I f band) hlocal
  exact ⟨{
    toFun := field
    smooth := field.contMDiff
    descent := fun x hx => hfield x hx
  }⟩

theorem exists_normalizedDescentField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {a b : ℝ}
    (band : CriticalFreeBand I f a b) :
    Nonempty (NormalizedDescentField I f band) :=
  exists_normalizedDescentField_of_local band (hasLocalNormalizedDescentAt hf band)

structure CompactNoncriticalRegion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) where
  carrier : Set M
  isCompact_carrier : IsCompact carrier
  noncritical : ∀ x ∈ carrier, ¬IsCriticalPoint I f x

def regionDescentFiber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (region : CompactNoncriticalRegion I f) (x : M) :
    Set (TangentSpace I x) :=
  {v | realMfderivAt I f x v ≤ 0 ∧
    (x ∈ region.carrier → realMfderivAt I f x v = -1)}

theorem convex_regionDescentFiber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (region : CompactNoncriticalRegion I f) (x : M) :
    Convex ℝ (regionDescentFiber I f region x) := by
  by_cases hx : x ∈ region.carrier
  · simp only [regionDescentFiber, hx, true_implies]
    exact (convex_halfSpace_le (realMfderivAt I f x).isLinear 0).inter
      (convex_hyperplane (realMfderivAt I f x).isLinear (-1))
  · simpa [regionDescentFiber, hx] using
      (convex_halfSpace_le (realMfderivAt I f x).isLinear 0)

def HasLocalNormalizedDescentOnAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (f : M → ℝ) (region : CompactNoncriticalRegion I f) (x : M) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ field : ∀ y : M, TangentSpace I y,
    ContMDiffOn I I.tangent ∞ (fun y => (⟨y, field y⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, field y ∈ regionDescentFiber I f region y

theorem hasLocalNormalizedDescentOnAt_of_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (region : CompactNoncriticalRegion I f) {x : M} (hx : x ∈ region.carrier) :
    HasLocalNormalizedDescentOnAt I f region x := by
  have hderiv := realMfderivAt_ne_zero_of_noncritical (region.noncritical x hx)
  have hexists : ∃ v : TangentSpace I x, realMfderivAt I f x v ≠ 0 := by
    by_contra h
    apply hderiv
    ext v
    by_contra hv
    exact h ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hexists
  let e := trivializationAt E (TangentSpace I) x
  have hxbase : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  let coordinate : E := e.continuousLinearMapAt ℝ x v
  let baseField : ∀ y : M, TangentSpace I y := fun y => e.symmL ℝ y coordinate
  let denominator : M → ℝ := fun y => realMfderivAt I f y (baseField y)
  have hbase : ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, baseField y⟩ : TangentBundle I M)) e.baseSet := by
    simpa only [baseField, e] using
      (contMDiffOn_trivializedConstantTangentSection (I := I) x coordinate)
  have hdenominator : ContMDiffOn I 𝓘(ℝ) ∞ denominator e.baseSet :=
    contMDiffOn_realMfderivAt_apply hf.smooth hbase
  have hbase_x : baseField x = v :=
    e.symmL_continuousLinearMapAt (R := ℝ) hxbase v
  have hdenominator_x : denominator x ≠ 0 := by
    simpa only [denominator, hbase_x] using hv
  have hdenominator_ne : {y | denominator y ≠ 0} ∈ 𝓝 x := by
    have hcont : ContinuousAt denominator x :=
      (hdenominator x hxbase).continuousWithinAt.continuousAt
        (e.open_baseSet.mem_nhds hxbase)
    exact hcont.eventually_ne hdenominator_x
  let U : Set M := e.baseSet ∩ {y | denominator y ≠ 0}
  let field : ∀ y : M, TangentSpace I y :=
    fun y => (-(denominator y)⁻¹) • baseField y
  refine ⟨U, Filter.inter_mem (e.open_baseSet.mem_nhds hxbase) hdenominator_ne,
    field, ?_, ?_⟩
  · have hbaseU := hbase.mono (Set.inter_subset_left : U ⊆ e.baseSet)
    have hdenominatorU := hdenominator.mono (Set.inter_subset_left : U ⊆ e.baseSet)
    have hinv : ContMDiffOn I 𝓘(ℝ) ∞ (fun y => -(denominator y)⁻¹) U :=
      (hdenominatorU.inv₀ fun y hy => hy.2).neg
    exact hinv.smul_section hbaseU
  · intro y hy
    have heq : realMfderivAt I f y (field y) = -1 := by
      rw [show field y = (-(denominator y)⁻¹) • baseField y by rfl, map_smul]
      change (-(denominator y)⁻¹) * denominator y = -1
      rw [neg_mul, inv_mul_cancel₀ hy.2]
    exact ⟨heq.le.trans (by norm_num), fun _ => heq⟩

theorem hasLocalNormalizedDescentOnAt_of_not_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {f : M → ℝ} (region : CompactNoncriticalRegion I f)
    {x : M} (hx : x ∉ region.carrier) :
    HasLocalNormalizedDescentOnAt I f region x := by
  let U := region.carrierᶜ
  have hopen : IsOpen U := region.isCompact_carrier.isClosed.isOpen_compl
  refine ⟨U, hopen.mem_nhds hx, fun _ => 0, ?_, ?_⟩
  · exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn
  · intro y hy
    constructor
    · simp
    · intro hyregion
      exact (hy hyregion).elim

theorem hasLocalNormalizedDescentOnAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (region : CompactNoncriticalRegion I f) (x : M) :
    HasLocalNormalizedDescentOnAt I f region x := by
  by_cases hx : x ∈ region.carrier
  · exact hasLocalNormalizedDescentOnAt_of_mem hf region hx
  · exact hasLocalNormalizedDescentOnAt_of_not_mem region hx

structure NormalizedDescentFieldOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (f : M → ℝ) (region : CompactNoncriticalRegion I f) where
  toFun : ∀ x : M, TangentSpace I x
  smooth : ContMDiff I I.tangent ∞
    (fun x => (⟨x, toFun x⟩ : TangentBundle I M))
  descent_nonpos : ∀ x, realMfderivAt I f x (toFun x) ≤ 0
  descent : ∀ x ∈ region.carrier, realMfderivAt I f x (toFun x) = -1

theorem exists_normalizedDescentFieldOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (region : CompactNoncriticalRegion I f) :
    Nonempty (NormalizedDescentFieldOn I f region) := by
  obtain ⟨field, hfield⟩ := exists_contMDiffSection_forall_mem_convex_of_local I
    (TangentSpace I : M → Type _) (regionDescentFiber I f region)
    (convex_regionDescentFiber I f region)
    (hasLocalNormalizedDescentOnAt hf region)
  exact ⟨{
    toFun := field
    smooth := field.contMDiff
    descent_nonpos := fun x => (hfield x).1
    descent := fun x hx => (hfield x).2 hx
  }⟩

structure LocalIntegralFlowAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (field : ∀ x : M, TangentSpace I x) (x₀ : M) where
  timeRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  domain : Set M
  isOpen_domain : IsOpen domain
  mem_domain : x₀ ∈ domain
  toFun : M × ℝ → M
  continuousOn : ContinuousOn toFun (domain ×ˢ Icc (-timeRadius) timeRadius)
  zero : ∀ x ∈ domain, toFun (x, 0) = x
  integral : ∀ x ∈ domain,
    IsMIntegralCurveOn (toFun ∘ fun t => (x, t)) field (Ioo (-timeRadius) timeRadius)

def coordinateVectorFieldAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (field : ∀ x : M, TangentSpace I x) (x₀ : M) (y : E) : E :=
  ((extChartAt I.tangent (⟨x₀, field x₀⟩ : TangentBundle I M))
    (⟨(extChartAt I x₀).symm y,
      field ((extChartAt I x₀).symm y)⟩ : TangentBundle I M)).2

set_option backward.isDefEq.respectTransparency false in
theorem exists_localIntegralFlowAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (field : ∀ x : M, TangentSpace I x)
    (hfield : ContMDiff I I.tangent ∞
      (fun x => (⟨x, field x⟩ : TangentBundle I M)))
    (x₀ : M) : Nonempty (LocalIntegralFlowAt I field x₀) := by
  let p : E := extChartAt I x₀ x₀
  have hpTarget : p ∈ interior (extChartAt I x₀).target := by
    exact (I.isInteriorPoint_iff).mp BoundarylessManifold.isInteriorPoint
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp
    (isOpen_interior.mem_nhds hpTarget)
  have hfield1 := (hfield x₀).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  rw [contMDiffAt_iff] at hfield1
  obtain ⟨_, hfieldCoord⟩ := hfield1
  have hcoordinate : ContDiffAt ℝ 1 (coordinateVectorFieldAt (I := I) field x₀) p := by
    exact (hfieldCoord.contDiffAt
      (range_mem_nhds_isInteriorPoint (I := I) BoundarylessManifold.isInteriorPoint)).snd
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one hcoordinate
  have hra : r ≤ a := by
    have hnonneg : (0 : ℝ) ≤ (a : ℝ) - r :=
      le_trans (mul_nonneg NNReal.zero_le_coe (le_max_of_le_left (by linarith)))
        (hpl 0).mul_max_le
    exact_mod_cast sub_nonneg.mp hnonneg
  have ha : (0 : ℝ) < a := by
    exact_mod_cast hr.trans_le hra
  let radius : ℝ := min (a : ℝ) ρ / 2
  have hradius : 0 < radius := half_pos (lt_min ha hρ)
  let a' : ℝ≥0 := ⟨radius, hradius.le⟩
  have ha'le : a' ≤ a := by
    apply NNReal.coe_le_coe.mp
    change radius ≤ (a : ℝ)
    dsimp [radius]
    linarith [min_le_left (a : ℝ) ρ]
  have ha'ρ : (a' : ℝ) < ρ := by
    change radius < ρ
    dsimp [radius]
    linarith [min_le_right (a : ℝ) ρ, hρ]
  let r' : ℝ≥0 := a' / 2
  have hr' : r' < a' := by
    exact half_lt_self (by exact_mod_cast hradius)
  obtain ⟨δ, hδ, hpl'⟩ :=
    IsPicardLindelof.exists_shrink_radius hε (hpl 0) ha'le hr'
  obtain ⟨solution, hsolution, hsolutionCont⟩ :=
    ODELocalFlow.IsPicardLindelof.exists_localFlow_continuousOn_mem_closedBall hpl'
  let U : Set M := (extChartAt I x₀).source ∩
    (extChartAt I x₀) ⁻¹' Metric.ball p r'
  have hballTarget : Metric.closedBall p (a' : ℝ) ⊆ interior (extChartAt I x₀).target :=
    (Metric.closedBall_subset_ball ha'ρ).trans hball
  have hUOpen : IsOpen U := by
    simpa only [U, extChartAt_source] using isOpen_extChartAt_preimage
      (I := I) x₀ (s := Metric.ball p (r' : ℝ)) Metric.isOpen_ball
  have hr'pos : (0 : ℝ) < r' := by
    dsimp [r']
    exact div_pos (by exact_mod_cast hradius) (by norm_num)
  have hxU : x₀ ∈ U := by
    exact ⟨mem_extChartAt_source (I := I) x₀, Metric.mem_ball_self hr'pos⟩
  refine ⟨{
    timeRadius := δ
    timeRadius_pos := hδ
    domain := U
    isOpen_domain := hUOpen
    mem_domain := hxU
    toFun := fun xt => (extChartAt I x₀).symm
      (solution (extChartAt I x₀ xt.1, xt.2))
    continuousOn := by
      have hcoordinates : ContinuousOn
          (fun xt : M × ℝ => (extChartAt I x₀ xt.1, xt.2))
          (U ×ˢ Icc (-δ) δ) := by
        apply ContinuousOn.prodMk
        · apply (continuousOn_extChartAt x₀).comp continuousOn_fst
          intro xt hxt
          exact hxt.1.1
        · exact continuousOn_snd
      have hcoordinates_maps : MapsTo
          (fun xt : M × ℝ => (extChartAt I x₀ xt.1, xt.2))
          (U ×ˢ Icc (-δ) δ)
          (Metric.closedBall p r' ×ˢ Icc (0 - δ) (0 + δ)) := by
        intro xt hxt
        exact ⟨Metric.ball_subset_closedBall hxt.1.2, by simpa using hxt.2⟩
      apply (continuousOn_extChartAt_symm x₀).comp
        (hsolutionCont.comp hcoordinates hcoordinates_maps)
      intro xt hxt
      apply interior_subset
      apply hballTarget
      exact (hsolution _ (Metric.ball_subset_closedBall hxt.1.2)).2.2 _
        (by simpa using hxt.2)
    zero := by
      intro x hx
      change (extChartAt I x₀).symm
        (solution (extChartAt I x₀ x, 0)) = x
      rw [(hsolution _ (Metric.ball_subset_closedBall hx.2)).1]
      exact (extChartAt I x₀).left_inv hx.1
    integral := by
      intro x hx t ht
      let coordinateCurve : ℝ → E := fun s => solution (extChartAt I x₀ x, s)
      let xₜ : M := (extChartAt I x₀).symm (coordinateCurve t)
      have hcoordinate_mem : extChartAt I x₀ x ∈ Metric.closedBall p r' :=
        Metric.ball_subset_closedBall hx.2
      have htIcc : t ∈ Icc (0 - δ) (0 + δ) := by
        simpa using (Ioo_subset_Icc_self ht)
      have hcurve_mem : coordinateCurve t ∈ Metric.closedBall p a' :=
        (hsolution _ hcoordinate_mem).2.2 t htIcc
      have hcurve_interior : coordinateCurve t ∈ interior (extChartAt I x₀).target :=
        hballTarget hcurve_mem
      have hcurve_target : coordinateCurve t ∈ (extChartAt I x₀).target :=
        interior_subset hcurve_interior
      have hderiv : HasDerivAt coordinateCurve
          (fderivWithin ℝ (extChartAt I x₀ ∘ (extChartAt I xₜ).symm)
            (range I) (extChartAt I xₜ xₜ) (field xₜ)) t := by
        exact ((hsolution _ hcoordinate_mem).2.1 t htIcc).hasDerivAt
          (Icc_mem_nhds (by simpa using ht.1) (by simpa using ht.2))
      rw [← tangentCoordChange_def] at hderiv
      have hxt_source : xₜ ∈ (extChartAt I x₀).source :=
        (extChartAt I x₀).map_target hcurve_target
      have hxt_self : xₜ ∈ (extChartAt I xₜ).source :=
        mem_extChartAt_source (I := I) xₜ
      change HasMFDerivWithinAt 𝓘(ℝ) I
        ((extChartAt I x₀).symm ∘ coordinateCurve) (Ioo (-δ) δ) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (field xₜ))
      apply HasMFDerivAt.hasMFDerivWithinAt
      refine ⟨(continuousAt_extChartAt_symm'' hcurve_target).comp hderiv.continuousAt,
        HasDerivWithinAt.hasFDerivWithinAt (𝕜 := ℝ) (F := E) ?_⟩
      simp only [mfld_simps, hasDerivWithinAt_univ]
      change HasDerivAt ((extChartAt I xₜ ∘ (extChartAt I x₀).symm) ∘ coordinateCurve)
        (field xₜ) t
      rw [← tangentCoordChange_self (I := I) (x := xₜ) (z := xₜ)
          (v := field xₜ) hxt_self,
        ← tangentCoordChange_comp (x := x₀) ⟨⟨hxt_self, hxt_source⟩, hxt_self⟩]
      apply HasFDerivAt.comp_hasDerivAt _ _ hderiv
      apply HasFDerivWithinAt.hasFDerivAt (s := range I) _
      · exact mem_nhds_iff.mpr ⟨interior (extChartAt I x₀).target,
          interior_subset.trans (extChartAt_target_subset_range (I := I) x₀),
          isOpen_interior, hcurve_interior⟩
      · rw [← (extChartAt I x₀).right_inv hcurve_target]
        exact hasFDerivWithinAt_tangentCoordChange ⟨hxt_source, hxt_self⟩
  }⟩

structure CompleteIntegralFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (field : ∀ x : M, TangentSpace I x) where
  toFlow : Flow ℝ M
  integral : ∀ x : M, IsMIntegralCurve (fun t => toFlow t x) field

theorem exists_completeIntegralFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [Nonempty M]
    (field : ∀ x : M, TangentSpace I x)
    (hfield : ContMDiff I I.tangent ∞
      (fun x => (⟨x, field x⟩ : TangentBundle I M))) :
    Nonempty (CompleteIntegralFlow I field) := by
  classical
  let boxes : ∀ x : M, LocalIntegralFlowAt I field x := fun x =>
    Classical.choice (exists_localIntegralFlowAt field hfield x)
  obtain ⟨centers, hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (boxes x).domain) (fun x => (boxes x).isOpen_domain) (by
      intro x _hx
      exact mem_iUnion.mpr ⟨x, (boxes x).mem_domain⟩)
  have hcenters : centers.Nonempty := by
    by_contra hempty
    have hcenters_empty : centers = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    let x : M := Classical.choice (inferInstanceAs (Nonempty M))
    simpa [hcenters_empty] using hcover (mem_univ x)
  let minRadius : ℝ := centers.inf' hcenters (fun x => (boxes x).timeRadius)
  have hminRadius : 0 < minRadius := by
    exact (Finset.lt_inf'_iff hcenters).mpr fun x _hx => (boxes x).timeRadius_pos
  let ε : ℝ := minRadius / 2
  have hε : 0 < ε := half_pos hminRadius
  have hε_le (x : M) (hx : x ∈ centers) : ε ≤ (boxes x).timeRadius := by
    exact (half_le_self hminRadius.le).trans
      (Finset.inf'_le (fun x => (boxes x).timeRadius) hx)
  have hlocal : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧
      IsMIntegralCurveOn γ field (Ioo (-ε) ε) := by
    intro x
    rcases mem_iUnion.mp (hcover (mem_univ x)) with ⟨center, hx⟩
    rcases mem_iUnion.mp hx with ⟨hcenter, hxDomain⟩
    refine ⟨fun t => (boxes center).toFun (x, t), (boxes center).zero x hxDomain, ?_⟩
    exact ((boxes center).integral x hxDomain).mono
      (Ioo_subset_Ioo (neg_le_neg (hε_le center hcenter)) (hε_le center hcenter))
  have hfield1 : ContMDiff I I.tangent 1
      (fun x => (⟨x, field x⟩ : TangentBundle I M)) :=
    hfield.of_le (by simp)
  have hglobal : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ field :=
    exists_isMIntegralCurve_of_isMIntegralCurveOn hfield1 hε hlocal
  choose curve hcurve_zero hcurve_integral using hglobal
  let raw : ℝ × M → M := fun tx => curve tx.2 tx.1
  have hraw_zero (x : M) : raw (0, x) = x := hcurve_zero x
  have hraw_add (t s : ℝ) (x : M) : raw (t + s, x) = raw (t, raw (s, x)) := by
    have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
      (t₀ := 0) hfield1 ((hcurve_integral x).comp_add s)
      (hcurve_integral (curve x s)) (by simp [hcurve_zero])
    exact congrFun heq t
  have hraw_near (tx : ℝ × M) (htx : tx.1 ∈ Ioo (-ε) ε) : ContinuousAt raw tx := by
    rcases mem_iUnion.mp (hcover (mem_univ tx.2)) with ⟨center, hx⟩
    rcases mem_iUnion.mp hx with ⟨hcenter, hxDomain⟩
    have hεradius := hε_le center hcenter
    have htRadius : tx.1 ∈ Ioo (-(boxes center).timeRadius)
        (boxes center).timeRadius := by
      constructor <;> linarith [htx.1, htx.2]
    have hlocalContinuous : ContinuousAt
        (fun tx : ℝ × M => (boxes center).toFun (tx.2, tx.1)) tx := by
      have hboxContinuous : ContinuousAt (boxes center).toFun (tx.2, tx.1) :=
        (boxes center).continuousOn.continuousAt (prod_mem_nhds
          ((boxes center).isOpen_domain.mem_nhds hxDomain)
          (Icc_mem_nhds htRadius.1 htRadius.2))
      simpa [Function.comp_def] using hboxContinuous.comp_of_eq
        (continuousAt_snd.prodMk continuousAt_fst) rfl
    apply hlocalContinuous.congr_of_eventuallyEq
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds htx.1 htx.2)
      ((boxes center).isOpen_domain.mem_nhds hxDomain)] with y hy
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (t₀ := 0) (show 0 ∈ Ioo (-(boxes center).timeRadius)
        (boxes center).timeRadius by
          exact ⟨neg_lt_zero.mpr (boxes center).timeRadius_pos,
            (boxes center).timeRadius_pos⟩)
      hfield1
      ((hcurve_integral y.2).isMIntegralCurveOn _)
      ((boxes center).integral y.2 hy.2)
      (by simpa [Function.comp_def, hcurve_zero] using
        ((boxes center).zero y.2 hy.2).symm)
    exact heq (Ioo_subset_Ioo (neg_le_neg hεradius) hεradius hy.1)
  have htime_continuous (t : ℝ) : Continuous (fun x : M => raw (t, x)) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε)
    have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hε.le) hn
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hstep : |t / (n : ℝ)| < ε := by
      have hnabs : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
      rw [abs_div, hnabs, div_lt_iff₀ hnpos]
      rw [div_lt_iff₀ hε] at hn
      simpa [mul_comm] using hn
    have hstep_continuous : Continuous (fun x : M => raw (t / (n : ℝ), x)) := by
      rw [continuous_iff_continuousAt]
      intro x
      simpa [Function.comp_def] using
        (hraw_near (t / (n : ℝ), x) (abs_lt.mp hstep)).comp_of_eq
          (continuousAt_const.prodMk continuousAt_id) rfl
    have hiterate (k : ℕ) (x : M) :
        raw ((k : ℝ) * (t / (n : ℝ)), x) =
          (fun y : M => raw (t / (n : ℝ), y))^[k] x := by
      induction k generalizing x with
      | zero => simp [hraw_zero]
      | succ k ih =>
          rw [Nat.cast_succ, add_mul, one_mul, hraw_add, ih,
            Function.iterate_succ_apply]
    apply (hstep_continuous.iterate n).congr
    intro x
    rw [← hiterate]
    congr 2
    field_simp
  have hraw_continuous : Continuous raw := by
    rw [continuous_iff_continuousAt]
    intro tx
    have hnearZero : ContinuousAt (fun y : ℝ × M => raw (y.1 - tx.1, y.2)) tx := by
      simpa [Function.comp_def] using
        (hraw_near (0, tx.2) (by exact ⟨by linarith, hε⟩)).comp_of_eq
          ((continuousAt_fst.sub continuousAt_const).prodMk continuousAt_snd) (by simp)
    have htranslated : ContinuousAt
        (fun y : ℝ × M => raw (tx.1, raw (y.1 - tx.1, y.2))) tx := by
      simpa [Function.comp_def] using
        (htime_continuous tx.1).continuousAt.comp hnearZero
    apply htranslated.congr_of_eventuallyEq
    filter_upwards [] with y
    rw [← hraw_add]
    congr 2
    ring_nf
  refine ⟨{
    toFlow := {
      toFun := fun t x => raw (t, x)
      cont' := hraw_continuous
      map_add' := hraw_add
      map_zero' := hraw_zero
    }
    integral := hcurve_integral
  }⟩

theorem exists_finite_free_enlargement (values : Finset ℝ) {a b : ℝ}
    (hfree : ∀ c ∈ values, ¬(a ≤ c ∧ c ≤ b)) :
    ∃ lower upper : ℝ, lower < a ∧ b < upper ∧
      ∀ c ∈ values, ¬(lower ≤ c ∧ c ≤ upper) := by
  classical
  have hlower : ∃ lower : ℝ, lower < a ∧
      ∀ c ∈ values, lower ≤ c → a ≤ c := by
    by_cases hbelow : (values.filter fun c => c < a).Nonempty
    · let greatest := (values.filter fun c => c < a).max' hbelow
      have hgreatest_mem : greatest ∈ values.filter fun c => c < a :=
        Finset.max'_mem _ hbelow
      have hgreatest_lt : greatest < a := (Finset.mem_filter.mp hgreatest_mem).2
      refine ⟨(greatest + a) / 2, by linarith, ?_⟩
      intro c hc hlc
      by_contra hca
      have hc_lt : c < a := lt_of_not_ge hca
      have hc_filter : c ∈ values.filter fun d => d < a := Finset.mem_filter.mpr ⟨hc, hc_lt⟩
      have hc_le : c ≤ greatest := Finset.le_max' _ _ hc_filter
      linarith
    · refine ⟨a - 1, by linarith, ?_⟩
      intro c hc _hlc
      by_contra hca
      exact hbelow ⟨c, Finset.mem_filter.mpr ⟨hc, lt_of_not_ge hca⟩⟩
  have hupper : ∃ upper : ℝ, b < upper ∧
      ∀ c ∈ values, c ≤ upper → c ≤ b := by
    by_cases habove : (values.filter fun c => b < c).Nonempty
    · let least := (values.filter fun c => b < c).min' habove
      have hleast_mem : least ∈ values.filter fun c => b < c :=
        Finset.min'_mem _ habove
      have hb_least : b < least := (Finset.mem_filter.mp hleast_mem).2
      refine ⟨(b + least) / 2, by linarith, ?_⟩
      intro c hc hcu
      by_contra hcb
      have hb_c : b < c := lt_of_not_ge hcb
      have hc_filter : c ∈ values.filter fun d => b < d := Finset.mem_filter.mpr ⟨hc, hb_c⟩
      have hleast_le : least ≤ c := Finset.min'_le _ _ hc_filter
      linarith
    · refine ⟨b + 1, by linarith, ?_⟩
      intro c hc _hcu
      by_contra hcb
      exact habove ⟨c, Finset.mem_filter.mpr ⟨hc, lt_of_not_ge hcb⟩⟩
  obtain ⟨lower, hlower_a, hlower⟩ := hlower
  obtain ⟨upper, hb_upper, hupper⟩ := hupper
  refine ⟨lower, upper, hlower_a, hb_upper, ?_⟩
  intro c hc hcu
  exact hfree c hc ⟨hlower c hc hcu.1, hupper c hc hcu.2⟩

theorem exists_enlargedCriticalFreeBand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] {f : M → ℝ} (hf : IsMorseFunction I f) {a b : ℝ}
    (band : CriticalFreeBand I f a b) :
    ∃ lower upper : ℝ, lower < a ∧ b < upper ∧
      Nonempty (CriticalFreeBand I f lower upper) := by
  let values := criticalValueFinset hf
  have hfree : ∀ c ∈ values, ¬(a ≤ c ∧ c ≤ b) := by
    intro c hc hacb
    obtain ⟨x, hcritical, hxc⟩ := (mem_criticalValueFinset hf c).mp (by simpa [values] using hc)
    subst c
    exact band.noncritical x hacb hcritical
  obtain ⟨lower, upper, hlower, hupper, hfree'⟩ :=
    exists_finite_free_enlargement values hfree
  refine ⟨lower, upper, hlower, hupper, ⟨{
    order := hlower.trans (band.order.trans hupper)
    isCompact_closedBand :=
      (isClosed_Icc.preimage hf.smooth.continuous).isCompact
    noncritical := ?_
  }⟩⟩
  intro x hx hcritical
  have hvalue : f x ∈ values := by
    simpa [values] using (mem_criticalValueFinset hf (f x)).mpr ⟨x, hcritical, rfl⟩
  exact hfree' (f x) hvalue hx

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_along_completeIntegralFlow_of_mdifferentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : M → ℝ}
    (field : ∀ x : M, TangentSpace I x)
    (complete : CompleteIntegralFlow I field)
    (x : M) (t : ℝ)
    (hg : MDifferentiableAt I 𝓘(ℝ) g (complete.toFlow t x)) :
    HasDerivAt (fun s => g (complete.toFlow s x))
      (realMfderivAt I g (complete.toFlow t x) (field (complete.toFlow t x))) t := by
  have hgderiv := hg.hasMFDerivAt
  have hcurve := complete.integral x t
  have hcomp := hgderiv.comp t hcurve
  have hderiv := hcomp.2.hasDerivWithinAt
  have hvalue :
      ((mfderiv I 𝓘(ℝ) g (complete.toFlow t x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (field (complete.toFlow t x)))) 1 =
      (mfderiv I 𝓘(ℝ) g (complete.toFlow t x))
        (field (complete.toFlow t x)) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    simp
  simp only [mfld_simps, Function.comp_apply, hasDerivWithinAt_univ] at hderiv
  convert hderiv using 1 <;>
    first | rfl | exact hvalue.symm

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_along_completeIntegralFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (field : ∀ x : M, TangentSpace I x)
    (complete : CompleteIntegralFlow I field)
    (x : M) (t : ℝ) :
    HasDerivAt (fun s => f (complete.toFlow s x))
      (realMfderivAt I f (complete.toFlow t x) (field (complete.toFlow t x))) t := by
  exact hasDerivAt_along_completeIntegralFlow_of_mdifferentiableAt field complete x t
    (hf.smooth.mdifferentiableAt (by simp))

theorem antitone_value_along_completeIntegralFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (field : ∀ x : M, TangentSpace I x)
    (complete : CompleteIntegralFlow I field)
    (hfield : ∀ x, realMfderivAt I f x (field x) ≤ 0)
    (x : M) : Antitone (fun t => f (complete.toFlow t x)) := by
  exact antitone_of_hasDerivAt_nonpos
    (fun t => hasDerivAt_along_completeIntegralFlow hf field complete x t)
    (fun t => hfield (complete.toFlow t x))

theorem eventually_lt_right_of_hasDerivAt_neg
    {g : ℝ → ℝ} {t d : ℝ} (hderiv : HasDerivAt g d t) (hd : d < 0) :
    {s | g s < g t} ∈ 𝓝[>] t := by
  have hslopeNeg : {s | slope g t s < 0} ∈ 𝓝[>] t :=
    (hderiv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)) (Iio_mem_nhds hd)
  filter_upwards [hslopeNeg, self_mem_nhdsWithin] with s hs hsRight
  rw [slope_def_field] at hs
  rcases (div_neg_iff.mp hs) with hdenNeg | hnumNeg
  · exact (not_lt_of_ge (sub_nonneg.mpr hsRight.le) hdenNeg.2).elim
  · exact sub_neg.mp hnumNeg.1

theorem exact_descent_of_completeIntegralFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    {a b lower upper : ℝ} (hlower : lower < a) (hupper : b < upper)
    (extended : CriticalFreeBand I f lower upper)
    (normalized : NormalizedDescentField I f extended)
    (complete : CompleteIntegralFlow I normalized.toFun)
    (x : M) (hxa : a ≤ f x) (hxb : f x ≤ b)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ f x - a) :
    f (complete.toFlow t x) = f x - t := by
  let curve : ℝ → M := fun s => complete.toFlow s x
  let g : ℝ → ℝ := fun s => f (curve s)
  let linear : ℝ → ℝ := fun s => f x - s
  have hcurve_continuous : Continuous curve := (complete.integral x).continuous
  have hg_continuous : Continuous g := hf.smooth.continuous.comp hcurve_continuous
  have hlinear_continuous : Continuous linear := continuous_const.sub continuous_id
  have hderiv (s : ℝ) (hs : g s ∈ Icc lower upper) : HasDerivAt g (-1) s := by
    have h := hasDerivAt_along_completeIntegralFlow hf normalized.toFun complete x s
    change HasDerivAt g _ s at h ⊢
    rw [normalized.descent (curve s) hs] at h
    exact h
  let interval : Set ℝ := Icc 0 (f x - a)
  let good : Set interval := {s | g s = linear s}
  have hgood_closed : IsClosed good := by
    exact isClosed_eq (hg_continuous.comp continuous_subtype_val)
      (hlinear_continuous.comp continuous_subtype_val)
  have hgood_open : IsOpen good := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hsT : (s : ℝ) ≤ f x - a := s.2.2
    have hlinear_lower : a ≤ linear s := by
      dsimp [linear]
      linarith
    have hlinear_upper : linear s ≤ b := by
      dsimp [linear]
      linarith
    have hsafe_at : g s ∈ Ioo lower upper := by
      change g s = linear s at hs
      rw [hs]
      exact ⟨hlower.trans_le hlinear_lower, hlinear_upper.trans_lt hupper⟩
    have hsafe_nhds : g ⁻¹' Ioo lower upper ∈ 𝓝 (s : ℝ) :=
      (isOpen_Ioo.preimage hg_continuous).mem_nhds hsafe_at
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsafe_nhds
    have heq : EqOn g linear (Metric.ball (s : ℝ) δ) := by
      apply Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (s : ℝ) δ).isPreconnected
      · intro y hy
        exact (hderiv y (Ioo_subset_Icc_self (hball hy))).differentiableAt.differentiableWithinAt
      · intro y _hy
        exact ((hasDerivAt_id y).const_sub (f x)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [(hderiv y (Ioo_subset_Icc_self (hball hy))).deriv]
        have hlinearDeriv : HasDerivAt linear (-1) y := by
          exact (hasDerivAt_id y).const_sub (f x)
        rw [hlinearDeriv.deriv]
      · exact Metric.mem_ball_self hδ
      · exact hs
    have hball_nhds : Subtype.val ⁻¹' Metric.ball (s : ℝ) δ ∈ 𝓝 s :=
      (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
        (Metric.mem_ball_self hδ)
    apply Filter.mem_of_superset hball_nhds
    intro y hy
    exact heq hy
  letI : PreconnectedSpace interval := Subtype.preconnectedSpace isPreconnected_Icc
  have hgood_nonempty : good.Nonempty := by
    have hTnonneg : 0 ≤ f x - a := sub_nonneg.mpr hxa
    refine ⟨⟨0, ⟨le_rfl, hTnonneg⟩⟩, ?_⟩
    change f (complete.toFlow 0 x) = f x - 0
    rw [complete.toFlow.map_zero_apply]
    ring
  have hgood_univ : good = univ :=
    (show IsClopen good from ⟨hgood_closed, hgood_open⟩).eq_univ hgood_nonempty
  have htmem : (⟨t, ht0, htT⟩ : interval) ∈ good := by
    rw [hgood_univ]
    exact mem_univ _
  exact htmem

theorem exact_descent_of_completeIntegralFlowOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    {a b lower upper : ℝ} (hlower : lower < a) (hupper : b < upper)
    (region : CompactNoncriticalRegion I f)
    (normalized : NormalizedDescentFieldOn I f region)
    (complete : CompleteIntegralFlow I normalized.toFun)
    (x : M) (hxa : a ≤ f x) (hxb : f x ≤ b)
    (hregion : ∀ s ∈ Icc 0 (f x - a),
      f (complete.toFlow s x) ∈ Icc lower upper →
        complete.toFlow s x ∈ region.carrier)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ f x - a) :
    f (complete.toFlow t x) = f x - t := by
  let curve : ℝ → M := fun s => complete.toFlow s x
  let g : ℝ → ℝ := fun s => f (curve s)
  let linear : ℝ → ℝ := fun s => f x - s
  have hcurve_continuous : Continuous curve := (complete.integral x).continuous
  have hg_continuous : Continuous g := hf.smooth.continuous.comp hcurve_continuous
  have hlinear_continuous : Continuous linear := continuous_const.sub continuous_id
  have hderiv (s : ℝ) (hsInterval : s ∈ Icc 0 (f x - a))
      (hs : g s ∈ Icc lower upper) : HasDerivAt g (-1) s := by
    have h := hasDerivAt_along_completeIntegralFlow hf normalized.toFun complete x s
    change HasDerivAt g _ s at h ⊢
    rw [normalized.descent (curve s) (hregion s hsInterval hs)] at h
    exact h
  let interval : Set ℝ := Icc 0 (f x - a)
  let good : Set interval := {s | g s = linear s}
  have hgood_closed : IsClosed good := by
    exact isClosed_eq (hg_continuous.comp continuous_subtype_val)
      (hlinear_continuous.comp continuous_subtype_val)
  have hgood_open : IsOpen good := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hlinear_lower : a ≤ linear s := by
      dsimp [linear]
      linarith [s.2.2]
    have hlinear_upper : linear s ≤ b := by
      dsimp [linear]
      linarith [s.2.1]
    have hsafe_at : g s ∈ Ioo lower upper := by
      change g s = linear s at hs
      rw [hs]
      exact ⟨hlower.trans_le hlinear_lower, hlinear_upper.trans_lt hupper⟩
    have hsafe_nhds : g ⁻¹' Ioo lower upper ∈ 𝓝 (s : ℝ) :=
      (isOpen_Ioo.preimage hg_continuous).mem_nhds hsafe_at
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsafe_nhds
    have hball_nhds : Subtype.val ⁻¹' Metric.ball (s : ℝ) δ ∈ 𝓝 s :=
      (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
        (Metric.mem_ball_self hδ)
    apply Filter.mem_of_superset hball_nhds
    intro y hy
    by_cases hys : (y : ℝ) = (s : ℝ)
    · have hSubtype : y = s := Subtype.ext hys
      exact hSubtype ▸ hs
    · let segment : Set ℝ := uIcc (s : ℝ) (y : ℝ)
      have hsegmentInterval : segment ⊆ interval := by
        change uIcc (s : ℝ) (y : ℝ) ⊆ interval
        rw [← segment_eq_uIcc]
        exact (convex_Icc (0 : ℝ) (f x - a)).segment_subset s.2 y.2
      have hsegmentBall : segment ⊆ Metric.ball (s : ℝ) δ := by
        change uIcc (s : ℝ) (y : ℝ) ⊆ Metric.ball (s : ℝ) δ
        rw [← segment_eq_uIcc]
        exact (convex_ball (s : ℝ) δ).segment_subset (Metric.mem_ball_self hδ) hy
      have hdiffg : DifferentiableOn ℝ g segment := by
        intro z hz
        exact (hderiv z (hsegmentInterval hz)
          (Ioo_subset_Icc_self (hball (hsegmentBall hz)))).differentiableAt.differentiableWithinAt
      have hdiffLinear : DifferentiableOn ℝ linear segment := by
        intro z _hz
        exact ((hasDerivAt_id z).const_sub (f x)).differentiableAt.differentiableWithinAt
      have hunique : UniqueDiffOn ℝ segment := by
        simpa only [segment] using uniqueDiffOn_uIcc (Ne.symm hys)
      have hderivEq : segment.EqOn (fderivWithin ℝ g segment)
          (fderivWithin ℝ linear segment) := by
        intro z hz
        have hzUnique := hunique z hz
        rw [(hderiv z (hsegmentInterval hz)
          (Ioo_subset_Icc_self (hball (hsegmentBall hz)))).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            hzUnique]
        have hlinearDeriv : HasDerivAt linear (-1) z :=
          (hasDerivAt_id z).const_sub (f x)
        rw [hlinearDeriv.hasFDerivAt.hasFDerivWithinAt.fderivWithin hzUnique]
      change g (y : ℝ) = linear (y : ℝ)
      exact (convex_uIcc (s : ℝ) (y : ℝ)).eqOn_of_fderivWithin_eq
        hdiffg hdiffLinear hunique hderivEq left_mem_uIcc hs right_mem_uIcc
  letI : PreconnectedSpace interval := Subtype.preconnectedSpace isPreconnected_Icc
  have hgood_nonempty : good.Nonempty := by
    have hTnonneg : 0 ≤ f x - a := sub_nonneg.mpr hxa
    refine ⟨⟨0, ⟨le_rfl, hTnonneg⟩⟩, ?_⟩
    change f (complete.toFlow 0 x) = f x - 0
    rw [complete.toFlow.map_zero_apply]
    ring
  have hgood_univ : good = univ :=
    (show IsClopen good from ⟨hgood_closed, hgood_open⟩).eq_univ hgood_nonempty
  have htmem : (⟨t, ht0, htT⟩ : interval) ∈ good := by
    rw [hgood_univ]
    exact mem_univ _
  exact htmem

structure CompleteNormalizedDescentFlowOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (f : M → ℝ) (region : CompactNoncriticalRegion I f) where
  field : NormalizedDescentFieldOn I f region
  flow : CompleteIntegralFlow I field.toFun

theorem exists_completeNormalizedDescentFlowOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [Nonempty M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (region : CompactNoncriticalRegion I f) :
    Nonempty (CompleteNormalizedDescentFlowOn I f region) := by
  obtain ⟨field⟩ := exists_normalizedDescentFieldOn hf region
  obtain ⟨flow⟩ := exists_completeIntegralFlow field.toFun field.smooth
  exact ⟨{ field := field, flow := flow }⟩

structure CriticalFreeFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) {a b : ℝ} (band : CriticalFreeBand I f a b) where
  toFun : ℝ × M → M
  continuous_toFun : Continuous toFun
  zero : ∀ x : M, toFun (0, x) = x
  descent : ∀ x : M, a ≤ f x → f x ≤ b → ∀ t : ℝ, 0 ≤ t → t ≤ f x - a →
    f (toFun (t, x)) = f x - t

theorem exists_criticalFreeFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {a b : ℝ}
    (band : CriticalFreeBand I f a b) :
    Nonempty (CriticalFreeFlow I f band) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · letI : IsEmpty M := hM
    refine ⟨{
      toFun := fun tx => isEmptyElim tx.2
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro tx
        exact isEmptyElim tx.2
      zero := fun x => isEmptyElim x
      descent := fun x => isEmptyElim x
    }⟩
  · letI : Nonempty M := hM
    obtain ⟨lower, upper, hlower, hupper, ⟨extended⟩⟩ :=
      exists_enlargedCriticalFreeBand hf band
    let normalized := Classical.choice (exists_normalizedDescentField hf extended)
    let complete := Classical.choice
      (exists_completeIntegralFlow normalized.toFun normalized.smooth)
    refine ⟨{
      toFun := fun tx => complete.toFlow tx.1 tx.2
      continuous_toFun := complete.toFlow.cont'
      zero := complete.toFlow.map_zero_apply
      descent := ?_
    }⟩
    intro x hxa hxb t ht0 htT
    exact exact_descent_of_completeIntegralFlow hf hlower hupper extended normalized
      complete x hxa hxb t ht0 htT

def stoppingTime {M : Type*} (f : M → ℝ) (a : ℝ) (x : M) : ℝ :=
  max (f x - a) 0

theorem continuous_stoppingTime
    {M : Type*} [TopologicalSpace M] {f : M → ℝ} (hf : Continuous f) (a : ℝ) :
    Continuous (stoppingTime f a) := by
  exact (hf.sub continuous_const).max continuous_const

theorem stoppingTime_eq_zero_of_le
    {M : Type*} {f : M → ℝ} {a : ℝ} {x : M} (hx : f x ≤ a) :
    stoppingTime f a x = 0 := by
  rw [stoppingTime, max_eq_right]
  linarith

theorem stoppingTime_eq_sub_of_le
    {M : Type*} {f : M → ℝ} {a : ℝ} {x : M} (hx : a ≤ f x) :
    stoppingTime f a x = f x - a := by
  rw [stoppingTime, max_eq_left]
  linarith

theorem stoppingTime_nonneg {M : Type*} (f : M → ℝ) (a : ℝ) (x : M) :
    0 ≤ stoppingTime f a x :=
  le_max_right _ _

def sublevelInclusion {M : Type} [TopologicalSpace M] (f : M → ℝ)
    {a b : ℝ} (hab : a ≤ b) : C(SublevelType f a, SublevelType f b) where
  toFun x := ⟨x.1, x.2.trans hab⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

def stoppedRetraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} (hf : Continuous f) {a b : ℝ} (band : CriticalFreeBand I f a b)
    (flow : CriticalFreeFlow I f band) : C(SublevelType f b, SublevelType f a) where
  toFun x := ⟨flow.toFun (stoppingTime f a x.1, x.1), by
    change f (flow.toFun (stoppingTime f a x.1, x.1)) ≤ a
    rcases le_total (f x.1) a with hx | hx
    · rw [stoppingTime_eq_zero_of_le hx, flow.zero]
      exact hx
    · have hdescent := flow.descent x.1 hx x.2 (f x.1 - a) (by linarith) le_rfl
      rw [stoppingTime_eq_sub_of_le hx, hdescent]
      linarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply flow.continuous_toFun.comp
    exact ((continuous_stoppingTime hf a).comp continuous_subtype_val).prodMk
      continuous_subtype_val

theorem stoppedRetraction_inclusion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} (hf : Continuous f) {a b : ℝ} (band : CriticalFreeBand I f a b)
    (flow : CriticalFreeFlow I f band) (x : SublevelType f a) :
    stoppedRetraction hf band flow (sublevelInclusion f band.order.le x) = x := by
  apply Subtype.ext
  change flow.toFun (stoppingTime f a x.1, x.1) = x.1
  rw [stoppingTime_eq_zero_of_le x.2, flow.zero]

def stoppedHomotopy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} (hf : Continuous f) {a b : ℝ} (band : CriticalFreeBand I f a b)
    (flow : CriticalFreeFlow I f band) :
    ContinuousMap.Homotopy (ContinuousMap.id (SublevelType f b))
      ((sublevelInclusion f band.order.le).comp (stoppedRetraction hf band flow)) where
  toFun tx := ⟨flow.toFun ((tx.1 : ℝ) * stoppingTime f a tx.2.1, tx.2.1), by
    change f (flow.toFun ((tx.1 : ℝ) * stoppingTime f a tx.2.1, tx.2.1)) ≤ b
    rcases le_total (f tx.2.1) a with hx | hx
    · rw [stoppingTime_eq_zero_of_le hx, mul_zero, flow.zero]
      exact tx.2.2
    · have htime_nonneg : 0 ≤ (tx.1 : ℝ) * (f tx.2.1 - a) :=
        mul_nonneg tx.1.2.1 (sub_nonneg.mpr hx)
      have htime_le : (tx.1 : ℝ) * (f tx.2.1 - a) ≤ f tx.2.1 - a := by
        nlinarith [tx.1.2.2, sub_nonneg.mpr hx]
      have hdescent := flow.descent tx.2.1 hx tx.2.2
        ((tx.1 : ℝ) * (f tx.2.1 - a)) htime_nonneg htime_le
      have hxupper : f tx.2.1 ≤ b := tx.2.2
      rw [stoppingTime_eq_sub_of_le hx, hdescent]
      linarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply flow.continuous_toFun.comp
    have hpoint : Continuous (fun tx : Set.Icc (0 : ℝ) 1 × SublevelType f b => tx.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have htime : Continuous
        (fun tx : Set.Icc (0 : ℝ) 1 × SublevelType f b =>
          (tx.1 : ℝ) * stoppingTime f a tx.2.1) :=
      (continuous_subtype_val.comp continuous_fst).mul
        ((continuous_stoppingTime hf a).comp hpoint)
    exact htime.prodMk hpoint
  map_zero_left x := by
    apply Subtype.ext
    change flow.toFun (0 * stoppingTime f a x.1, x.1) = x.1
    rw [zero_mul, flow.zero]
  map_one_left x := by
    apply Subtype.ext
    change flow.toFun (1 * stoppingTime f a x.1, x.1) =
      flow.toFun (stoppingTime f a x.1, x.1)
    rw [one_mul]

def lowerSublevelSubset {M : Type} [TopologicalSpace M]
    (f : M → ℝ) (a b : ℝ) : Set (SublevelType f b) :=
  {x | f x.1 ≤ a}

def stoppedDeformation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} (hf : Continuous f) {a b : ℝ} (band : CriticalFreeBand I f a b)
    (flow : CriticalFreeFlow I f band) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (SublevelType f b))
      ((sublevelInclusion f band.order.le).comp (stoppedRetraction hf band flow))
      (lowerSublevelSubset f a b) where
  toHomotopy := stoppedHomotopy hf band flow
  prop' := by
    intro t x hx
    apply Subtype.ext
    change flow.toFun ((t : ℝ) * stoppingTime f a x.1, x.1) = x.1
    rw [stoppingTime_eq_zero_of_le hx, mul_zero, flow.zero]

def sublevelHomotopyEquivOfFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} (hf : Continuous f) {a b : ℝ} (band : CriticalFreeBand I f a b)
    (flow : CriticalFreeFlow I f band) :
    SublevelType f a ≃ₕ SublevelType f b where
  toFun := sublevelInclusion f band.order.le
  invFun := stoppedRetraction hf band flow
  left_inv := by
    have hcomp : (stoppedRetraction hf band flow).comp
        (sublevelInclusion f band.order.le) = ContinuousMap.id (SublevelType f a) := by
      ext x
      exact congrArg Subtype.val (stoppedRetraction_inclusion hf band flow x)
    rw [hcomp]
  right_inv := ⟨(stoppedDeformation hf band flow).toHomotopy.symm⟩

def sublevelHomotopyEquivOfCriticalFree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {a b : ℝ}
    (band : CriticalFreeBand I f a b) :
    SublevelType f a ≃ₕ SublevelType f b :=
  sublevelHomotopyEquivOfFlow hf.smooth.continuous band
    (Classical.choice (exists_criticalFreeFlow hf band))

def sublevelHomotopyEquivOfSemanticCriticalFree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {a b : ℝ}
    (order : a < b) (interval : data.CriticalFreeInterval a b) :
    SublevelType f a ≃ₕ SublevelType f b :=
  sublevelHomotopyEquivOfCriticalFree hf
    (criticalFreeBand_of_semanticCriticalFree hf data order interval)

end MorseFlow

end

end Submission
