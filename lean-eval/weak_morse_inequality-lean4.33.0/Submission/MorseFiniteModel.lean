import Submission.MorseModel
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Topology.Category.TopPair

open LeanEval.Geometry.WeakMorseInequality
open scoped Manifold ContDiff ContinuousMap Topology

namespace Submission

noncomputable section

namespace MorseFiniteModel

open CategoryTheory CategoryTheory.Limits Function Set
open MorseAttachment MorseFiltration MorseFlow MorseModel

universe u

theorem attachmentCell_eq_base_iff
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) (hi : Topology.IsEmbedding i)
    (d : D) (x : A) :
    attachmentCellCoprojection a i d = attachmentBaseCoprojection a i x ↔
      ∃ s : S, i s = d ∧ a s = x := by
  have hpush : IsPushout
      ((forget TopCat).map (TopCat.ofHom i)) ((forget TopCat).map (TopCat.ofHom a))
      ((forget TopCat).map (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)))
      ((forget TopCat).map (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i))) :=
    ((IsPushout.of_hasPushout (TopCat.ofHom a) (TopCat.ofHom i)).flip).map
      (forget TopCat)
  have hiType : Function.Injective ((forget TopCat).map (TopCat.ofHom i)) := hi.injective
  change ((forget TopCat).map
      (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i))) d =
    ((forget TopCat).map
      (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i))) x ↔ _
  exact Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
    (f := (forget TopCat).map (TopCat.ofHom i))
    (g := (forget TopCat).map (TopCat.ofHom a))
    (c := hpush.cocone) hpush.isColimit hiType d x

theorem attachmentBaseCoprojection_injective
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) (hi : Topology.IsEmbedding i) :
    Function.Injective (attachmentBaseCoprojection a i) := by
  have hpush : IsPushout
      ((forget TopCat).map (TopCat.ofHom i)) ((forget TopCat).map (TopCat.ofHom a))
      ((forget TopCat).map (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i)))
      ((forget TopCat).map (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i))) :=
    ((IsPushout.of_hasPushout (TopCat.ofHom a) (TopCat.ofHom i)).flip).map
      (forget TopCat)
  have hiType : Function.Injective ((forget TopCat).map (TopCat.ofHom i)) := hi.injective
  change Function.Injective ((forget TopCat).map
    (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i)))
  exact Types.pushoutCocone_inr_injective_of_isColimit
    (f := (forget TopCat).map (TopCat.ofHom i))
    (g := (forget TopCat).map (TopCat.ofHom a))
    (c := hpush.cocone) hpush.isColimit hiType

theorem attachmentBase_preimage_image
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) (hi : Topology.IsEmbedding i) (s : Set A) :
    attachmentBaseCoprojection a i ⁻¹' (attachmentBaseCoprojection a i '' s) = s :=
  preimage_image_eq s (attachmentBaseCoprojection_injective a i hi)

theorem attachmentCell_preimage_base_image
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) (hi : Topology.IsEmbedding i) (s : Set A) :
    attachmentCellCoprojection a i ⁻¹' (attachmentBaseCoprojection a i '' s) =
      i '' (a ⁻¹' s) := by
  ext d
  constructor
  · rintro ⟨x, hx, hxd⟩
    obtain ⟨z, hzD, hzA⟩ :=
      (attachmentCell_eq_base_iff a i hi d x).mp hxd.symm
    refine ⟨z, ?_, hzD⟩
    change a z ∈ s
    simpa [hzA] using hx
  · rintro ⟨z, hz, rfl⟩
    refine ⟨a z, hz, ?_⟩
    exact ConcreteCategory.congr_hom
      (pushout.condition (f := TopCat.ofHom a) (g := TopCat.ofHom i)) z

set_option backward.isDefEq.respectTransparency false in
theorem attachmentBaseCoprojection_isClosedEmbedding
    {S A D : Type u} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    (a : C(S, A)) (i : C(S, D)) (hi : Topology.IsClosedEmbedding i) :
    Topology.IsClosedEmbedding (attachmentBaseCoprojection a i) := by
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (attachmentBaseCoprojection a i).continuous
    (attachmentBaseCoprojection_injective a i hi.isEmbedding)
  intro s hs
  let cocone : PushoutCocone (TopCat.ofHom a) (TopCat.ofHom i) :=
    PushoutCocone.mk (pushout.inl (TopCat.ofHom a) (TopCat.ofHom i))
      (pushout.inr (TopCat.ofHom a) (TopCat.ofHom i))
      (pushout.condition (f := TopCat.ofHom a) (g := TopCat.ofHom i))
  have hzero : IsClosed ((fun z : S => attachmentBaseCoprojection a i (a z)) ⁻¹'
      (attachmentBaseCoprojection a i '' s)) := by
    have hinjective := attachmentBaseCoprojection_injective a i hi.isEmbedding
    have heq : (fun z : S => attachmentBaseCoprojection a i (a z)) ⁻¹'
        (attachmentBaseCoprojection a i '' s) = a ⁻¹' s := by
      ext z
      constructor
      · rintro ⟨x, hx, hzx⟩
        change a z ∈ s
        rw [← hinjective hzx]
        exact hx
      · intro hz
        exact ⟨a z, hz, rfl⟩
    rw [heq]
    exact hs.preimage a.continuous
  have hleft : IsClosed (attachmentBaseCoprojection a i ⁻¹'
      (attachmentBaseCoprojection a i '' s)) := by
    rw [attachmentBase_preimage_image a i hi.isEmbedding s]
    exact hs
  have hright : IsClosed (attachmentCellCoprojection a i ⁻¹'
      (attachmentBaseCoprojection a i '' s)) := by
    rw [attachmentCell_preimage_base_image a i hi.isEmbedding s]
    exact hi.isClosedMap _ (hs.preimage a.continuous)
  apply (TopCat.isClosed_iff_of_isColimit cocone
    (pushoutIsPushout (TopCat.ofHom a) (TopCat.ofHom i))
    (attachmentBaseCoprojection a i '' s)).2
  rintro (_ | (_ | _))
  · change IsClosed ((fun z : S =>
      attachmentBaseCoprojection a i (a z)) ⁻¹'
      (attachmentBaseCoprojection a i '' s))
    exact hzero
  · change IsClosed (attachmentBaseCoprojection a i ⁻¹'
      (attachmentBaseCoprojection a i '' s))
    exact hleft
  · change IsClosed (attachmentCellCoprojection a i ⁻¹'
      (attachmentBaseCoprojection a i '' s))
    exact hright

abbrev CriticalPointLabel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) :=
  {x : M // IsCriticalPoint I f x}

@[reducible] noncomputable def criticalPointFintype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) :
    Fintype (CriticalPointLabel I f) :=
  hf.critical_finite.fintype

noncomputable def criticalPointLabels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) :
    Finset (CriticalPointLabel I f) := by
  classical
  letI := criticalPointFintype hf
  exact Finset.univ

@[simp]
theorem mem_criticalPointLabels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : CriticalPointLabel I f) :
    x ∈ criticalPointLabels hf := by
  classical
  simp [criticalPointLabels]

noncomputable def criticalFiberLabels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue) :
    Finset (CriticalPointLabel I f) :=
  (criticalPointLabels hf).filter fun x => f x.1 = c.1

@[simp]
theorem mem_criticalFiberLabels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue)
    (x : CriticalPointLabel I f) :
    x ∈ criticalFiberLabels hf data c ↔ f x.1 = c.1 := by
  classical
  simp [criticalFiberLabels]

noncomputable def addCriticalFiberLabels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue)
    (labels : Finset (CriticalPointLabel I f)) :
    Finset (CriticalPointLabel I f) := by
  classical
  exact labels ∪ criticalFiberLabels hf data c

@[simp]
theorem mem_addCriticalFiberLabels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue)
    (labels : Finset (CriticalPointLabel I f)) (x : CriticalPointLabel I f) :
    x ∈ addCriticalFiberLabels hf data c labels ↔
      x ∈ labels ∨ f x.1 = c.1 := by
  classical
  simp [addCriticalFiberLabels]

noncomputable def criticalFiberLabelEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue) :
    CriticalFiber I f data c ≃ {x // x ∈ criticalFiberLabels hf data c} where
  toFun x := ⟨⟨x.1, x.2.1⟩, (mem_criticalFiberLabels hf data c _).mpr x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, (mem_criticalFiberLabels hf data c _).mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

structure MorseModelStage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (data : CriticalValueFiltration I f)
    (i : data.FiltrationIndex) where
  space : TopCat
  labels : Finset (CriticalPointLabel I f)
  cellDimension : CriticalPointLabel I f → ℕ
  label_mem_iff : ∀ x, x ∈ labels ↔ f x.1 ≤ data.filtrationLevelAt i
  cellDimension_eq : ∀ x, cellDimension x = morseIndex I f x.1
  equivalence : space ≃ₕ SublevelType f (data.filtrationLevelAt i)

theorem MorseModelStage.disjoint_criticalFiberLabels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {i : data.FiltrationIndex}
    (stage : MorseModelStage I f data i) (c : data.CriticalValue)
    (lower_eq : data.filtrationLevelAt i = data.crossingLower c) :
    Disjoint stage.labels (criticalFiberLabels hf data c) := by
  rw [Finset.disjoint_left]
  intro x hxStage hxFiber
  have hbelow := (stage.label_mem_iff x).mp hxStage
  have hvalue := (mem_criticalFiberLabels hf data c x).mp hxFiber
  rw [lower_eq, hvalue] at hbelow
  exact (not_le_of_gt (data.crossingLower_lt_value c)) hbelow

noncomputable def criticalFiberNewLabelEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue)
    (labels : Finset (CriticalPointLabel I f))
    (hdisjoint : Disjoint labels (criticalFiberLabels hf data c)) :
    CriticalFiber I f data c ≃
      {x // x ∈ addCriticalFiberLabels hf data c labels ∧ x ∉ labels} where
  toFun x := by
    let label := (criticalFiberLabelEquiv hf data c) x
    refine ⟨label.1, ?_, ?_⟩
    · exact (mem_addCriticalFiberLabels hf data c labels label.1).mpr
        (Or.inr ((mem_criticalFiberLabels hf data c label.1).mp label.2))
    · intro hlabel
      exact (Finset.disjoint_left.mp hdisjoint) hlabel label.2
  invFun x := by
    exact (criticalFiberLabelEquiv hf data c).symm ⟨x.1, by
    rcases (mem_addCriticalFiberLabels hf data c labels x.1).mp
      x.2.1 with hlabel | hvalue
    · exact (x.2.2 hlabel).elim
    · exact (mem_criticalFiberLabels hf data c x.1).mpr hvalue
    ⟩
  left_inv x := by
    apply (criticalFiberLabelEquiv hf data c).injective
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

theorem boundaryAsCell_isClosedEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {c : data.CriticalValue}
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    Topology.IsClosedEmbedding (family.boundaryAsCell x) := by
  change Topology.IsClosedEmbedding
    (Set.inclusion (family.cellCoreBoundary_subset_cellCoreDisk x))
  exact Topology.IsClosedEmbedding.inclusion
    (family.cellCoreBoundary_subset_cellCoreDisk x)
    ((Metric.isClosed_sphere.prod isClosed_singleton).preimage continuous_subtype_val)

theorem boundaryToCells_isClosedEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {c : data.CriticalValue}
    (family : SimultaneousLocalAttachments I f data c) :
    Topology.IsClosedEmbedding family.boundaryToCells := by
  refine ⟨?_, ?_⟩
  · change Topology.IsEmbedding
      (Sigma.map id fun x => family.boundaryAsCell x)
    rw [Topology.isEmbedding_sigmaMap injective_id]
    exact fun x => (boundaryAsCell_isClosedEmbedding family x).isEmbedding
  · rw [isClosed_sigma_iff]
    intro x
    have hrange : Sigma.mk x ⁻¹' range family.boundaryToCells =
        range (family.boundaryAsCell x) := by
      ext y
      constructor
      · rintro ⟨⟨zlabel, zcell⟩, hz⟩
        change Sigma.mk zlabel (family.boundaryAsCell zlabel zcell) =
          Sigma.mk x y at hz
        cases hz
        exact ⟨zcell, rfl⟩
      · rintro ⟨z, rfl⟩
        exact ⟨⟨x, z⟩, rfl⟩
    rw [hrange]
    exact (boundaryAsCell_isClosedEmbedding family x).isClosed_range

noncomputable def lowerTerminalStage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ}
    (data : CriticalValueFiltration I f) :
    MorseModelStage I f data data.lowerTerminalIndex := by
  letI : IsEmpty (SublevelType f data.lowerTerminal) :=
    ⟨fun x => (not_le_of_gt (data.lowerTerminal_lt x.1)) x.2⟩
  refine {
    space := TopCat.of PEmpty
    labels := ∅
    cellDimension := fun x => morseIndex I f x.1
    label_mem_iff := ?_
    cellDimension_eq := fun _ => rfl
    equivalence := ?_
  }
  · intro x
    simp [data.filtrationLevelAt_lowerTerminalIndex,
      not_le_of_gt (data.lowerTerminal_lt x.1)]
  · rw [data.filtrationLevelAt_lowerTerminalIndex]
    exact (Homeomorph.empty : PEmpty ≃ₜ
      SublevelType f data.lowerTerminal).toHomotopyEquiv

noncomputable def crossingAttachment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue) :
    CrossingCellAttachment I f data c :=
  Classical.choice (attachCellsAtCriticalValue hf data c)

@[simp]
theorem crossingAttachment_cellDimension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue)
    (x : CriticalFiber I f data c) :
    (crossingAttachment hf data c).cellDimension x = morseIndex I f x.1 :=
  (crossingAttachment hf data c).cellDimension_eq_morseIndex x

noncomputable def castSublevelHomotopyEquiv
    {X : Type*} {M : Type} [TopologicalSpace X] [TopologicalSpace M]
    (f : M → ℝ) {a b : ℝ} (h : a = b)
    (equivalence : X ≃ₕ SublevelType f b) :
    X ≃ₕ SublevelType f a := by
  rw [h]
  exact equivalence

@[simp]
theorem castSublevelHomotopyEquiv_coe
    {X : Type*} {M : Type} [TopologicalSpace X] [TopologicalSpace M]
    (f : M → ℝ) {a b : ℝ} (h : a = b)
    (equivalence : X ≃ₕ SublevelType f b) (x : X) :
    (castSublevelHomotopyEquiv f h equivalence x).1 = (equivalence x).1 := by
  subst b
  rfl

noncomputable def MorseModelStage.crossingStageEquivalence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f}
    {i : data.FiltrationIndex} (stage : MorseModelStage I f data i)
    (c : data.CriticalValue)
    (lower_eq : data.filtrationLevelAt i = data.crossingLower c) :
    stage.space ≃ₕ SublevelType f (data.crossingLower c) :=
  castSublevelHomotopyEquiv f lower_eq.symm stage.equivalence

noncomputable def MorseModelStage.advance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {i j : data.FiltrationIndex}
    (stage : MorseModelStage I f data i)
    (transition : data.SemanticTransition
      (data.filtrationLevelAt i) (data.filtrationLevelAt j)) :
    MorseModelStage I f data j := by
  classical
  cases transition with
  | criticalFree order interval =>
      refine {
        space := stage.space
        labels := stage.labels
        cellDimension := stage.cellDimension
        label_mem_iff := ?_
        cellDimension_eq := stage.cellDimension_eq
        equivalence := stage.equivalence.trans
          (sublevelHomotopyEquivOfSemanticCriticalFree hf data order interval)
      }
      intro x
      rw [stage.label_mem_iff]
      constructor
      · exact fun hx => hx.trans order.le
      · intro hx
        by_cases hxi : f x.1 ≤ data.filtrationLevelAt i
        · exact hxi
        · let c : data.CriticalValue :=
            ⟨f x.1, (data.mem_values (f x.1)).mpr ⟨x.1, x.2, rfl⟩⟩
          exact (interval c ⟨le_of_not_ge hxi, hx⟩).elim
  | crossing c lower_eq upper_eq exactCriticalValue =>
      let attachment := crossingAttachment hf data c
      let stageEquiv := stage.crossingStageEquivalence c lower_eq
      refine {
        space := TopCat.of (AttachmentPushout
          ((stageEquiv.trans attachment.lowerFlankEquivalence).invFun.comp
            attachment.family.attachingMap)
          attachment.family.boundaryToCells)
        labels := addCriticalFiberLabels hf data c stage.labels
        cellDimension := stage.cellDimension
        label_mem_iff := ?_
        cellDimension_eq := stage.cellDimension_eq
        equivalence := castSublevelHomotopyEquiv f upper_eq
          (crossingPushoutBaseChangeHomotopyEquiv attachment stageEquiv)
      }
      · intro x
        rw [mem_addCriticalFiberLabels, stage.label_mem_iff]
        constructor
        · rintro (hx | hx)
          · apply hx.trans
            rw [lower_eq, upper_eq]
            exact (data.crossingLower_lt_value c).le.trans
              (data.value_lt_crossingUpper c).le
          · rw [hx, upper_eq]
            exact (data.value_lt_crossingUpper c).le
        · intro hx
          by_cases hxi : f x.1 ≤ data.filtrationLevelAt i
          · exact Or.inl hxi
          · exact Or.inr (exactCriticalValue x.1 x.2 (le_of_not_ge hxi) hx)

theorem semanticTransition_order
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {a b : ℝ}
    (transition : data.SemanticTransition a b) : a < b := by
  cases transition with
  | criticalFree order _ => exact order
  | crossing c lower_eq upper_eq _ =>
      rw [lower_eq, upper_eq]
      exact (data.crossingLower_lt_value c).trans (data.value_lt_crossingUpper c)

noncomputable def MorseModelStage.stepMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {i j : data.FiltrationIndex}
    (stage : MorseModelStage I f data i)
    (transition : data.SemanticTransition
      (data.filtrationLevelAt i) (data.filtrationLevelAt j)) :
    stage.space ⟶ (stage.advance hf data transition).space := by
  cases transition with
  | criticalFree => exact 𝟙 stage.space
  | crossing c lower_eq _ _ =>
      let attachment := crossingAttachment hf data c
      let stageEquiv := stage.crossingStageEquivalence c lower_eq
      exact TopCat.ofHom (attachmentBaseCoprojection
        ((stageEquiv.trans attachment.lowerFlankEquivalence).invFun.comp
          attachment.family.attachingMap)
        attachment.family.boundaryToCells)

set_option backward.isDefEq.respectTransparency false in
theorem crossingAttachment_comparison_base
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {c : data.CriticalValue}
    (attachment : CrossingCellAttachment I f data c)
    (y : SublevelType f attachment.family.lowerLevel) :
    attachment.comparison
        (attachmentBaseCoprojection attachment.family.attachingMap
          attachment.family.boundaryToCells y) =
      attachment.family.lowerToUpperMorphism y := by
  exact ConcreteCategory.congr_hom
    attachment.family.pushoutInl_cellAttachmentComparison y

set_option backward.isDefEq.respectTransparency false in
theorem MorseModelStage.stepMap_comparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {i j : data.FiltrationIndex}
    (stage : MorseModelStage I f data i)
    (transition : data.SemanticTransition
      (data.filtrationLevelAt i) (data.filtrationLevelAt j)) (x : stage.space) :
    (stage.advance hf data transition).equivalence
        (stage.stepMap hf data transition x) =
      sublevelInclusion f (semanticTransition_order transition).le (stage.equivalence x) := by
  cases transition with
  | criticalFree order interval => rfl
  | crossing c lower_eq upper_eq exactCriticalValue =>
      let attachment := crossingAttachment hf data c
      let stageEquiv := stage.crossingStageEquivalence c lower_eq
      apply Subtype.ext
      have htarget (y : (stage.advance hf data
          (.crossing c lower_eq upper_eq exactCriticalValue)).space) :
          ((stage.advance hf data
            (.crossing c lower_eq upper_eq exactCriticalValue)).equivalence y).1 =
            ((crossingPushoutBaseChangeHomotopyEquiv attachment stageEquiv) y).1 := by
        simp only [MorseModelStage.advance]
        exact castSublevelHomotopyEquiv_coe f upper_eq
          (crossingPushoutBaseChangeHomotopyEquiv
            (crossingAttachment hf data c)
            (stage.crossingStageEquivalence c lower_eq)) y
      rw [htarget]
      change ((crossingPushoutBaseChangeHomotopyEquiv attachment stageEquiv)
        (attachmentBaseCoprojection
          ((stageEquiv.trans attachment.lowerFlankEquivalence).invFun.comp
            attachment.family.attachingMap)
          attachment.family.boundaryToCells x)).1 = _
      rw [crossingPushoutBaseChangeHomotopyEquiv_base]
      obtain ⟨hlower, hbase, _, _, hupper⟩ := attachment.crossingCellAttachment_diagram
      rw [hupper]
      rw [ContinuousMap.comp_apply]
      rw [crossingAttachment_comparison_base]
      rw [attachment.upperFlankEquivalence_toFun]
      rw [ContinuousMap.HomotopyEquiv.trans_apply, hlower]
      change (stageEquiv x).1 = (stage.equivalence x).1
      exact castSublevelHomotopyEquiv_coe f lower_eq.symm stage.equivalence x

set_option backward.isDefEq.respectTransparency false in
theorem MorseModelStage.stepMap_isEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {i j : data.FiltrationIndex}
    (stage : MorseModelStage I f data i)
    (transition : data.SemanticTransition
      (data.filtrationLevelAt i) (data.filtrationLevelAt j)) :
    Topology.IsEmbedding (stage.stepMap hf data transition) := by
  cases transition with
  | criticalFree => exact Topology.IsEmbedding.id
  | crossing c lower_eq _ _ =>
      let attachment := crossingAttachment hf data c
      let stageEquiv := stage.crossingStageEquivalence c lower_eq
      change Topology.IsEmbedding (attachmentBaseCoprojection
        ((stageEquiv.trans attachment.lowerFlankEquivalence).invFun.comp
          attachment.family.attachingMap)
        attachment.family.boundaryToCells)
      exact (attachmentBaseCoprojection_isClosedEmbedding _ _
        (boundaryToCells_isClosedEmbedding attachment.family)).isEmbedding

inductive MorseModelStepKind
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {i j : data.FiltrationIndex}
    (source : MorseModelStage I f data i)
    (transition : data.SemanticTransition
      (data.filtrationLevelAt i) (data.filtrationLevelAt j)) : Type _ where
  | criticalFree
      (order : data.filtrationLevelAt i < data.filtrationLevelAt j)
      (interval : data.CriticalFreeInterval
        (data.filtrationLevelAt i) (data.filtrationLevelAt j))
      (transition_eq : transition = .criticalFree order interval) :
      MorseModelStepKind I f hf data source transition
  | crossing
      (c : data.CriticalValue)
      (lower_eq : data.filtrationLevelAt i = data.crossingLower c)
      (upper_eq : data.filtrationLevelAt j = data.crossingUpper c)
      (exactCriticalValue : ∀ x : M, IsCriticalPoint I f x →
        data.filtrationLevelAt i ≤ f x → f x ≤ data.filtrationLevelAt j → f x = c.1)
      (transition_eq : transition = .crossing c lower_eq upper_eq exactCriticalValue)
      (attachment : CrossingCellAttachment I f data c)
      (attachment_eq : attachment = crossingAttachment hf data c)
      (newLabelEquiv : CriticalFiber I f data c ≃
        {x // x ∈ addCriticalFiberLabels hf data c source.labels ∧ x ∉ source.labels})
      (labels_disjoint : Disjoint source.labels (criticalFiberLabels hf data c))
      (target_labels : (source.advance hf data transition).labels =
        addCriticalFiberLabels hf data c source.labels)
      (attachment_dimension : ∀ x : CriticalFiber I f data c,
        attachment.cellDimension x = morseIndex I f x.1)
      (new_label_dimension : ∀ x : CriticalFiber I f data c,
        (source.advance hf data transition).cellDimension (newLabelEquiv x).1 =
          morseIndex I f x.1) :
      MorseModelStepKind I f hf data source transition

noncomputable def MorseModelStage.stepKind
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {i j : data.FiltrationIndex}
    (source : MorseModelStage I f data i)
    (transition : data.SemanticTransition
      (data.filtrationLevelAt i) (data.filtrationLevelAt j)) :
    MorseModelStepKind I f hf data source transition := by
  cases transition with
  | criticalFree order interval =>
      exact .criticalFree order interval rfl
  | crossing c lower_eq upper_eq exactCriticalValue =>
      let attachment := crossingAttachment hf data c
      have hdisjoint := source.disjoint_criticalFiberLabels hf data c lower_eq
      let newLabelEquiv := criticalFiberNewLabelEquiv hf data c source.labels hdisjoint
      refine .crossing c lower_eq upper_eq exactCriticalValue rfl
        attachment rfl newLabelEquiv hdisjoint ?_ ?_ ?_
      · rfl
      · exact fun x => attachment.cellDimension_eq_morseIndex x
      · intro x
        exact source.cellDimension_eq (newLabelEquiv x).1

structure MorseModelStep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (edge : data.AdjacentIndex) where
  source : MorseModelStage I f data edge.left
  transition : data.SemanticTransition
    (data.filtrationLevelAt edge.left) (data.filtrationLevelAt edge.right)
  target : MorseModelStage I f data edge.right
  target_eq : target = source.advance hf data transition
  map : source.space ⟶ target.space
  map_eq : HEq map (source.stepMap hf data transition)
  comparison : ∀ x : source.space,
    target.equivalence (map x) =
      sublevelInclusion f (semanticTransition_order transition).le (source.equivalence x)
  isEmbedding : Topology.IsEmbedding map
  kind : MorseModelStepKind I f hf data source transition

noncomputable def MorseModelStep.ofSource
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (edge : data.AdjacentIndex)
    (source : MorseModelStage I f data edge.left)
    (transition : data.SemanticTransition
      (data.filtrationLevelAt edge.left) (data.filtrationLevelAt edge.right)) :
    MorseModelStep I f hf data edge where
  source := source
  transition := transition
  target := source.advance hf data transition
  target_eq := rfl
  map := source.stepMap hf data transition
  map_eq := HEq.rfl
  comparison := source.stepMap_comparison hf data transition
  isEmbedding := source.stepMap_isEmbedding hf data transition
  kind := source.stepKind hf data transition

@[simp]
theorem MorseModelStep.ofSource_criticalFree_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (edge : data.AdjacentIndex)
    (source : MorseModelStage I f data edge.left)
    (order : data.filtrationLevelAt edge.left < data.filtrationLevelAt edge.right)
    (interval : data.CriticalFreeInterval
      (data.filtrationLevelAt edge.left) (data.filtrationLevelAt edge.right)) :
    (MorseModelStep.ofSource hf data edge source (.criticalFree order interval)).map =
      𝟙 source.space :=
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem MorseModelStep.ofSource_crossing_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (edge : data.AdjacentIndex)
    (source : MorseModelStage I f data edge.left) (c : data.CriticalValue)
    (lower_eq : data.filtrationLevelAt edge.left = data.crossingLower c)
    (upper_eq : data.filtrationLevelAt edge.right = data.crossingUpper c)
    (exactCriticalValue : ∀ x : M, IsCriticalPoint I f x →
      data.filtrationLevelAt edge.left ≤ f x →
      f x ≤ data.filtrationLevelAt edge.right → f x = c.1) :
    (MorseModelStep.ofSource hf data edge source
      (.crossing c lower_eq upper_eq exactCriticalValue)).map =
      TopCat.ofHom (attachmentBaseCoprojection
        ((((source.crossingStageEquivalence c lower_eq).trans
          (crossingAttachment hf data c).lowerFlankEquivalence).invFun).comp
          (crossingAttachment hf data c).family.attachingMap)
        (crossingAttachment hf data c).family.boundaryToCells) :=
  rfl

noncomputable def MorseModelStep.pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge) : TopPair :=
  TopPair.of step.map step.isEmbedding

noncomputable def morseModelStageNat
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) :
    (n : ℕ) → (hn : n < 2 * data.values.card + 2) →
      MorseModelStage I f data ⟨n, hn⟩
  | 0, _ => lowerTerminalStage data
  | n + 1, hn =>
      MorseModelStage.advance hf data
        (morseModelStageNat hf data n (by omega))
        (data.semanticTransitionOfSuccLt n hn)

@[simp]
theorem MorseModelStage.advance_criticalFree_labels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {i j : data.FiltrationIndex}
    (stage : MorseModelStage I f data i)
    (order : data.filtrationLevelAt i < data.filtrationLevelAt j)
    (interval : data.CriticalFreeInterval
      (data.filtrationLevelAt i) (data.filtrationLevelAt j)) :
    (MorseModelStage.advance hf data stage (.criticalFree order interval)).labels =
      stage.labels :=
  rfl

@[simp]
theorem MorseModelStage.advance_crossing_labels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {i j : data.FiltrationIndex}
    (stage : MorseModelStage I f data i) (c : data.CriticalValue)
    (lower_eq : data.filtrationLevelAt i = data.crossingLower c)
    (upper_eq : data.filtrationLevelAt j = data.crossingUpper c)
    (exactCriticalValue : ∀ x : M, IsCriticalPoint I f x →
      data.filtrationLevelAt i ≤ f x → f x ≤ data.filtrationLevelAt j → f x = c.1) :
    (MorseModelStage.advance hf data stage
      (.crossing c lower_eq upper_eq exactCriticalValue)).labels =
        addCriticalFiberLabels hf data c stage.labels :=
  rfl

@[simp]
theorem morseModelStageNat_succ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (n : ℕ)
    (hn : n + 1 < 2 * data.values.card + 2) :
    morseModelStageNat hf data (n + 1) hn =
      MorseModelStage.advance hf data
        (morseModelStageNat hf data n (by omega))
        (data.semanticTransitionOfSuccLt n hn) :=
  rfl

noncomputable def morseModelStageAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (i : data.FiltrationIndex) :
    MorseModelStage I f data i :=
  morseModelStageNat hf data i.1 i.2

@[simp]
theorem morseModelStageAt_lowerTerminal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) :
    morseModelStageAt hf data data.lowerTerminalIndex = lowerTerminalStage data :=
  rfl

@[simp]
theorem morseModelStageAt_succ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (n : ℕ)
    (hn : n + 1 < 2 * data.values.card + 2) :
    morseModelStageAt hf data ⟨n + 1, hn⟩ =
      MorseModelStage.advance hf data
        (morseModelStageAt hf data ⟨n, by omega⟩)
        (data.semanticTransitionOfSuccLt n hn) :=
  rfl

@[simp]
theorem morseModelStageAt_label_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (i : data.FiltrationIndex)
    (x : CriticalPointLabel I f) :
    x ∈ (morseModelStageAt hf data i).labels ↔
      f x.1 ≤ data.filtrationLevelAt i :=
  (morseModelStageAt hf data i).label_mem_iff x

@[simp]
theorem morseModelStageAt_cellDimension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (i : data.FiltrationIndex)
    (x : CriticalPointLabel I f) :
    (morseModelStageAt hf data i).cellDimension x = morseIndex I f x.1 :=
  (morseModelStageAt hf data i).cellDimension_eq x

noncomputable def morseModelStepAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (edge : data.AdjacentIndex) :
    MorseModelStep I f hf data edge :=
  MorseModelStep.ofSource hf data edge
    (morseModelStageAt hf data edge.left) (data.semanticTransitionAt edge)

@[simp]
theorem morseModelStepAt_source
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (edge : data.AdjacentIndex) :
    (morseModelStepAt hf data edge).source =
      morseModelStageAt hf data edge.left :=
  rfl

@[simp]
theorem morseModelStepAt_transition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (edge : data.AdjacentIndex) :
    (morseModelStepAt hf data edge).transition = data.semanticTransitionAt edge :=
  rfl

@[simp]
theorem morseModelStepAt_target
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (edge : data.AdjacentIndex) :
    (morseModelStepAt hf data edge).target =
      morseModelStageAt hf data edge.right := by
  rcases edge with ⟨n, hn⟩
  change MorseModelStage.advance hf data
      (morseModelStageAt hf data ⟨n, by omega⟩)
      (data.semanticTransitionAt ⟨n, hn⟩) =
    morseModelStageAt hf data ⟨n + 1, by omega⟩
  rw [morseModelStageAt_succ]
  congr 1

def upperTerminalHomeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} (data : CriticalValueFiltration I f) :
    SublevelType f data.upperTerminal ≃ₜ M where
  toFun := Subtype.val
  invFun := fun x => ⟨x, (data.lt_upperTerminal x).le⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

structure MorseModelFiltration
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) where
  stage : ∀ i : data.FiltrationIndex, MorseModelStage I f data i
  step : ∀ edge : data.AdjacentIndex, MorseModelStep I f hf data edge
  step_source : ∀ edge, (step edge).source = stage edge.left
  step_target : ∀ edge, (step edge).target = stage edge.right
  terminal_labels : (stage data.upperTerminalIndex).labels = criticalPointLabels hf
  terminal_equivalence : (stage data.upperTerminalIndex).space ≃ₕ M

noncomputable def morseModelFiltration
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) :
    MorseModelFiltration I f hf data := by
  let terminalStage := morseModelStageAt hf data data.upperTerminalIndex
  let terminalSublevelEquiv : terminalStage.space ≃ₕ SublevelType f data.upperTerminal :=
    castSublevelHomotopyEquiv f
      data.filtrationLevelAt_upperTerminalIndex.symm terminalStage.equivalence
  refine {
    stage := morseModelStageAt hf data
    step := morseModelStepAt hf data
    step_source := morseModelStepAt_source hf data
    step_target := morseModelStepAt_target hf data
    terminal_labels := ?_
    terminal_equivalence := terminalSublevelEquiv.trans
      (upperTerminalHomeomorph data).toHomotopyEquiv
  }
  ext x
  rw [morseModelStageAt_label_mem]
  simp only [mem_criticalPointLabels]
  rw [data.filtrationLevelAt_upperTerminalIndex]
  exact iff_true_intro (data.lt_upperTerminal x.1).le

structure FiniteMorseModel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (f : M → ℝ) (hf : IsMorseFunction I f) (data : CriticalValueFiltration I f) where
  stage : MorseModelStage I f data data.upperTerminalIndex
  labels_eq : stage.labels = criticalPointLabels hf
  equivalence : stage.space ≃ₕ M

noncomputable def MorseModelFiltration.terminalModel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f}
    (model : MorseModelFiltration I f hf data) : FiniteMorseModel I f hf data where
  stage := model.stage data.upperTerminalIndex
  labels_eq := model.terminal_labels
  equivalence := model.terminal_equivalence

noncomputable def finiteMorseModel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) :
    FiniteMorseModel I f hf data :=
  (morseModelFiltration hf data).terminalModel

@[simp]
theorem finiteMorseModel_labels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) :
    (finiteMorseModel hf data).stage.labels = criticalPointLabels hf :=
  (finiteMorseModel hf data).labels_eq

@[simp]
theorem finiteMorseModel_cellDimension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (x : CriticalPointLabel I f) :
    (finiteMorseModel hf data).stage.cellDimension x = morseIndex I f x.1 :=
  (finiteMorseModel hf data).stage.cellDimension_eq x

structure MorseModelRealization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (hf : IsMorseFunction I f) where
  filtration : CriticalValueFiltration I f
  model : MorseModelFiltration I f hf filtration

noncomputable def morseModelRealization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f) :
    MorseModelRealization I f hf := by
  let data := Classical.choice (exists_criticalValueFiltration hf)
  exact ⟨data, morseModelFiltration hf data⟩

end MorseFiniteModel

end

end Submission
