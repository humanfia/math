-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/NormalSideParity.lean, DifferentialGeometry/Topology/Covering/BoolCocyclePullback.lean, DifferentialGeometry/Topology/Manifold/AmbientNormalOrientation.lean, DifferentialGeometry/Topology/ProjectiveSpace/SmoothNonembedding.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.SmoothTransverseSection
import Submission.DG.Topology.Covering.BoolCocycle
import Submission.DG.Topology.Manifold.PartialChartEmbedding
import Submission.DG.Topology.Manifold.AmbientSectionExtension
import Submission.DG.Topology.Manifold.TransverseFlow
import Submission.DG.Topology.ProjectiveSpace.AntipodalCylinderOrientation
import Submission.DG.Topology.ProjectiveSpace.CylinderQuotientSmoothModels
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Descent
import Submission.DG.Topology.Manifold.SmoothOrientationCompatible

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/NormalSideParity.lean ======
section


set_option autoImplicit false

open Filter Set Topology

noncomputable section

universe u v

namespace DifferentialGeometry.Topology

theorem continuousAt_realNormalSide {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt realNormalSide t := by
  apply (continuousAt_const (y := realNormalSide t)).congr_of_eventuallyEq
  rcases lt_or_gt_of_ne ht with ht | ht
  · filter_upwards [Iio_mem_nhds ht] with s hs
    rw [realNormalSide_eq_true_of_neg hs, realNormalSide_eq_true_of_neg ht]
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [realNormalSide_eq_false_of_pos hs, realNormalSide_eq_false_of_pos ht]

namespace OpenPartialHomeomorph

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  (e : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))
  (hzero : ∀ q ∈ e.source, (e q).2 = 0 ↔ q.2 = 0)

noncomputable def extendedNormalParity (q : e.source) : Bool :=
  if ht : q.val.2 = 0 then
    normalSideFlipAt e hzero ⟨q.val.1, by
      have heq : (q.val.1, (0 : ℝ)) = q.val := Prod.ext rfl ht.symm
      change (q.val.1, (0 : ℝ)) ∈ e.source
      rw [heq]
      exact q.property⟩
  else Bool.xor (realNormalSide q.val.2) (realNormalSide (e q.val).2)

theorem extendedNormalParity_of_ne_zero (q : e.source) (ht : q.val.2 ≠ 0) :
    extendedNormalParity e hzero q =
      Bool.xor (realNormalSide q.val.2) (realNormalSide (e q.val).2) := by
  simp only [extendedNormalParity, dite_eq_right ht]

theorem extendedNormalParity_zero (x : X) (hx : (x, 0) ∈ e.source) :
    extendedNormalParity e hzero ⟨(x, 0), hx⟩ =
      normalSideFlipAt e hzero ⟨x, hx⟩ := by
  simp [extendedNormalParity]

private theorem continuousAt_extendedNormalParity_zero (x : X) (hx : (x, 0) ∈ e.source) :
    ContinuousAt (extendedNormalParity e hzero) ⟨(x, 0), hx⟩ := by
  let flip := normalSideFlipAt e hzero ⟨x, hx⟩
  have hflip := hasNormalSideFlipAt_normalSideFlipAt e hzero ⟨x, hx⟩
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hflip
  have hnear : ∀ᶠ q : e.source in 𝓝 ⟨(x, 0), hx⟩, q.val ∈ U :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hxU)
  have heq : extendedNormalParity e hzero =ᶠ[𝓝 (⟨(x, 0), hx⟩ : e.source)]
      fun _ => flip := by
    filter_upwards [hnear] with q hqU
    by_cases ht : q.val.2 = 0
    · have hqeq : (q.val.1, (0 : ℝ)) = q.val := Prod.ext rfl ht.symm
      have hqsource : (q.val.1, (0 : ℝ)) ∈ e.source := by rw [hqeq]; exact q.property
      have hqUzero : (q.val.1, (0 : ℝ)) ∈ U := by rw [hqeq]; exact hqU
      have hcandidate : HasNormalSideFlipAt e q.val.1 flip := by
        apply mem_of_superset (hUopen.mem_nhds hqUzero)
        intro p hp
        exact hUsub hp
      have hcanonical := hasNormalSideFlipAt_normalSideFlipAt e hzero
        ⟨q.val.1, hqsource⟩
      have hparity := (existsUnique_hasNormalSideFlipAt e hqsource hzero).unique
        hcanonical hcandidate
      have hqsub : q = ⟨(q.val.1, 0), hqsource⟩ := Subtype.ext hqeq.symm
      rw [hqsub, extendedNormalParity_zero]
      exact hparity
    · rw [extendedNormalParity_of_ne_zero e hzero q ht]
      have hside := (hUsub hqU ht).2
      rw [hside, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  exact continuousAt_const.congr_of_eventuallyEq heq

theorem continuous_extendedNormalParity : Continuous (extendedNormalParity e hzero) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases ht : q.val.2 = 0
  · have hqeq : (q.val.1, (0 : ℝ)) = q.val := Prod.ext rfl ht.symm
    have hqsource : (q.val.1, (0 : ℝ)) ∈ e.source := by rw [hqeq]; exact q.property
    have hqsub : q = ⟨(q.val.1, 0), hqsource⟩ := Subtype.ext hqeq.symm
    rw [hqsub]
    exact continuousAt_extendedNormalParity_zero e hzero q.val.1 hqsource
  · have hout : (e q.val).2 ≠ 0 := fun hz => ht ((hzero q.val q.property).mp hz)
    have hfirst : ContinuousAt (fun p : e.source => realNormalSide p.val.2) q :=
      (continuousAt_realNormalSide ht).comp
        (f := fun p : e.source => p.val.2)
        (continuous_snd.comp continuous_subtype_val).continuousAt
    have hsecond : ContinuousAt (fun p : e.source => realNormalSide (e p.val).2) q :=
      (continuousAt_realNormalSide hout).comp
        (f := fun p : e.source => (e p.val).2)
        (((e.continuousAt q.property).comp continuous_subtype_val.continuousAt).snd)
    have hxor : Continuous (fun p : Bool × Bool => Bool.xor p.1 p.2) :=
      continuous_of_discreteTopology
    have hbase := hxor.continuousAt.comp (hfirst.prodMk hsecond)
    apply hbase.congr_of_eventuallyEq
    have hnear : ∀ᶠ p : e.source in 𝓝 q, p.val.2 ≠ 0 :=
      (continuous_snd.comp continuous_subtype_val).continuousAt.eventually_ne ht
    filter_upwards [hnear] with p hp
    exact extendedNormalParity_of_ne_zero e hzero p hp

end OpenPartialHomeomorph

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/NormalSideParity.lean ======

-- ====== begin DifferentialGeometry/Topology/Covering/BoolCocyclePullback.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry.Topology.BoolCocycle

variable {ι κ B A : Type*} [TopologicalSpace B] [TopologicalSpace A]
  {C : BoolCocycle ι B} {D : BoolCocycle κ A}

def Coorientation.pullback (O : D.Coorientation)
    (f : B → A) (hf : Continuous f) (indexMap : ι → κ)
    (hbase : ∀ i x, x ∈ C.baseSet i → f x ∈ D.baseSet (indexMap i))
    (hparity : ∀ i j x, x ∈ C.baseSet i ∩ C.baseSet j →
      D.parity (indexMap i) (indexMap j) (f x) = C.parity i j x) :
    C.Coorientation where
  coord i :=
    ⟨fun x => O.coord (indexMap i) ⟨f x.1, hbase i x.1 x.2⟩,
      (O.coord (indexMap i)).continuous.comp
        ((hf.comp continuous_subtype_val).subtype_mk _)⟩
  coord_change := by
    intro i j x hxi hxj
    change O.coord (indexMap j) ⟨f x, hbase j x hxj⟩ =
      Bool.xor (O.coord (indexMap i) ⟨f x, hbase i x hxi⟩) (C.parity i j x)
    simpa only [hparity i j x ⟨hxi, hxj⟩] using
      O.coord_change (indexMap i) (indexMap j) (f x)
        (hbase i x hxi) (hbase j x hxj)

theorem nonempty_coorientation_of_simplyConnected_pullback
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : B → A) (hf : Continuous f) (indexMap : ι → κ)
    (hbase : ∀ i x, x ∈ C.baseSet i → f x ∈ D.baseSet (indexMap i))
    (hparity : ∀ i j x, x ∈ C.baseSet i ∩ C.baseSet j →
      D.parity (indexMap i) (indexMap j) (f x) = C.parity i j x)
    : Nonempty C.Coorientation := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨O⟩ := D.nonempty_coorientation a₀ false
  exact ⟨O.pullback f hf indexMap hbase hparity⟩

end DifferentialGeometry.Topology.BoolCocycle
end
-- ====== end DifferentialGeometry/Topology/Covering/BoolCocyclePullback.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/AmbientNormalOrientation.lean ======
section


set_option autoImplicit false

open Filter Set Topology

noncomputable section

universe u v

namespace DifferentialGeometry.Topology.EmbeddingRealNormalAtlas

variable {B : Type u} {A : Type v} [TopologicalSpace B] [TopologicalSpace A]
  {f : B → A} (C : EmbeddingRealNormalAtlas f)

private def ambientBaseSet : Option B → Set A
  | none => (Set.range f)ᶜ
  | some i => C.chart i '' ((C.chart i).source ∩ (C.baseSet i ×ˢ Set.univ))

private def ambientSide : Option B → A → Bool
  | none, _ => false
  | some i, a => realNormalSide ((C.chart i).symm a).2

private def ambientParity (i j : Option B) (a : A) : Bool := by
  classical
  exact if ha : a ∈ Set.range f then
    match i, j with
    | some i, some j => C.transitionParity i j (Classical.choose ha)
    | _, _ => false
  else Bool.xor (C.ambientSide i a) (C.ambientSide j a)

private theorem apply_mem_ambientBaseSet_some {i x : B} (hx : x ∈ C.baseSet i) :
    f x ∈ C.ambientBaseSet (some i) := by
  exact ⟨(x, 0), ⟨C.zero_mem_source i hx, hx, Set.mem_univ 0⟩, C.apply_zero i hx⟩

private theorem mem_ambientBaseSet_some_iff {i : B} {a : A} :
    a ∈ C.ambientBaseSet (some i) ↔
      a ∈ (C.chart i).target ∧ ((C.chart i).symm a).1 ∈ C.baseSet i := by
  constructor
  · rintro ⟨q, ⟨hq, hbase⟩, rfl⟩
    refine ⟨(C.chart i).map_source hq, ?_⟩
    rw [(C.chart i).left_inv hq]
    exact hbase.1
  · rintro ⟨ha, hbase⟩
    exact ⟨(C.chart i).symm a,
      ⟨(C.chart i).map_target ha, hbase, Set.mem_univ _⟩,
      (C.chart i).right_inv ha⟩

private theorem symm_apply_f_of_mem_ambientBaseSet_some
    (hf : Function.Injective f) {i x : B}
    (hx : f x ∈ C.ambientBaseSet (some i)) :
    x ∈ C.baseSet i ∧ (C.chart i).symm (f x) = (x, 0) := by
  rcases hx with ⟨q, ⟨hq, hbase⟩, hqfx⟩
  have hqzero : q.2 = 0 :=
    (C.range_iff_zero i q hq).mp ⟨x, hqfx.symm⟩
  have hqprod : q = (q.1, 0) := Prod.ext rfl hqzero
  have hqfirst : q.1 = x := by
    apply hf
    rw [← C.apply_zero i hbase.1, ← hqprod]
    exact hqfx
  constructor
  · simpa only [hqfirst] using hbase.1
  · rw [← hqfx, (C.chart i).left_inv hq, hqprod, hqfirst]

private theorem apply_mem_ambientBaseSet_some_iff
    (hf : Function.Injective f) {i x : B} :
    f x ∈ C.ambientBaseSet (some i) ↔ x ∈ C.baseSet i := by
  exact ⟨fun hx ↦ (C.symm_apply_f_of_mem_ambientBaseSet_some hf hx).1,
    C.apply_mem_ambientBaseSet_some⟩

private theorem ambientParity_apply_some
    (hf : Function.Injective f) (i j x : B) :
    C.ambientParity (some i) (some j) (f x) = C.transitionParity i j x := by
  have hx : f x ∈ Set.range f := ⟨x, rfl⟩
  have hchoose : Classical.choose hx = x := hf (Classical.choose_spec hx)
  simp only [ambientParity, dite_eq_left hx, hchoose]

private theorem ambientParity_of_not_mem_range
    (i j : Option B) {a : A} (ha : a ∉ Set.range f) :
    C.ambientParity i j a = Bool.xor (C.ambientSide i a) (C.ambientSide j a) := by
  simp only [ambientParity, dite_eq_right ha]

private theorem ambientParity_self
    (hf : Function.Injective f) (i : Option B) (a : A)
    (ha : a ∈ C.ambientBaseSet i) :
    C.ambientParity i i a = false := by
  by_cases hfrange : a ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hfrange
    cases i with
    | none => exact False.elim (ha ⟨x, rfl⟩)
    | some i =>
      rw [C.ambientParity_apply_some hf]
      exact C.transitionParity_self i
        ((C.apply_mem_ambientBaseSet_some_iff hf).mp ha)
  · rw [C.ambientParity_of_not_mem_range i i hfrange]
    exact Bool.xor_self _

private theorem ambientParity_comp
    (hf : Function.Injective f) (i j k : Option B) (a : A)
    (ha : a ∈ C.ambientBaseSet i ∩ C.ambientBaseSet j ∩ C.ambientBaseSet k) :
    Bool.xor (C.ambientParity i j a) (C.ambientParity j k a) =
      C.ambientParity i k a := by
  by_cases hfrange : a ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hfrange
    cases i with
    | none => exact False.elim (ha.1.1 ⟨x, rfl⟩)
    | some i =>
      cases j with
      | none => exact False.elim (ha.1.2 ⟨x, rfl⟩)
      | some j =>
        cases k with
        | none => exact False.elim (ha.2 ⟨x, rfl⟩)
        | some k =>
          rw [C.ambientParity_apply_some hf, C.ambientParity_apply_some hf,
            C.ambientParity_apply_some hf]
          exact C.transitionParity_comp i j k
            ⟨⟨(C.apply_mem_ambientBaseSet_some_iff hf).mp ha.1.1,
              (C.apply_mem_ambientBaseSet_some_iff hf).mp ha.1.2⟩,
              (C.apply_mem_ambientBaseSet_some_iff hf).mp ha.2⟩
  · rw [C.ambientParity_of_not_mem_range i j hfrange,
      C.ambientParity_of_not_mem_range j k hfrange,
      C.ambientParity_of_not_mem_range i k hfrange]
    cases C.ambientSide i a <;> cases C.ambientSide j a <;>
      cases C.ambientSide k a <;> rfl


private theorem isOpen_ambientBaseSet (hclosed : IsClosed (range f)) (i : Option B) :
    IsOpen (C.ambientBaseSet i) := by
  cases i with
  | none => exact hclosed.isOpen_compl
  | some i =>
    exact (C.chart i).isOpen_image_source_inter
      ((C.isOpen_baseSet i).prod isOpen_univ)

private theorem ambientBaseSet_cover (a : A) : ∃ i, a ∈ C.ambientBaseSet i := by
  by_cases ha : a ∈ range f
  · obtain ⟨x, rfl⟩ := ha
    exact ⟨some x, C.apply_mem_ambientBaseSet_some (C.mem_baseSet_self x)⟩
  · exact ⟨none, ha⟩

private theorem continuousOn_ambientSide_compl (i : Option B) :
    ContinuousOn (C.ambientSide i) (C.ambientBaseSet i ∩ (range f)ᶜ) := by
  cases i with
  | none => exact continuousOn_const
  | some i =>
    intro a ha
    have ht : a ∈ (C.chart i).target :=
      ((C.mem_ambientBaseSet_some_iff).mp ha.1).1
    have hn : ((C.chart i).symm a).2 ≠ 0 := by
      intro hzero
      apply ha.2
      have hr := (C.range_iff_zero i _ ((C.chart i).map_target ht)).mpr hzero
      rwa [(C.chart i).right_inv ht] at hr
    exact ((continuousAt_realNormalSide hn).comp
      (f := fun a => ((C.chart i).symm a).2)
      ((C.chart i).symm.continuousAt ht).snd).continuousWithinAt

private def ambientTransitionPoint (i j : B)
    (a : (C.ambientBaseSet (some i) ∩ C.ambientBaseSet (some j) : Set A)) :
    (C.transition i j).source :=
  ⟨(C.chart i).symm a, by
    have hi := (C.mem_ambientBaseSet_some_iff).mp a.property.1
    have hj := (C.mem_ambientBaseSet_some_iff).mp a.property.2
    change (C.chart i).symm a ∈ (C.chart i).source ∧
      C.chart i ((C.chart i).symm a) ∈ (C.chart j).target
    exact ⟨(C.chart i).map_target hi.1, by rw [(C.chart i).right_inv hi.1]; exact hj.1⟩⟩

private theorem continuous_ambientTransitionPoint (i j : B) :
    Continuous (C.ambientTransitionPoint i j) := by
  apply Continuous.subtype_mk
  exact (C.chart i).symm.continuousOn.comp_continuous continuous_subtype_val
    (fun a ↦ ((C.mem_ambientBaseSet_some_iff).mp a.property.1).1)

private theorem extendedNormalParity_ambientTransitionPoint
    (hf : Function.Injective f) (i j : B)
    (a : (C.ambientBaseSet (some i) ∩ C.ambientBaseSet (some j) : Set A)) :
    OpenPartialHomeomorph.extendedNormalParity (C.transition i j)
        (C.transition_zeroLocus_iff_zero i j) (C.ambientTransitionPoint i j a) =
      C.ambientParity (some i) (some j) a := by
  rcases a with ⟨a, ha⟩
  by_cases hfrange : a ∈ range f
  · obtain ⟨x, rfl⟩ := hfrange
    have hi := C.symm_apply_f_of_mem_ambientBaseSet_some hf ha.1
    have hj := C.symm_apply_f_of_mem_ambientBaseSet_some hf ha.2
    rw [C.ambientParity_apply_some hf,
      C.transitionParity_eq_normalSideFlipAt ⟨hi.1, hj.1⟩]
    have hpoint : C.ambientTransitionPoint i j ⟨f x, ha⟩ =
        ⟨(x, 0), C.zero_mem_transition_source hi.1 hj.1⟩ :=
      Subtype.ext hi.2
    rw [hpoint, OpenPartialHomeomorph.extendedNormalParity_zero]
    rfl
  · have hi := (C.mem_ambientBaseSet_some_iff).mp ha.1
    have hn : ((C.chart i).symm a).2 ≠ 0 := by
      intro hzero
      apply hfrange
      have hr := (C.range_iff_zero i _ ((C.chart i).map_target hi.1)).mpr hzero
      rwa [(C.chart i).right_inv hi.1] at hr
    rw [OpenPartialHomeomorph.extendedNormalParity_of_ne_zero _ _ _ hn,
      C.ambientParity_of_not_mem_range (some i) (some j) hfrange]
    change Bool.xor (realNormalSide ((C.chart i).symm a).2)
        (realNormalSide ((C.chart j).symm (C.chart i ((C.chart i).symm a))).2) =
      Bool.xor (realNormalSide ((C.chart i).symm a).2)
        (realNormalSide ((C.chart j).symm a).2)
    rw [(C.chart i).right_inv hi.1]

private theorem continuousOn_ambientParity
    (hf : Function.Injective f) (i j : Option B) :
    ContinuousOn (C.ambientParity i j) (C.ambientBaseSet i ∩ C.ambientBaseSet j) := by
  cases i with
  | none =>
    have hj : ContinuousOn (C.ambientSide j)
        (C.ambientBaseSet none ∩ C.ambientBaseSet j) :=
      (C.continuousOn_ambientSide_compl j).mono (fun _ ha ↦ ⟨ha.2, ha.1⟩)
    apply hj.congr
    intro a ha
    rw [C.ambientParity_of_not_mem_range none j ha.1]
    exact Bool.false_xor _
  | some i =>
    cases j with
    | none =>
      apply (C.continuousOn_ambientSide_compl (some i)).congr
      intro a ha
      rw [C.ambientParity_of_not_mem_range (some i) none ha.2]
      exact Bool.xor_false _
    | some j =>
      rw [continuousOn_iff_continuous_domRestrict]
      apply ((OpenPartialHomeomorph.continuous_extendedNormalParity
        (C.transition i j) (C.transition_zeroLocus_iff_zero i j)).comp
        (C.continuous_ambientTransitionPoint i j)).congr
      intro a
      exact C.extendedNormalParity_ambientTransitionPoint hf i j a

def ambientBoolCocycle (hf : Function.Injective f) (hclosed : IsClosed (range f)) :
    BoolCocycle (Option B) A where
  baseSet := C.ambientBaseSet
  isOpen_baseSet := C.isOpen_ambientBaseSet hclosed
  indexAt a := Classical.choose (C.ambientBaseSet_cover a)
  mem_baseSet_at a := Classical.choose_spec (C.ambientBaseSet_cover a)
  parity := C.ambientParity
  parity_self := C.ambientParity_self hf
  continuousOn_parity := C.continuousOn_ambientParity hf
  parity_comp := C.ambientParity_comp hf

theorem ambientBoolCocycle_parity_apply_some
    (hf : Function.Injective f) (hclosed : IsClosed (range f)) (i j x : B) :
    (C.ambientBoolCocycle hf hclosed).parity (some i) (some j) (f x) =
      C.transitionParity i j x :=
  C.ambientParity_apply_some hf i j x

theorem preimage_ambientBoolCocycle_baseSet_some
    (hf : Function.Injective f) (hclosed : IsClosed (range f)) (i : B) :
    f ⁻¹' (C.ambientBoolCocycle hf hclosed).baseSet (some i) = C.baseSet i := by
  ext x
  exact C.apply_mem_ambientBaseSet_some_iff hf

theorem nonempty_coorientation_of_simplyConnected_ambient
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hf : _root_.Topology.IsEmbedding f) (hclosed : IsClosed (range f)) :
    Nonempty C.toBoolCocycle.Coorientation := by
  let D := C.ambientBoolCocycle hf.injective hclosed
  exact BoolCocycle.nonempty_coorientation_of_simplyConnected_pullback
    (C := C.toBoolCocycle) (D := D) f hf.continuous some
    (fun _ _ hx ↦ C.apply_mem_ambientBaseSet_some hx)
    (fun i j x _ ↦ C.ambientParity_apply_some hf.injective i j x)

end DifferentialGeometry.Topology.EmbeddingRealNormalAtlas
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/AmbientNormalOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/ProjectiveSpace/SmoothNonembedding.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open _root_.Manifold
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

local notation "S" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

private theorem not_cooriented_projective_embedding
    (f : SphereAntipodalQuotient → ThreeSpace)
    (C : CoorientedSmoothEmbeddingRealNormalAtlas (𝓡 2) ThreeModel ∞ f)
    (hf : Function.Injective f) : False := by
  obtain ⟨V, hsupp, _, htrans⟩ := C.exists_compactlySupported_transverseField hf
  let v : ∀ a : ThreeSpace, TangentSpace ThreeModel a := V
  have hv : ContMDiff ThreeModel ThreeModel.tangent ∞
      (fun a => (⟨a, v a⟩ : TangentBundle ThreeModel ThreeSpace)) := V.contMDiff
  let hc := exists_globalIntegralCurve_of_compactSupport v hv hsupp
  let F : SphereAntipodalQuotient × ℝ → ThreeSpace :=
    fun p => curveAt v hc (f p.1) p.2
  let q : S × ℝ → ThreeSpace := F ∘ SphereAntipodalQuotient.productProjection
  have hproj : IsLocalDiffeomorph CI CI ∞ SphereAntipodalQuotient.productProjection :=
    isLocalDiffeomorph_prod_real SphereAntipodalQuotient.proj
      SphereAntipodalQuotient.isLocalDiffeomorph_proj
  have hF (x : SphereAntipodalQuotient) :
      IsLocalDiffeomorphAt CI ThreeModel ∞ F (x, 0) :=
    C.toSmoothEmbeddingRealNormalAtlas.isLocalDiffeomorphAt_flowMap
      (by simp [ThreeSpace]) v hv hsupp x (htrans x)
  have hq (y : S) : IsLocalDiffeomorphAt CI ThreeModel ∞ q (y, 0) :=
    IsLocalDiffeomorphAt.comp (P := ThreeSpace) ThreeModel (hproj (y, 0))
      (hF (SphereAntipodalQuotient.proj y))
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp
  let os : DifferentialGeometry.Topology.Manifold.SmoothOrientation ThreeModel ThreeSpace :=
    DifferentialGeometry.Topology.Manifold.euclideanSmoothOrientation ThreeSpace
      (Orientation.reindex ℝ ThreeSpace (finCongr hdim).symm
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation))
  obtain ⟨om, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      ThreeModel os
  let om3 : DifferentialGeometry.ManifoldOrientation ThreeModel ThreeSpace 3 :=
    cast (congrArg
      (fun n => DifferentialGeometry.ManifoldOrientation ThreeModel ThreeSpace n) hdim) om
  let o : TangentOrientationSection ThreeSpace :=
    { orientation := om3.orientation
      locally_constant := om3.locally_constant }
  apply not_antipodal_product_localDiffeomorphAt_zero o q hq
  intro p
  apply congrArg F
  exact (SphereAntipodalQuotient.productProjection_eq_iff p (-p.1, p.2)).mpr
    (Or.inr rfl) |>.symm

theorem SphereAntipodalQuotient.not_isSmoothEmbedding_euclideanThree
    (f : SphereAntipodalQuotient → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f := by
  intro hf
  let C := smoothEmbeddingRealNormalAtlasOfIsImmersionOfComplement hf.isEmbedding
    (isImmersionOfComplement_real_of_isSmoothEmbedding_finrank_succ hf (by simp))
  obtain ⟨O⟩ := C.toEmbeddingRealNormalAtlas.nonempty_coorientation_of_simplyConnected_ambient
    hf.isEmbedding (isCompact_range hf.contMDiff.continuous).isClosed
  exact not_cooriented_projective_embedding f (C.coorientedAtlas O) hf.isEmbedding.injective

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

theorem SphereAntipodalQuotient.not_range_subset_partialDiffeomorph_target
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (e : SphereAntipodalQuotient → M)
    (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (chart : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M ∞) :
    ¬ range e ⊆ chart.target := by
  intro hsub
  exact SphereAntipodalQuotient.not_isSmoothEmbedding_euclideanThree (chart.symm ∘ e)
    (DifferentialGeometry.Topology.isSmoothEmbedding_comp_partialDiffeomorph
      chart.symm he hsub)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

end
end
-- ====== end DifferentialGeometry/Topology/ProjectiveSpace/SmoothNonembedding.lean ======
