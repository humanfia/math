-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/SameDimension.lean, DifferentialGeometry/Topology/SphereSeparation/Bicollar.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarOrder.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.ImmersionRange
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Topology.SphereSeparation.LocalSides
import Submission.DG.Topology.SphereSeparation.StandardSphere
import Mathlib.Topology.Connected.Clopen

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SameDimension.lean ======
section


namespace DifferentialGeometry.Topology.SphereSeparation.Manifold

alias isOpen_range_of_isImmersionOfComplement_punit :=
  _root_.Manifold.isOpen_range_of_isImmersionOfComplement_punit

alias isOpen_range_of_isImmersion := _root_.Manifold.isOpen_range_of_isImmersion

alias isOpen_range_of_isSmoothEmbedding := _root_.Manifold.isOpen_range_of_isSmoothEmbedding

end DifferentialGeometry.Topology.SphereSeparation.Manifold
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SameDimension.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/Bicollar.lean ======
section


set_option autoImplicit false

open Function Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

def AxialInterval (a : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-a) a, isOpen_Ioo⟩


def axialZero {a : ℝ} (ha : 0 < a) : AxialInterval a :=
  ⟨0, neg_lt_zero.mpr ha, ha⟩


def negativeHalfDomain {a : ℝ} (ha : 0 < a) :
    Set (SphereTwo × AxialInterval a) :=
  Set.univ ×ˢ Iio (axialZero ha)


def zeroSliceDomain {a : ℝ} (ha : 0 < a) :
    Set (SphereTwo × AxialInterval a) :=
  Set.univ ×ˢ {axialZero ha}


def positiveHalfDomain {a : ℝ} (ha : 0 < a) :
    Set (SphereTwo × AxialInterval a) :=
  Set.univ ×ˢ Ioi (axialZero ha)


def negativeHalfImage {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (ha : 0 < a) : Set N :=
  Φ '' negativeHalfDomain ha


def zeroSliceImage {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (ha : 0 < a) : Set N :=
  Φ '' zeroSliceDomain ha


def positiveHalfImage {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (ha : 0 < a) : Set N :=
  Φ '' positiveHalfDomain ha

theorem isOpen_negativeHalfImage_of_isOpenEmbedding
    {N : Type*} [TopologicalSpace N] {a : ℝ}
    (ha : 0 < a) (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Topology.IsOpenEmbedding Φ) :
    IsOpen (negativeHalfImage Φ ha) :=
  hΦ.isOpenMap _ (isOpen_univ.prod isOpen_Iio)

theorem isOpen_positiveHalfImage_of_isOpenEmbedding
    {N : Type*} [TopologicalSpace N] {a : ℝ}
    (ha : 0 < a) (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Topology.IsOpenEmbedding Φ) :
    IsOpen (positiveHalfImage Φ ha) :=
  hΦ.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)

private theorem negativeAxis_connected {a : ℝ} (ha : 0 < a) :
    IsConnected (Iio (axialZero ha) : Set (AxialInterval a)) := by
  have hI : IsConnected (Ioo (-a) 0) := isConnected_Ioo (neg_lt_zero.mpr ha)
  let _ : ConnectedSpace (Ioo (-a) 0) := Subtype.connectedSpace hI
  let f : Ioo (-a) 0 → AxialInterval a := fun r =>
    ⟨r.1, r.2.1, lt_trans r.2.2 ha⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = Iio (axialZero ha) := by
    ext r
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2.2
    · intro hr
      exact ⟨⟨r.1, r.2.1, hr⟩, Subtype.ext rfl⟩
  rw [← hrange]
  exact isConnected_range hf

private theorem positiveAxis_connected {a : ℝ} (ha : 0 < a) :
    IsConnected (Ioi (axialZero ha) : Set (AxialInterval a)) := by
  have hI : IsConnected (Ioo 0 a) := isConnected_Ioo ha
  let _ : ConnectedSpace (Ioo 0 a) := Subtype.connectedSpace hI
  let f : Ioo 0 a → AxialInterval a := fun r =>
    ⟨r.1, lt_trans (neg_lt_zero.mpr ha) r.2.1, r.2.2⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = Ioi (axialZero ha) := by
    ext r
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2.1
    · intro hr
      exact ⟨⟨r.1, hr, r.2.2⟩, Subtype.ext rfl⟩
  rw [← hrange]
  exact isConnected_range hf

theorem isConnected_negativeHalfImage
    {N : Type*} [TopologicalSpace N] {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N) (hΦ : Continuous Φ) :
    IsConnected (negativeHalfImage Φ ha) := by
  exact (isConnected_sphereTwo.prod (negativeAxis_connected ha)).image Φ
    hΦ.continuousOn

theorem isConnected_positiveHalfImage
    {N : Type*} [TopologicalSpace N] {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N) (hΦ : Continuous Φ) :
    IsConnected (positiveHalfImage Φ ha) := by
  exact (isConnected_sphereTwo.prod (positiveAxis_connected ha)).image Φ
    hΦ.continuousOn

theorem bicollar_halves_opposite
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    {a : ℝ} (ha : 0 < a) (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (d : SphereSides (zeroSliceImage Φ ha)) :
    Xor
      (negativeHalfImage Φ ha ⊆ d.compactSide ∧
        positiveHalfImage Φ ha ⊆ d.endSide)
      (negativeHalfImage Φ ha ⊆ d.endSide ∧
        positiveHalfImage Φ ha ⊆ d.compactSide) := by
  have hΦcont : Continuous Φ := hΦ.contMDiff.continuous
  have hneg : IsConnected (negativeHalfImage Φ ha) :=
    isConnected_negativeHalfImage ha Φ hΦcont
  have hpos : IsConnected (positiveHalfImage Φ ha) :=
    isConnected_positiveHalfImage ha Φ hΦcont
  have hnegCompl : negativeHalfImage Φ ha ⊆ (zeroSliceImage Φ ha)ᶜ := by
    intro y hyneg hyzero
    rcases hyneg with ⟨p, hp, rfl⟩
    rcases hyzero with ⟨q, hq, hqp⟩
    have hpq : q = p := hΦ.isEmbedding.injective hqp
    have hqzero : q.2 = axialZero ha := hq.2
    have hpneg : p.2 < axialZero ha := hp.2
    rw [← hpq, hqzero] at hpneg
    exact (lt_irrefl _ hpneg)
  have hposCompl : positiveHalfImage Φ ha ⊆ (zeroSliceImage Φ ha)ᶜ := by
    intro y hypos hyzero
    rcases hypos with ⟨p, hp, rfl⟩
    rcases hyzero with ⟨q, hq, hqp⟩
    have hpq : q = p := hΦ.isEmbedding.injective hqp
    have hqzero : q.2 = axialZero ha := hq.2
    have hppos : axialZero ha < p.2 := hp.2
    rw [← hpq, hqzero] at hppos
    exact (lt_irrefl _ hppos)
  have hopen : IsOpen (Set.range Φ) := by
    have hrank :
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
          Module.finrank ℝ EuclideanThree := by
      norm_num [Module.finrank_prod, Module.finrank_fin_fun, EuclideanThree]
    exact Manifold.isOpen_range_of_isSmoothEmbedding
      (I := ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ)))
      (J := 𝓘(ℝ, EuclideanThree)) hrank hΦ
  have hzeroNonempty : (zeroSliceImage Φ ha).Nonempty := by
    obtain ⟨p, hp⟩ := isConnected_sphereTwo.nonempty
    exact ⟨Φ (p, axialZero ha), ⟨(p, axialZero ha), ⟨hp, rfl⟩, rfl⟩⟩
  have hzeroRange : zeroSliceImage Φ ha ⊆ Set.range Φ := by
    rintro y ⟨p, -, rfl⟩
    exact ⟨p, rfl⟩
  have hrangeDecomp :
      Set.range Φ ⊆
        (negativeHalfImage Φ ha ∪ zeroSliceImage Φ ha) ∪ positiveHalfImage Φ ha := by
    rintro y ⟨p, rfl⟩
    rcases lt_trichotomy p.2 (axialZero ha) with hp | hp | hp
    · exact Or.inl (Or.inl ⟨p, ⟨Set.mem_univ _, hp⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨p, ⟨Set.mem_univ _, hp⟩, rfl⟩)
    · exact Or.inr ⟨p, ⟨Set.mem_univ _, hp⟩, rfl⟩
  exact d.neighborhood_halves_opposite hzeroNonempty hneg hpos
    hnegCompl hposCompl hopen hzeroRange hrangeDecomp

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/Bicollar.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarOrder.lean ======
section


set_option autoImplicit false

open Function Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation


def sliceDomain {a : ℝ} (c : AxialInterval a) :
    Set (SphereTwo × AxialInterval a) :=
  Set.univ ×ˢ {c}


def sliceImage {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (c : AxialInterval a) : Set N :=
  Φ '' sliceDomain c


def lowerHalfDomain {a : ℝ} (c : AxialInterval a) :
    Set (SphereTwo × AxialInterval a) :=
  Set.univ ×ˢ Iio c


def lowerHalfImage {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (c : AxialInterval a) : Set N :=
  Φ '' lowerHalfDomain c


def upperHalfDomain {a : ℝ} (c : AxialInterval a) :
    Set (SphereTwo × AxialInterval a) :=
  Set.univ ×ˢ Ioi c


def upperHalfImage {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (c : AxialInterval a) : Set N :=
  Φ '' upperHalfDomain c


def axialReflection (a : ℝ) : AxialInterval a ≃ₜ AxialInterval a where
  toEquiv :=
    { toFun := fun r => ⟨-r.1, by
        constructor
        · simpa using neg_lt_neg r.2.2
        · simpa using neg_lt_neg r.2.1⟩
      invFun := fun r => ⟨-r.1, by
        constructor
        · simpa using neg_lt_neg r.2.2
        · simpa using neg_lt_neg r.2.1⟩
      left_inv := by intro r; exact Subtype.ext (neg_neg r.1)
      right_inv := by intro r; exact Subtype.ext (neg_neg r.1) }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop


def reverseAxialSource (a : ℝ) :
    SphereTwo × AxialInterval a ≃ₜ SphereTwo × AxialInterval a :=
  Homeomorph.prodCongr (Homeomorph.refl SphereTwo) (axialReflection a)

theorem reverseAxialSource_image_lowerHalfDomain {a : ℝ}
    (c : AxialInterval a) :
    reverseAxialSource a '' lowerHalfDomain c =
      upperHalfDomain (axialReflection a c) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨Set.mem_univ _, by
      change -(c : ℝ) < -(q.2 : ℝ)
      exact neg_lt_neg hq.2⟩
  · intro hp
    refine ⟨reverseAxialSource a p, ?_, ?_⟩
    · exact ⟨Set.mem_univ _, by
        have hp' : -(c : ℝ) < (p.2 : ℝ) := hp.2
        change -(p.2 : ℝ) < (c : ℝ)
        linarith⟩
    · apply Prod.ext
      · rfl
      · exact Subtype.ext (neg_neg p.2.1)


theorem reverseAxialSource_image_upperHalfDomain {a : ℝ}
    (c : AxialInterval a) :
    reverseAxialSource a '' upperHalfDomain c =
      lowerHalfDomain (axialReflection a c) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨Set.mem_univ _, by
      change -(q.2 : ℝ) < -(c : ℝ)
      exact neg_lt_neg hq.2⟩
  · intro hp
    refine ⟨reverseAxialSource a p, ?_, ?_⟩
    · exact ⟨Set.mem_univ _, by
        have hp' : (p.2 : ℝ) < -(c : ℝ) := hp.2
        change (c : ℝ) < -(p.2 : ℝ)
        linarith⟩
    · apply Prod.ext
      · rfl
      · exact Subtype.ext (neg_neg p.2.1)


def halfOpenSlabDomain {a : ℝ} (s t : AxialInterval a) :
    Set (SphereTwo × AxialInterval a) :=
  Set.univ ×ˢ Ico s t


def halfOpenSlabImage {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (s t : AxialInterval a) : Set N :=
  Φ '' halfOpenSlabDomain s t


def closedSlabDomain {a : ℝ} (s t : AxialInterval a) :
    Set (SphereTwo × AxialInterval a) :=
  Set.univ ×ˢ Icc s t


def closedSlabImage {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (s t : AxialInterval a) : Set N :=
  Φ '' closedSlabDomain s t

theorem closedSlabImage_eq_halfOpen_union_slice
    {N : Type*} {a : ℝ} (Φ : SphereTwo × AxialInterval a → N)
    {s t : AxialInterval a} (hst : s < t) :
    closedSlabImage Φ s t = halfOpenSlabImage Φ s t ∪ sliceImage Φ t := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases lt_or_eq_of_le hp.2.2 with hpt | hpt
    · exact Or.inl ⟨p, ⟨hp.1, hp.2.1, hpt⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨hp.1, hpt⟩, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, ⟨hp.1, hp.2.1, hp.2.2.le⟩, rfl⟩
    · exact ⟨p, ⟨hp.1, hp.2 ▸ hst.le, hp.2 ▸ le_rfl⟩, rfl⟩

structure IsAxiallyOriented {N : Type*} [TopologicalSpace N] {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N)
    (d : ∀ c, SphereSides (sliceImage Φ c)) : Prop where
  lower_subset_compact : ∀ c, lowerHalfImage Φ c ⊆ (d c).compactSide
  upper_subset_end : ∀ c, upperHalfImage Φ c ⊆ (d c).endSide

namespace IsAxiallyOriented

variable {N : Type*} [TopologicalSpace N] {a : ℝ}
  {Φ : SphereTwo × AxialInterval a → N}
  {d : ∀ c, SphereSides (sliceImage Φ c)}

theorem at_zero (o : IsAxiallyOriented Φ d) (ha : 0 < a) :
    negativeHalfImage Φ ha ⊆ (d (axialZero ha)).compactSide ∧
      positiveHalfImage Φ ha ⊆ (d (axialZero ha)).endSide := by
  exact ⟨o.lower_subset_compact (axialZero ha),
    o.upper_subset_end (axialZero ha)⟩

omit [TopologicalSpace N] in
private theorem sliceImage_nonempty (c : AxialInterval a) :
    (sliceImage Φ c).Nonempty := by
  obtain ⟨p, hp⟩ := isConnected_sphereTwo.nonempty
  exact ⟨Φ (p, c), ⟨(p, c), ⟨hp, rfl⟩, rfl⟩⟩

omit [TopologicalSpace N] in
private theorem slice_subset_lower {s t : AxialInterval a} (h : s < t) :
    sliceImage Φ s ⊆ lowerHalfImage Φ t := by
  rintro y ⟨p, hp, rfl⟩
  exact ⟨p, ⟨hp.1, hp.2 ▸ h⟩, rfl⟩

omit [TopologicalSpace N] in
private theorem slice_subset_upper {s t : AxialInterval a} (h : s < t) :
    sliceImage Φ t ⊆ upperHalfImage Φ s := by
  rintro y ⟨p, hp, rfl⟩
  exact ⟨p, ⟨hp.1, hp.2 ▸ h⟩, rfl⟩


theorem slice_subset_later_compact (o : IsAxiallyOriented Φ d)
    {s t : AxialInterval a} (hst : s < t) :
    sliceImage Φ s ⊆ (d t).compactSide :=
  (slice_subset_lower hst).trans (o.lower_subset_compact t)


theorem slice_subset_earlier_end (o : IsAxiallyOriented Φ d)
    {s t : AxialInterval a} (hst : s < t) :
    sliceImage Φ t ⊆ (d s).endSide :=
  (slice_subset_upper hst).trans (o.upper_subset_end s)


theorem compactSide_mono (o : IsAxiallyOriented Φ d)
    {s t : AxialInterval a} (hst : s < t) :
    (d s).compactSide ⊆ (d t).compactSide := by
  have hBsCompl : (d s).compactSide ⊆ (sliceImage Φ t)ᶜ := by
    intro x hxBs hxSt
    exact Set.disjoint_left.1 (d s).disjoint hxBs
      (o.slice_subset_earlier_end hst hxSt)
  apply (d t).subset_compactSide_of_isPreconnected_of_inter_nonempty
    (d s).isConnected_compactSide.isPreconnected hBsCompl
  obtain ⟨q, hqSs⟩ := sliceImage_nonempty (Φ := Φ) s
  have hqBt : q ∈ (d t).compactSide := o.slice_subset_later_compact hst hqSs
  have hqClosure : q ∈ closure (d s).compactSide := by
    apply frontier_subset_closure
    simpa only [(d s).frontier_compactSide] using hqSs
  obtain ⟨x, hxBt, hxBs⟩ := mem_closure_iff.1 hqClosure
    (d t).compactSide (d t).isOpen_compactSide hqBt
  exact ⟨x, hxBs, hxBt⟩


theorem endSide_antitone (o : IsAxiallyOriented Φ d)
    {s t : AxialInterval a} (hst : s < t) :
    (d t).endSide ⊆ (d s).endSide := by
  have hEtCompl : (d t).endSide ⊆ (sliceImage Φ s)ᶜ := by
    intro x hxEt hxSs
    exact Set.disjoint_left.1 (d t).disjoint
      (o.slice_subset_later_compact hst hxSs) hxEt
  exact (d s).subset_endSide_of_not_isCompact_closure
    (d t).isConnected_endSide.isPreconnected hEtCompl
    (d t).not_isCompact_closure_endSide

theorem compactClosure_subset_later_compact_and_interior
    (o : IsAxiallyOriented Φ d) {s t : AxialInterval a} (hst : s < t) :
    closure (d s).compactSide ⊆ (d t).compactSide ∧
      (d t).compactSide = interior (closure (d t).compactSide) := by
  constructor
  · rw [(d s).closure_compactSide]
    exact union_subset (o.compactSide_mono hst)
      (o.slice_subset_later_compact hst)
  · exact (d t).interior_closure_compactSide.symm


theorem compactClosure_ssubset (o : IsAxiallyOriented Φ d)
    {s t : AxialInterval a} (hst : s < t) :
    closure (d s).compactSide ⊂ closure (d t).compactSide := by
  have hKst : closure (d s).compactSide ⊆ (d t).compactSide :=
    (o.compactClosure_subset_later_compact_and_interior hst).1
  apply Set.ssubset_iff_exists.2
  refine ⟨hKst.trans subset_closure, ?_⟩
  obtain ⟨q, hqSt⟩ := sliceImage_nonempty (Φ := Φ) t
  refine ⟨q, ?_, ?_⟩
  · rw [(d t).closure_compactSide]
    exact Or.inr hqSt
  · intro hqKs
    exact (d t).compactSide_disjoint_sphere.le_bot
      ⟨hKst hqKs, hqSt⟩

theorem compactClosure_ssubset_later_compact
    (o : IsAxiallyOriented Φ d) {s t : AxialInterval a} (hst : s < t) :
    closure (d s).compactSide ⊂ (d t).compactSide := by
  have hsubset : closure (d s).compactSide ⊆ (d t).compactSide :=
    (o.compactClosure_subset_later_compact_and_interior hst).1
  have hstReal : (s : ℝ) < (t : ℝ) := hst
  apply Set.ssubset_iff_exists.2
  refine ⟨hsubset, ?_⟩
  let r : AxialInterval a :=
    ⟨((s : ℝ) + (t : ℝ)) / 2,
      lt_trans s.2.1 (by change (s : ℝ) < ((s : ℝ) + (t : ℝ)) / 2; linarith),
      lt_trans (by change ((s : ℝ) + (t : ℝ)) / 2 < (t : ℝ); linarith) t.2.2⟩
  have hsr : s < r := by
    change (s : ℝ) < ((s : ℝ) + (t : ℝ)) / 2
    linarith
  have hrt : r < t := by
    change ((s : ℝ) + (t : ℝ)) / 2 < (t : ℝ)
    linarith
  obtain ⟨p, hp⟩ := isConnected_sphereTwo.nonempty
  let x := Φ (p, r)
  have hxBt : x ∈ (d t).compactSide :=
    o.lower_subset_compact t ⟨(p, r), ⟨hp, hrt⟩, rfl⟩
  have hxEs : x ∈ (d s).endSide :=
    o.upper_subset_end s ⟨(p, r), ⟨hp, hsr⟩, rfl⟩
  refine ⟨x, hxBt, ?_⟩
  rw [(d s).closure_compactSide]
  rintro (hxBs | hxSs)
  · exact (d s).disjoint.le_bot ⟨hxBs, hxEs⟩
  · exact (d s).endSide_disjoint_sphere.le_bot ⟨hxEs, hxSs⟩

private theorem compact_union_lower_eq_halfOpen
    (o : IsAxiallyOriented Φ d) (s t : AxialInterval a) :
    (d s).compactSide ∪ lowerHalfImage Φ t =
      (d s).compactSide ∪ halfOpenSlabImage Φ s t := by
  ext x
  constructor
  · rintro (hxBs | ⟨p, hp, rfl⟩)
    · exact Or.inl hxBs
    · rcases lt_trichotomy p.2 s with hps | hps | hsp
      · exact Or.inl (o.lower_subset_compact s ⟨p, ⟨hp.1, hps⟩, rfl⟩)
      · exact Or.inr ⟨p, ⟨hp.1, hps.ge, hp.2⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp.1, hsp.le, hp.2⟩, rfl⟩
  · rintro (hxBs | ⟨p, hp, rfl⟩)
    · exact Or.inl hxBs
    · exact Or.inr ⟨p, ⟨hp.1, hp.2.2⟩, rfl⟩

omit [TopologicalSpace N] in
private theorem axialIcc_isCompact (s t : AxialInterval a) :
    IsCompact (Icc s t : Set (AxialInterval a)) := by
  let f : Icc (s : ℝ) (t : ℝ) → AxialInterval a := fun r =>
    ⟨r.1, lt_of_lt_of_le s.2.1 r.2.1, lt_of_le_of_lt r.2.2 t.2.2⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = Icc s t := by
    ext r
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2
    · intro hr
      refine ⟨⟨r.1, hr⟩, ?_⟩
      exact Subtype.ext rfl
  rw [← hrange]
  exact isCompact_range hf

private theorem isClosed_closedSlabImage [T2Space N]
    (hΦ : IsOpenEmbedding Φ) (s t : AxialInterval a) :
    IsClosed (closedSlabImage Φ s t) := by
  have hdomain : IsCompact (closedSlabDomain s t) :=
    isCompact_univ.prod (axialIcc_isCompact s t)
  exact (hdomain.image hΦ.continuous).isClosed

private theorem closure_compact_union_lower_subset
    [T2Space N] (o : IsAxiallyOriented Φ d) (hΦ : IsOpenEmbedding Φ)
    (s t : AxialInterval a) :
    closure ((d s).compactSide ∪ lowerHalfImage Φ t) ⊆
      closure (d s).compactSide ∪ closedSlabImage Φ s t := by
  rw [compact_union_lower_eq_halfOpen o s t]
  apply closure_minimal
  · rintro x (hxBs | ⟨p, hp, rfl⟩)
    · exact Or.inl (subset_closure hxBs)
    · exact Or.inr ⟨p, ⟨hp.1, hp.2.1, hp.2.2.le⟩, rfl⟩
  · exact isClosed_closure.union (isClosed_closedSlabImage hΦ s t)

private theorem closure_compact_union_lower_subset_self_union_slice
    [T2Space N] (o : IsAxiallyOriented Φ d) (hΦ : IsOpenEmbedding Φ)
    {s t : AxialInterval a} (hst : s < t) :
    closure ((d s).compactSide ∪ lowerHalfImage Φ t) ⊆
      ((d s).compactSide ∪ lowerHalfImage Φ t) ∪ sliceImage Φ t := by
  intro x hx
  rcases closure_compact_union_lower_subset o hΦ s t hx with hxKs | hxSlab
  · rw [(d s).closure_compactSide] at hxKs
    rcases hxKs with hxBs | hxSs
    · exact Or.inl (Or.inl hxBs)
    · exact Or.inl (Or.inr (slice_subset_lower hst hxSs))
  · rcases hxSlab with ⟨p, hp, rfl⟩
    rcases lt_or_eq_of_le hp.2.2 with hpt | hpt
    · exact Or.inl (Or.inr ⟨p, ⟨hp.1, hpt⟩, rfl⟩)
    · exact Or.inr ⟨p, ⟨hp.1, hpt⟩, rfl⟩

theorem compactSide_eq_union_halfOpenSlab [T2Space N]
    (o : IsAxiallyOriented Φ d) (hΦ : IsOpenEmbedding Φ)
    {s t : AxialInterval a} (hst : s < t) :
    (d t).compactSide =
      (d s).compactSide ∪ halfOpenSlabImage Φ s t := by
  have hcandidateOpen :
      IsOpen ((d s).compactSide ∪ lowerHalfImage Φ t) := by
    apply (d s).isOpen_compactSide.union
    exact hΦ.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hcandidateSubset :
      (d s).compactSide ∪ lowerHalfImage Φ t ⊆ (d t).compactSide :=
    union_subset (o.compactSide_mono hst) (o.lower_subset_compact t)
  have hcover : (d t).compactSide ⊆
      ((d s).compactSide ∪ lowerHalfImage Φ t) ∪
        (closure ((d s).compactSide ∪ lowerHalfImage Φ t))ᶜ := by
    intro x hxBt
    by_cases hx : x ∈ (d s).compactSide ∪ lowerHalfImage Φ t
    · exact Or.inl hx
    · refine Or.inr ?_
      intro hxClosure
      rcases closure_compact_union_lower_subset_self_union_slice o hΦ hst hxClosure with
        hx' | hxSt
      · exact hx hx'
      · exact (d t).compactSide_disjoint_sphere.le_bot ⟨hxBt, hxSt⟩
  have hinter : ((d t).compactSide ∩
      ((d s).compactSide ∪ lowerHalfImage Φ t)).Nonempty := by
    obtain ⟨x, hxBs⟩ := (d s).compactSide_nonempty
    exact ⟨x, o.compactSide_mono hst hxBs, Or.inl hxBs⟩
  have hdisjoint : Disjoint
      ((d s).compactSide ∪ lowerHalfImage Φ t)
      (closure ((d s).compactSide ∪ lowerHalfImage Φ t))ᶜ := by
    rw [Set.disjoint_left]
    intro x hx hxClosure
    exact hxClosure (subset_closure hx)
  have hBtSubset : (d t).compactSide ⊆
      (d s).compactSide ∪ lowerHalfImage Φ t :=
    (d t).isConnected_compactSide.isPreconnected.subset_left_of_subset_union
      hcandidateOpen isClosed_closure.isOpen_compl hdisjoint hcover hinter
  rw [← compact_union_lower_eq_halfOpen o s t]
  exact Set.Subset.antisymm hBtSubset hcandidateSubset

theorem compactClosure_eq_union_closedSlab [T2Space N]
    (o : IsAxiallyOriented Φ d) (hΦ : IsOpenEmbedding Φ)
    {s t : AxialInterval a} (hst : s < t) :
    closure (d t).compactSide =
      closure (d s).compactSide ∪ closedSlabImage Φ s t := by
  have hBt : (d t).compactSide =
      (d s).compactSide ∪ lowerHalfImage Φ t :=
    (o.compactSide_eq_union_halfOpenSlab hΦ hst).trans
      (compact_union_lower_eq_halfOpen o s t).symm
  apply Set.Subset.antisymm
  · rw [hBt]
    exact closure_compact_union_lower_subset o hΦ s t
  · rintro x (hxKs | ⟨p, hp, rfl⟩)
    · exact subset_closure
        ((o.compactClosure_subset_later_compact_and_interior hst).1 hxKs)
    · rcases lt_or_eq_of_le hp.2.2 with hpt | hpt
      · exact subset_closure
          (o.lower_subset_compact t ⟨p, ⟨hp.1, hpt⟩, rfl⟩)
      · rw [(d t).closure_compactSide]
        exact Or.inr ⟨p, ⟨hp.1, hpt⟩, rfl⟩

private theorem closedSlab_subset_slice_union_end
    (o : IsAxiallyOriented Φ d) {s t : AxialInterval a} :
    closedSlabImage Φ s t ⊆ sliceImage Φ s ∪ (d s).endSide := by
  rintro x ⟨p, hp, rfl⟩
  rcases eq_or_lt_of_le hp.2.1 with hps | hsp
  · exact Or.inl ⟨p, ⟨hp.1, hps.symm⟩, rfl⟩
  · exact Or.inr (o.upper_subset_end s ⟨p, ⟨hp.1, hsp⟩, rfl⟩)

private theorem closedSlab_subset_compact_union_slice
    (o : IsAxiallyOriented Φ d) {s t : AxialInterval a} :
    closedSlabImage Φ s t ⊆ (d t).compactSide ∪ sliceImage Φ t := by
  rintro x ⟨p, hp, rfl⟩
  rcases lt_or_eq_of_le hp.2.2 with hpt | hpt
  · exact Or.inl (o.lower_subset_compact t ⟨p, ⟨hp.1, hpt⟩, rfl⟩)
  · exact Or.inr ⟨p, ⟨hp.1, hpt⟩, rfl⟩

theorem compl_closedSlab_eq_union_and_disjoint [T2Space N]
    (o : IsAxiallyOriented Φ d) (hΦ : IsOpenEmbedding Φ)
    {s t : AxialInterval a} (hst : s < t) :
    (closedSlabImage Φ s t)ᶜ = (d s).compactSide ∪ (d t).endSide ∧
      Disjoint (d s).compactSide (d t).endSide := by
  have hSsSlab : sliceImage Φ s ⊆ closedSlabImage Φ s t := by
    rintro x ⟨p, hp, rfl⟩
    exact ⟨p, ⟨hp.1, hp.2 ▸ le_rfl, hp.2 ▸ hst.le⟩, rfl⟩
  have hStSlab : sliceImage Φ t ⊆ closedSlabImage Φ s t := by
    rintro x ⟨p, hp, rfl⟩
    exact ⟨p, ⟨hp.1, hp.2 ▸ hst.le, hp.2 ▸ le_rfl⟩, rfl⟩
  have hBt : (d t).compactSide =
      (d s).compactSide ∪ halfOpenSlabImage Φ s t :=
    o.compactSide_eq_union_halfOpenSlab hΦ hst
  have hBsDisjointSlab : Disjoint (d s).compactSide (closedSlabImage Φ s t) := by
    rw [Set.disjoint_left]
    intro x hxBs hxSlab
    rcases closedSlab_subset_slice_union_end o hxSlab with hxSs | hxEs
    · exact (d s).compactSide_disjoint_sphere.le_bot ⟨hxBs, hxSs⟩
    · exact (d s).disjoint.le_bot ⟨hxBs, hxEs⟩
  have hEtDisjointSlab : Disjoint (d t).endSide (closedSlabImage Φ s t) := by
    rw [Set.disjoint_left]
    intro x hxEt hxSlab
    rcases closedSlab_subset_compact_union_slice o hxSlab with hxBt | hxSt
    · exact (d t).disjoint.le_bot ⟨hxBt, hxEt⟩
    · exact (d t).endSide_disjoint_sphere.le_bot ⟨hxEt, hxSt⟩
  constructor
  · apply Set.Subset.antisymm
    · intro x hxOutside
      have hxSs : x ∈ (sliceImage Φ s)ᶜ := fun hx => hxOutside (hSsSlab hx)
      have hxSt : x ∈ (sliceImage Φ t)ᶜ := fun hx => hxOutside (hStSlab hx)
      have hxsides : x ∈ (d s).compactSide ∪ (d s).endSide := by
        rw [(d s).union_eq_compl]
        exact hxSs
      rcases hxsides with hxBs | hxEs
      · exact Or.inl hxBs
      · have hxtsides : x ∈ (d t).compactSide ∪ (d t).endSide := by
          rw [(d t).union_eq_compl]
          exact hxSt
        rcases hxtsides with hxBt | hxEt
        · rw [hBt] at hxBt
          rcases hxBt with hxBs | hxBand
          · exact False.elim ((d s).disjoint.le_bot ⟨hxBs, hxEs⟩)
          · exact False.elim (hxOutside (by
              rcases hxBand with ⟨p, hp, rfl⟩
              exact ⟨p, ⟨hp.1, hp.2.1, hp.2.2.le⟩, rfl⟩))
        · exact Or.inr hxEt
    · rintro x (hxBs | hxEt) hxSlab
      · exact hBsDisjointSlab.le_bot ⟨hxBs, hxSlab⟩
      · exact hEtDisjointSlab.le_bot ⟨hxEt, hxSlab⟩
  · rw [Set.disjoint_left]
    intro x hxBs hxEt
    exact (d t).disjoint.le_bot ⟨o.compactSide_mono hst hxBs, hxEt⟩

theorem orderedSlices_core [T2Space N]
    (o : IsAxiallyOriented Φ d) (hΦ : IsOpenEmbedding Φ)
    {s t : AxialInterval a} (hst : s < t) :
    (closure (d s).compactSide ⊆ (d t).compactSide ∧
      (d t).compactSide = interior (closure (d t).compactSide)) ∧
    closure (d t).compactSide =
      closure (d s).compactSide ∪ closedSlabImage Φ s t ∧
    ((closedSlabImage Φ s t)ᶜ = (d s).compactSide ∪ (d t).endSide ∧
      Disjoint (d s).compactSide (d t).endSide) ∧
    closure (d s).compactSide ⊂ (d t).compactSide := by
  exact ⟨o.compactClosure_subset_later_compact_and_interior hst,
    o.compactClosure_eq_union_closedSlab hΦ hst,
    o.compl_closedSlab_eq_union_and_disjoint hΦ hst,
    o.compactClosure_ssubset_later_compact hst⟩

theorem orderedSlices_core_of_isSmoothEmbedding
    {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace EuclideanThree N] {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (d : ∀ c, SphereSides (sliceImage Φ c))
    (o : IsAxiallyOriented Φ d) {s t : AxialInterval a} (hst : s < t) :
    (closure (d s).compactSide ⊆ (d t).compactSide ∧
      (d t).compactSide = interior (closure (d t).compactSide)) ∧
    closure (d t).compactSide =
      closure (d s).compactSide ∪ closedSlabImage Φ s t ∧
    ((closedSlabImage Φ s t)ᶜ = (d s).compactSide ∪ (d t).endSide ∧
      Disjoint (d s).compactSide (d t).endSide) ∧
    closure (d s).compactSide ⊂ (d t).compactSide := by
  have hrank :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
        Module.finrank ℝ EuclideanThree := by
    norm_num [Module.finrank_prod, Module.finrank_fin_fun, EuclideanThree]
  have hopen : IsOpen (Set.range Φ) :=
    Manifold.isOpen_range_of_isSmoothEmbedding
      (I := ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ)))
      (J := 𝓘(ℝ, EuclideanThree)) hrank hΦ
  exact o.orderedSlices_core ⟨hΦ.isEmbedding, hopen⟩ hst

end IsAxiallyOriented

end DifferentialGeometry.Topology.SphereSeparation

section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation.IsAxiallyOriented

theorem compactClosure_inter_closedSlab
    {N : Type*} [TopologicalSpace N] {a : ℝ}
    {Φ : SphereTwo × AxialInterval a → N}
    {d : ∀ c, SphereSides (sliceImage Φ c)}
    (o : IsAxiallyOriented Φ d) {s t : AxialInterval a} (hst : s ≤ t) :
    closure (d s).compactSide ∩ closedSlabImage Φ s t = sliceImage Φ s := by
  apply Set.Subset.antisymm
  · rintro y ⟨hyK, p, hp, rfl⟩
    rcases eq_or_lt_of_le hp.2.1 with hps | hsp
    · exact ⟨p, ⟨hp.1, hps.symm⟩, rfl⟩
    · have hend : Φ p ∈ (d s).endSide :=
        o.upper_subset_end s ⟨p, ⟨hp.1, hsp⟩, rfl⟩
      rw [(d s).closure_compactSide] at hyK
      rcases hyK with hyB | hyS
      · exact False.elim (Set.disjoint_left.mp (d s).disjoint hyB hend)
      · exact False.elim ((d s).endSide_subset_compl hend hyS)
  · rintro y ⟨p, hp, rfl⟩
    refine ⟨?_, p, ⟨hp.1, hp.2 ▸ le_rfl, hp.2 ▸ hst⟩, rfl⟩
    rw [(d s).closure_compactSide]
    exact Or.inr ⟨p, hp, rfl⟩

end DifferentialGeometry.Topology.SphereSeparation.IsAxiallyOriented


end

end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarOrder.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarOrientation.lean ======
section


set_option autoImplicit false

open Function Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

theorem lowerAxis_connected {a : ℝ} (c : AxialInterval a) :
    IsConnected (Iio c : Set (AxialInterval a)) := by
  have hI : IsConnected (Ioo (-a) (c : ℝ)) :=
    isConnected_Ioo c.2.1
  let _ : ConnectedSpace (Ioo (-a) (c : ℝ)) :=
    Subtype.connectedSpace hI
  let f : Ioo (-a) (c : ℝ) → AxialInterval a := fun r =>
    ⟨r.1, r.2.1, lt_trans r.2.2 c.2.2⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = Iio c := by
    ext r
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2.2
    · intro hr
      exact ⟨⟨r.1, r.2.1, hr⟩, Subtype.ext rfl⟩
  rw [← hrange]
  exact isConnected_range hf

theorem upperAxis_connected {a : ℝ} (c : AxialInterval a) :
    IsConnected (Ioi c : Set (AxialInterval a)) := by
  have hI : IsConnected (Ioo (c : ℝ) a) :=
    isConnected_Ioo c.2.2
  let _ : ConnectedSpace (Ioo (c : ℝ) a) :=
    Subtype.connectedSpace hI
  let f : Ioo (c : ℝ) a → AxialInterval a := fun r =>
    ⟨r.1, lt_trans c.2.1 r.2.1, r.2.2⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = Ioi c := by
    ext r
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2.1
    · intro hr
      exact ⟨⟨r.1, hr, r.2.2⟩, Subtype.ext rfl⟩
  rw [← hrange]
  exact isConnected_range hf


theorem isConnected_lowerHalfImage
    {N : Type*} [TopologicalSpace N] {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (hΦ : Continuous Φ)
    (c : AxialInterval a) :
    IsConnected (lowerHalfImage Φ c) :=
  (isConnected_sphereTwo.prod (lowerAxis_connected c)).image Φ
    hΦ.continuousOn


theorem isConnected_upperHalfImage
    {N : Type*} [TopologicalSpace N] {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (hΦ : Continuous Φ)
    (c : AxialInterval a) :
    IsConnected (upperHalfImage Φ c) :=
  (isConnected_sphereTwo.prod (upperAxis_connected c)).image Φ
    hΦ.continuousOn

theorem bicollar_halves_opposite_at
    {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
    {a : ℝ} (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (c : AxialInterval a) (d : SphereSides (sliceImage Φ c)) :
    Xor
      (lowerHalfImage Φ c ⊆ d.compactSide ∧
        upperHalfImage Φ c ⊆ d.endSide)
      (lowerHalfImage Φ c ⊆ d.endSide ∧
        upperHalfImage Φ c ⊆ d.compactSide) := by
  have hΦcont : Continuous Φ := hΦ.contMDiff.continuous
  have hlower : IsConnected (lowerHalfImage Φ c) :=
    isConnected_lowerHalfImage Φ hΦcont c
  have hupper : IsConnected (upperHalfImage Φ c) :=
    isConnected_upperHalfImage Φ hΦcont c
  have hlowerCompl : lowerHalfImage Φ c ⊆ (sliceImage Φ c)ᶜ := by
    intro y hylower hyslice
    rcases hylower with ⟨p, hp, rfl⟩
    rcases hyslice with ⟨q, hq, hqp⟩
    have hpq : q = p := hΦ.isEmbedding.injective hqp
    have hqc : q.2 = c := hq.2
    have hplt : p.2 < c := hp.2
    rw [← hpq, hqc] at hplt
    exact lt_irrefl _ hplt
  have hupperCompl : upperHalfImage Φ c ⊆ (sliceImage Φ c)ᶜ := by
    intro y hyupper hyslice
    rcases hyupper with ⟨p, hp, rfl⟩
    rcases hyslice with ⟨q, hq, hqp⟩
    have hpq : q = p := hΦ.isEmbedding.injective hqp
    have hqc : q.2 = c := hq.2
    have hcplt : c < p.2 := hp.2
    rw [← hpq, hqc] at hcplt
    exact lt_irrefl _ hcplt
  have hopen : IsOpen (Set.range Φ) := by
    have hrank :
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
          Module.finrank ℝ EuclideanThree := by
      norm_num [Module.finrank_prod, Module.finrank_fin_fun, EuclideanThree]
    exact Manifold.isOpen_range_of_isSmoothEmbedding
      (I := ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ)))
      (J := 𝓘(ℝ, EuclideanThree)) hrank hΦ
  have hsliceNonempty : (sliceImage Φ c).Nonempty := by
    obtain ⟨p, hp⟩ := isConnected_sphereTwo.nonempty
    exact ⟨Φ (p, c), ⟨(p, c), ⟨hp, rfl⟩, rfl⟩⟩
  have hsliceRange : sliceImage Φ c ⊆ Set.range Φ := by
    rintro y ⟨p, -, rfl⟩
    exact ⟨p, rfl⟩
  have hrangeDecomp : Set.range Φ ⊆
      (lowerHalfImage Φ c ∪ sliceImage Φ c) ∪
        upperHalfImage Φ c := by
    rintro y ⟨p, rfl⟩
    rcases lt_trichotomy p.2 c with hp | hp | hp
    · exact Or.inl (Or.inl ⟨p, ⟨Set.mem_univ _, hp⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨p, ⟨Set.mem_univ _, hp⟩, rfl⟩)
    · exact Or.inr ⟨p, ⟨Set.mem_univ _, hp⟩, rfl⟩
  exact d.neighborhood_halves_opposite hsliceNonempty hlower hupper
    hlowerCompl hupperCompl hopen hsliceRange hrangeDecomp

structure IsAxiallyOrientedAtZero
    {N : Type*} [TopologicalSpace N] {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N)
    (d : ∀ c, SphereSides (sliceImage Φ c)) : Prop where
  lower_subset_compact :
    lowerHalfImage Φ (axialZero ha) ⊆ (d (axialZero ha)).compactSide
  upper_subset_end :
    upperHalfImage Φ (axialZero ha) ⊆ (d (axialZero ha)).endSide

private theorem axialIcc_isCompact_orientation {a : ℝ}
    (s t : AxialInterval a) :
    IsCompact (Icc s t : Set (AxialInterval a)) := by
  let f : Icc (s : ℝ) (t : ℝ) → AxialInterval a := fun r =>
    ⟨r.1, lt_of_lt_of_le s.2.1 r.2.1,
      lt_of_le_of_lt r.2.2 t.2.2⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = Icc s t := by
    ext r
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2
    · intro hr
      exact ⟨⟨r.1, hr⟩, Subtype.ext rfl⟩
  rw [← hrange]
  exact isCompact_range hf

private theorem closedSlabImage_isCompact
    {N : Type*} [TopologicalSpace N] {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (hΦ : Continuous Φ)
    (s t : AxialInterval a) :
    IsCompact (closedSlabImage Φ s t) := by
  exact (isCompact_univ.prod (axialIcc_isCompact_orientation s t)).image hΦ

private theorem lowerHalf_disjoint_slice
    {N : Type*} {a : ℝ} {Φ : SphereTwo × AxialInterval a → N}
    (hΦ : Injective Φ) (c : AxialInterval a) :
    Disjoint (lowerHalfImage Φ c) (sliceImage Φ c) := by
  rw [Set.disjoint_left]
  intro y hylower hyslice
  rcases hylower with ⟨p, hp, rfl⟩
  rcases hyslice with ⟨q, hq, hqp⟩
  have hpq : q = p := hΦ hqp
  have hqc : q.2 = c := hq.2
  have hplt : p.2 < c := hp.2
  rw [← hpq, hqc] at hplt
  exact lt_irrefl _ hplt

private theorem upperHalf_disjoint_slice
    {N : Type*} {a : ℝ} {Φ : SphereTwo × AxialInterval a → N}
    (hΦ : Injective Φ) (c : AxialInterval a) :
    Disjoint (upperHalfImage Φ c) (sliceImage Φ c) := by
  rw [Set.disjoint_left]
  intro y hyupper hyslice
  rcases hyupper with ⟨p, hp, rfl⟩
  rcases hyslice with ⟨q, hq, hqp⟩
  have hpq : q = p := hΦ hqp
  have hqc : q.2 = c := hq.2
  have hcplt : c < p.2 := hp.2
  rw [← hpq, hqc] at hcplt
  exact lt_irrefl _ hcplt

private theorem positive_slice_oriented
    {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace EuclideanThree N] {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (d : ∀ c, SphereSides (sliceImage Φ c))
    (o₀ : IsAxiallyOrientedAtZero ha Φ d)
    (c : AxialInterval a) (hc : axialZero ha < c) :
    lowerHalfImage Φ c ⊆ (d c).compactSide ∧
      upperHalfImage Φ c ⊆ (d c).endSide := by
  let z := axialZero ha
  let C : Set N := (d z).compactSide ∪ lowerHalfImage Φ c
  have hopenRange : IsOpen (Set.range Φ) := by
    have hrank :
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
          Module.finrank ℝ EuclideanThree := by
      norm_num [Module.finrank_prod, Module.finrank_fin_fun, EuclideanThree]
    exact Manifold.isOpen_range_of_isSmoothEmbedding
      (I := ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ)))
      (J := 𝓘(ℝ, EuclideanThree)) hrank hΦ
  let hΦopen : IsOpenEmbedding Φ := ⟨hΦ.isEmbedding, hopenRange⟩
  have hCopen : IsOpen C := by
    exact (d z).isOpen_compactSide.union
      (hΦopen.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
  have hlowerConn : IsConnected (lowerHalfImage Φ c) :=
    (isConnected_sphereTwo.prod (lowerAxis_connected c)).image Φ
      hΦ.contMDiff.continuous.continuousOn
  have hinter : ((d z).compactSide ∩ lowerHalfImage Φ c).Nonempty := by
    obtain ⟨p, hp⟩ := isConnected_sphereTwo.nonempty
    let r : AxialInterval a :=
      ⟨-a / 2, by linarith, by linarith⟩
    have hrz : r < z := by
      change -a / 2 < 0
      linarith
    have hrc : r < c := hrz.trans hc
    refine ⟨Φ (p, r), ?_, ?_⟩
    · exact o₀.lower_subset_compact ⟨(p, r), ⟨hp, hrz⟩, rfl⟩
    · exact ⟨(p, r), ⟨hp, hrc⟩, rfl⟩
  have hCconn : IsConnected C :=
    IsConnected.union hinter (d z).isConnected_compactSide hlowerConn
  have hScUpper : sliceImage Φ c ⊆ upperHalfImage Φ z := by
    rintro y ⟨p, hp, rfl⟩
    exact ⟨p, ⟨hp.1, hp.2 ▸ hc⟩, rfl⟩
  have hCcompl : C ⊆ (sliceImage Φ c)ᶜ := by
    rintro y (hyB | hyLower) hySc
    · have hyE : y ∈ (d z).endSide :=
        o₀.upper_subset_end (hScUpper hySc)
      exact (d z).disjoint.le_bot ⟨hyB, hyE⟩
    · exact (lowerHalf_disjoint_slice hΦ.isEmbedding.injective c).le_bot
        ⟨hyLower, hySc⟩
  have hCeq : C = (d z).compactSide ∪ halfOpenSlabImage Φ z c := by
    ext y
    constructor
    · rintro (hyB | ⟨p, hp, rfl⟩)
      · exact Or.inl hyB
      · rcases lt_trichotomy p.2 z with hpz | hpz | hzp
        · exact Or.inl
            (o₀.lower_subset_compact ⟨p, ⟨hp.1, hpz⟩, rfl⟩)
        · exact Or.inr ⟨p, ⟨hp.1, hpz.ge, hp.2⟩, rfl⟩
        · exact Or.inr ⟨p, ⟨hp.1, hzp.le, hp.2⟩, rfl⟩
    · rintro (hyB | ⟨p, hp, rfl⟩)
      · exact Or.inl hyB
      · exact Or.inr ⟨p, ⟨hp.1, hp.2.2⟩, rfl⟩
  have hslabCompact : IsCompact (closedSlabImage Φ z c) :=
    closedSlabImage_isCompact Φ hΦ.contMDiff.continuous z c
  have hclosureBound : closure C ⊆
      closure (d z).compactSide ∪ closedSlabImage Φ z c := by
    rw [hCeq]
    apply closure_minimal
    · rintro y (hyB | ⟨p, hp, rfl⟩)
      · exact Or.inl (subset_closure hyB)
      · exact Or.inr ⟨p, ⟨hp.1, hp.2.1, hp.2.2.le⟩, rfl⟩
    · exact isClosed_closure.union hslabCompact.isClosed
  have hclosure : closure C ⊆ C ∪ sliceImage Φ c := by
    intro y hy
    rcases hclosureBound hy with hyK | hySlab
    · rw [(d z).closure_compactSide] at hyK
      rcases hyK with hyB | hySz
      · exact Or.inl (Or.inl hyB)
      · exact Or.inl (Or.inr (by
          rcases hySz with ⟨p, hp, rfl⟩
          exact ⟨p, ⟨hp.1, hp.2 ▸ hc⟩, rfl⟩))
    · rcases hySlab with ⟨p, hp, rfl⟩
      rcases lt_or_eq_of_le hp.2.2 with hpc | hpc
      · exact Or.inl (Or.inr ⟨p, ⟨hp.1, hpc⟩, rfl⟩)
      · exact Or.inr ⟨p, ⟨hp.1, hpc⟩, rfl⟩
  have hcomponent : C = (d c).compactSide ∨ C = (d c).endSide :=
    (d c).eq_compactSide_or_eq_endSide_of_isOpen_of_closure_subset
      hCopen hCconn hCcompl hclosure
  have hCcompact : IsCompact (closure C) :=
    ((d z).isCompact_closure_compactSide.union hslabCompact).of_isClosed_subset
      isClosed_closure hclosureBound
  have hCcompactSide : C = (d c).compactSide := by
    rcases hcomponent with h | h
    · exact h
    · exfalso
      apply (d c).not_isCompact_closure_endSide
      rw [← h]
      exact hCcompact
  have hlowerCompact : lowerHalfImage Φ c ⊆ (d c).compactSide := by
    rw [← hCcompactSide]
    exact subset_union_right
  rcases (bicollar_halves_opposite_at Φ hΦ c (d c)).or with hgood | hbad
  · exact hgood
  · obtain ⟨y, hy⟩ := hlowerConn.nonempty
    exact False.elim ((d c).disjoint.le_bot
      ⟨hlowerCompact hy, hbad.1 hy⟩)

private theorem negative_slice_oriented
    {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace EuclideanThree N] {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (d : ∀ c, SphereSides (sliceImage Φ c))
    (o₀ : IsAxiallyOrientedAtZero ha Φ d)
    (c : AxialInterval a) (hc : c < axialZero ha) :
    lowerHalfImage Φ c ⊆ (d c).compactSide ∧
      upperHalfImage Φ c ⊆ (d c).endSide := by
  let z := axialZero ha
  let C : Set N := (d z).endSide ∪ upperHalfImage Φ c
  have hopenRange : IsOpen (Set.range Φ) := by
    have hrank :
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
          Module.finrank ℝ EuclideanThree := by
      norm_num [Module.finrank_prod, Module.finrank_fin_fun, EuclideanThree]
    exact Manifold.isOpen_range_of_isSmoothEmbedding
      (I := ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ)))
      (J := 𝓘(ℝ, EuclideanThree)) hrank hΦ
  let hΦopen : IsOpenEmbedding Φ := ⟨hΦ.isEmbedding, hopenRange⟩
  have hCopen : IsOpen C := by
    exact (d z).isOpen_endSide.union
      (hΦopen.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
  have hupperConn : IsConnected (upperHalfImage Φ c) :=
    (isConnected_sphereTwo.prod (upperAxis_connected c)).image Φ
      hΦ.contMDiff.continuous.continuousOn
  have hinter : ((d z).endSide ∩ upperHalfImage Φ c).Nonempty := by
    obtain ⟨p, hp⟩ := isConnected_sphereTwo.nonempty
    let r : AxialInterval a :=
      ⟨a / 2, by linarith, by linarith⟩
    have hzr : z < r := by
      change 0 < a / 2
      linarith
    have hcr : c < r := hc.trans hzr
    refine ⟨Φ (p, r), ?_, ?_⟩
    · exact o₀.upper_subset_end ⟨(p, r), ⟨hp, hzr⟩, rfl⟩
    · exact ⟨(p, r), ⟨hp, hcr⟩, rfl⟩
  have hCconn : IsConnected C :=
    IsConnected.union hinter (d z).isConnected_endSide hupperConn
  have hScLower : sliceImage Φ c ⊆ lowerHalfImage Φ z := by
    rintro y ⟨p, hp, rfl⟩
    exact ⟨p, ⟨hp.1, hp.2 ▸ hc⟩, rfl⟩
  have hCcompl : C ⊆ (sliceImage Φ c)ᶜ := by
    rintro y (hyE | hyUpper) hySc
    · have hyB : y ∈ (d z).compactSide :=
        o₀.lower_subset_compact (hScLower hySc)
      exact (d z).disjoint.le_bot ⟨hyB, hyE⟩
    · exact (upperHalf_disjoint_slice hΦ.isEmbedding.injective c).le_bot
        ⟨hyUpper, hySc⟩
  have hslabCompact : IsCompact (closedSlabImage Φ c z) :=
    closedSlabImage_isCompact Φ hΦ.contMDiff.continuous c z
  have hCsubset : C ⊆
      closure (d z).endSide ∪ closedSlabImage Φ c z := by
    rintro y (hyE | ⟨p, hp, rfl⟩)
    · exact Or.inl (subset_closure hyE)
    · rcases lt_trichotomy p.2 z with hpz | hpz | hzp
      · exact Or.inr ⟨p, ⟨hp.1, hp.2.le, hpz.le⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp.1, hp.2.le, hpz.le⟩, rfl⟩
      · exact Or.inl (subset_closure
          (o₀.upper_subset_end ⟨p, ⟨hp.1, hzp⟩, rfl⟩))
  have hclosureBound : closure C ⊆
      closure (d z).endSide ∪ closedSlabImage Φ c z := by
    exact closure_minimal hCsubset
      (isClosed_closure.union hslabCompact.isClosed)
  have hclosure : closure C ⊆ C ∪ sliceImage Φ c := by
    intro y hy
    rcases hclosureBound hy with hyK | hySlab
    · rw [(d z).closure_endSide] at hyK
      rcases hyK with hyE | hySz
      · exact Or.inl (Or.inl hyE)
      · exact Or.inl (Or.inr (by
          rcases hySz with ⟨p, hp, rfl⟩
          exact ⟨p, ⟨hp.1, hp.2 ▸ hc⟩, rfl⟩))
    · rcases hySlab with ⟨p, hp, rfl⟩
      rcases eq_or_lt_of_le hp.2.1 with hpc | hcp
      · exact Or.inr ⟨p, ⟨hp.1, hpc.symm⟩, rfl⟩
      · exact Or.inl (Or.inr ⟨p, ⟨hp.1, hcp⟩, rfl⟩)
  have hcomponent : C = (d c).compactSide ∨ C = (d c).endSide :=
    (d c).eq_compactSide_or_eq_endSide_of_isOpen_of_closure_subset
      hCopen hCconn hCcompl hclosure
  have hCendSide : C = (d c).endSide := by
    rcases hcomponent with h | h
    · exfalso
      apply (d z).not_isCompact_closure_endSide
      exact (d c).isCompact_closure_compactSide.of_isClosed_subset
        isClosed_closure (closure_mono (by
          intro y hyE
          rw [← h]
          exact Or.inl hyE))
    · exact h
  have hupperEnd : upperHalfImage Φ c ⊆ (d c).endSide := by
    rw [← hCendSide]
    exact subset_union_right
  rcases (bicollar_halves_opposite_at Φ hΦ c (d c)).or with hgood | hbad
  · exact hgood
  · obtain ⟨y, hy⟩ := hupperConn.nonempty
    exact False.elim ((d c).disjoint.le_bot
      ⟨hbad.2 hy, hupperEnd hy⟩)

theorem axiallyOriented_of_atZero
    {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace EuclideanThree N] {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (d : ∀ c, SphereSides (sliceImage Φ c))
    (o₀ : IsAxiallyOrientedAtZero ha Φ d) :
    IsAxiallyOriented Φ d := by
  constructor
  · intro c
    rcases lt_trichotomy c (axialZero ha) with hc | hc | hc
    · exact (negative_slice_oriented ha Φ hΦ d o₀ c hc).1
    · subst c
      exact o₀.lower_subset_compact
    · exact (positive_slice_oriented ha Φ hΦ d o₀ c hc).1
  · intro c
    rcases lt_trichotomy c (axialZero ha) with hc | hc | hc
    · exact (negative_slice_oriented ha Φ hΦ d o₀ c hc).2
    · subst c
      exact o₀.upper_subset_end
    · exact (positive_slice_oriented ha Φ hΦ d o₀ c hc).2

theorem bicollar_order_of_atZero
    {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace EuclideanThree N] {a : ℝ} (ha : 0 < a)
    (Φ : SphereTwo × AxialInterval a → N)
    (hΦ : Manifold.IsSmoothEmbedding
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ))
      (𝓘(ℝ, EuclideanThree)) ∞ Φ)
    (d : ∀ c, SphereSides (sliceImage Φ c))
    (o₀ : IsAxiallyOrientedAtZero ha Φ d)
    {s t : AxialInterval a} (hst : s < t) :
    (closure (d s).compactSide ⊆ (d t).compactSide ∧
      (d t).compactSide = interior (closure (d t).compactSide)) ∧
    closure (d t).compactSide =
      closure (d s).compactSide ∪ closedSlabImage Φ s t ∧
    ((closedSlabImage Φ s t)ᶜ =
        (d s).compactSide ∪ (d t).endSide ∧
      Disjoint (d s).compactSide (d t).endSide) ∧
    closure (d s).compactSide ⊂ (d t).compactSide ∧
    closure (d s).compactSide ⊂ closure (d t).compactSide := by
  let o : IsAxiallyOriented Φ d :=
    axiallyOriented_of_atZero ha Φ hΦ d o₀
  exact ⟨o.compactClosure_subset_later_compact_and_interior hst,
    o.compactClosure_eq_union_closedSlab
      ⟨hΦ.isEmbedding, by
        have hrank :
            Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
              Module.finrank ℝ EuclideanThree := by
          norm_num [Module.finrank_prod, Module.finrank_fin_fun,
            EuclideanThree]
        exact Manifold.isOpen_range_of_isSmoothEmbedding
          (I := ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ)))
          (J := 𝓘(ℝ, EuclideanThree)) hrank hΦ⟩ hst,
    o.compl_closedSlab_eq_union_and_disjoint
      ⟨hΦ.isEmbedding, by
        have hrank :
            Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
              Module.finrank ℝ EuclideanThree := by
          norm_num [Module.finrank_prod, Module.finrank_fin_fun,
            EuclideanThree]
        exact Manifold.isOpen_range_of_isSmoothEmbedding
          (I := ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ)))
          (J := 𝓘(ℝ, EuclideanThree)) hrank hΦ⟩ hst,
    o.compactClosure_ssubset_later_compact hst,
    o.compactClosure_ssubset hst⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarOrientation.lean ======
