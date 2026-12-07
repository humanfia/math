-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ProperMap/HalfCylinder.lean, DifferentialGeometry/Topology/Compactness/ComplementCore.lean, DifferentialGeometry/Topology/OpenPartialHomeomorph/LabelledCylinders.lean, DifferentialGeometry/Topology/Combinatorics/FairEnumeration.lean, DifferentialGeometry/Geometry/Neck/SpatialBandCoverage.lean, DifferentialGeometry/Topology/Compactness/SublevelEscape.lean, DifferentialGeometry/Geometry/Neck/SpatialBandEscape.lean, DifferentialGeometry/Geometry/Neck/SpatialScalarEscape.lean, DifferentialGeometry/Topology/Manifold/InfiniteSlabProduct.lean, DifferentialGeometry/Geometry/Neck/ProperSlabEnd.lean, DifferentialGeometry/Topology/Combinatorics/FiberEnumeration.lean, DifferentialGeometry/Topology/Manifold/SurvivingSlabSelection.lean, DifferentialGeometry/Geometry/Neck/SelectedProperEnd.lean, DifferentialGeometry/Topology/Order/AntitoneSteps.lean, DifferentialGeometry/Topology/Compactness/FrontierSurvival.lean, DifferentialGeometry/Geometry/Neck/FiniteFrontierEnd.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Closure
import Mathlib.Basic.Finite.Defs
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Pairing
import Submission.DG.Geometry.Neck.SpatialFixedRecentering
import Submission.DG.Topology.Compactness.Cocompact
import Mathlib.Order.Filter.AtTopBot.Basic
import Submission.DG.Geometry.Neck.SpatialUnitBandReturn
import Submission.DG.Topology.Manifold.CylinderCollar.InfiniteSlabs
import Submission.DG.Topology.Manifold.ProductChartProper
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Submission.DG.Topology.Frontier
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Submission.DG.Topology.OpenPartialHomeomorph.Images
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Connected.Clopen
import Submission.DG.Geometry.Neck.SpatialFiniteFrontier
import Submission.DG.Geometry.Neck.SpatialFrontierOrientation
import Submission.DG.Topology.Connected.InteriorUnion
import Submission.DG.Topology.Connected.ClosedAttachments
import Submission.DG.Topology.Manifold.ImmersionRange

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ProperMap/HalfCylinder.lean ======
section


set_option autoImplicit false
open Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Topology

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

theorem uniform_scalar_divergence_of_isProperMap
    (R : M → ℝ) (hcompact : ∀ B : ℝ, IsCompact {x : M | R x ≤ B})
    (f : N × ℝ≥0 → M) (hf : IsProperMap f) (B : ℝ) :
    ∃ T : ℝ≥0, ∀ (x : N) (t : ℝ≥0), T ≤ t → B < R (f (x, t)) := by
  have hK : IsCompact (f ⁻¹' {x : M | R x ≤ B}) := hf.isCompact_preimage (hcompact B)
  obtain ⟨T, hT⟩ := hK.bddAbove_image
    (continuous_subtype_val.comp continuous_snd).continuousOn
  let U : ℝ≥0 := ⟨max T 0 + 1, by positivity⟩
  refine ⟨U, ?_⟩
  intro x t ht
  by_contra h
  have hx : (x, t) ∈ f ⁻¹' {x : M | R x ≤ B} := not_lt.mp h
  have hu : t.val ≤ T := hT ⟨(x, t), hx, rfl⟩
  have htu : max T 0 + 1 ≤ t.val := ht
  linarith [le_max_left T 0]

theorem isProperMap_of_uniform_scalar_divergence
    [CompactSpace N] [T2Space M] [CompactlyCoherentSpace M]
    (R : M → ℝ) (hR : UpperSemicontinuous R) (f : N × ℝ≥0 → M) (hf : Continuous f)
    (hdiv : ∀ B : ℝ, ∃ T : ℝ≥0, ∀ (x : N) (t : ℝ≥0), T ≤ t → B < R (f (x, t))) :
    IsProperMap f := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hf, ?_⟩
  intro K hK
  obtain ⟨B, hB⟩ := (hR.upperSemicontinuousOn K).bddAbove_of_isCompact hK
  obtain ⟨T, hT⟩ := hdiv B
  apply (isCompact_univ.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T))).of_isClosed_subset
    (hK.isClosed.preimage hf)
  intro z hz
  refine ⟨mem_univ _, zero_le, ?_⟩
  by_contra h
  have hbound := hB ⟨f z, hz, rfl⟩
  exact (not_lt_of_ge hbound) (hT z.1 z.2 (not_le.mp h).le)

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

theorem closure_image_positive_half_cylinder_of_isProperMap
    (f : N × ℝ≥0 → M) (hf : IsProperMap f) :
    closure (f '' (univ ×ˢ Ioi (0 : ℝ≥0))) = range f := by
  rw [hf.isClosedMap.closure_image_eq_of_continuous hf.continuous,
    closure_prod_eq, closure_univ, closure_Ioi]
  have hnonneg : Ici (0 : ℝ≥0) = univ := by
    apply eq_univ_of_forall
    intro t
    exact t.property
  rw [hnonneg, univ_prod_univ, image_univ]

omit [TopologicalSpace N] [TopologicalSpace M] in
theorem range_sdiff_image_positive_half_cylinder
    (f : N × ℝ≥0 → M) (hf : Function.Injective f) :
    range f \ f '' (univ ×ˢ Ioi (0 : ℝ≥0)) = range (fun x => f (x, 0)) := by
  ext y
  constructor
  · rintro ⟨⟨⟨x, t⟩, rfl⟩, hy⟩
    have ht : t = 0 := by
      by_contra h
      exact hy ⟨(x, t), ⟨mem_univ _, lt_of_le_of_ne zero_le (Ne.symm h)⟩, rfl⟩
    exact ⟨x, by rw [ht]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨mem_range_self (x, 0), ?_⟩
    rintro ⟨⟨z, t⟩, ht, heq⟩
    have hz := congrArg Prod.snd (hf heq)
    exact ht.2.ne' hz

end DifferentialGeometry.Topology


set_option autoImplicit false

open Set
open scoped NNReal

namespace DifferentialGeometry.Topology

def halfCylinderHomeomorphProdNNReal (N : Type*) [TopologicalSpace N] :
    {p : N × ℝ // 0 ≤ p.2} ≃ₜ N × ℝ≥0 where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun p := ⟨(p.1, p.2), p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.fst.prodMk
    (continuous_subtype_val.snd.subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

variable {N M : Type*}

theorem range_half_cylinder_eq_image (f : N × ℝ → M) :
    range (fun p : {p : N × ℝ // 0 ≤ p.2} => f p.1) =
      f '' (univ ×ˢ Ici (0 : ℝ)) := by
  ext y
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp.2⟩, rfl⟩

theorem uniform_scalar_divergence_nnreal_iff (R : M → ℝ) (f : N × ℝ → M) (B : ℝ) :
    (∃ T : ℝ≥0, ∀ (x : N) (t : ℝ≥0), T ≤ t → B < R (f (x, t))) ↔
      ∃ T : ℝ, ∀ (x : N) (t : ℝ), T ≤ t → B < R (f (x, t)) := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, ?_⟩
    intro x t ht
    exact hT x ⟨t, T.property.trans ht⟩ ht
  · rintro ⟨T, hT⟩
    refine ⟨⟨max T 0, le_max_right T 0⟩, ?_⟩
    intro x t ht
    exact hT x t ((le_max_left T 0).trans ht)

variable [TopologicalSpace N] [TopologicalSpace M]

theorem isProperMap_half_cylinder_iff (f : N × ℝ → M) :
    IsProperMap (fun p : {p : N × ℝ // 0 ≤ p.2} => f p.1) ↔
      IsProperMap (fun p : N × ℝ≥0 => f (p.1, p.2)) := by
  constructor
  · intro hf
    exact hf.comp (halfCylinderHomeomorphProdNNReal N).symm.isProperMap
  · intro hf
    exact hf.comp (halfCylinderHomeomorphProdNNReal N).isProperMap

theorem uniform_scalar_divergence_of_isProperMap_half_cylinder
    (R : M → ℝ) (hcompact : ∀ B : ℝ, IsCompact {x : M | R x ≤ B})
    (f : N × ℝ → M) (hf : IsProperMap (fun p : {p : N × ℝ // 0 ≤ p.2} => f p.1))
    (B : ℝ) :
    ∃ T : ℝ, ∀ (x : N) (t : ℝ), T ≤ t → B < R (f (x, t)) := by
  exact (uniform_scalar_divergence_nnreal_iff R f B).mp
    (uniform_scalar_divergence_of_isProperMap R hcompact
      (fun p : N × ℝ≥0 => f (p.1, p.2)) ((isProperMap_half_cylinder_iff f).mp hf) B)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/ProperMap/HalfCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/Compactness/ComplementCore.lean ======
section


set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem isCompact_compl_iUnion_of_compact_remainders
    {M ι : Type*} [TopologicalSpace M] [Finite ι]
    (K : Set M) (hK : IsCompact K) (U E : ι → Set M)
    (hU : ∀ i, IsOpen (U i)) (hboundary : ∀ i, IsCompact (E i \ U i))
    (hcover : K ∪ ⋃ i, E i = univ) : IsCompact (⋃ i, U i)ᶜ := by
  have hclosed : IsClosed (⋃ i, U i)ᶜ := (isOpen_iUnion hU).isClosed_compl
  apply IsCompact.of_isClosed_subset (hK.union (isCompact_iUnion hboundary)) hclosed
  intro x hx
  have hxfull : x ∈ K ∪ ⋃ i, E i := hcover.symm ▸ mem_univ x
  rcases hxfull with hxK | hxE
  · exact Or.inl hxK
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxE
    exact Or.inr (mem_iUnion.mpr ⟨i, hxi, fun h => hx (mem_iUnion.mpr ⟨i, h⟩)⟩)

theorem compl_iUnion_inter_of_pairwise_disjoint
    {M ι : Type*} (U E : ι → Set M)
    (hsub : ∀ i, U i ⊆ E i) (hdis : Pairwise (fun i j => Disjoint (E i) (E j))) (i : ι) :
    (⋃ j, U j)ᶜ ∩ E i = E i \ U i := by
  classical
  ext x
  constructor
  · intro hx
    exact ⟨hx.2, fun h => hx.1 (mem_iUnion.mpr ⟨i, h⟩)⟩
  · intro hx
    refine ⟨?_, hx.1⟩
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    by_cases hji : j = i
    · exact hx.2 (hji ▸ hj)
    · exact disjoint_left.mp (hdis hji) (hsub j hj) hx.1

theorem frontier_compl_iUnion_of_finite_disjoint_closures
    {M ι : Type*} [TopologicalSpace M] [Finite ι]
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hdis : Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j)))) :
    frontier (⋃ i, U i)ᶜ = ⋃ i, closure (U i) \ U i := by
  rw [frontier_compl, frontier, (isOpen_iUnion hU).interior_eq, closure_iUnion_of_finite]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
    exact mem_iUnion.mpr ⟨i, hi, fun h => hx.2 (mem_iUnion.mpr ⟨i, h⟩)⟩
  · intro hx
    obtain ⟨i, hxi, hxni⟩ := mem_iUnion.mp hx
    refine ⟨mem_iUnion.mpr ⟨i, hxi⟩, ?_⟩
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    by_cases hji : j = i
    · exact hxni (hji ▸ hj)
    · exact disjoint_left.mp (hdis hji) (subset_closure hj) hxi

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Compactness/ComplementCore.lean ======

-- ====== begin DifferentialGeometry/Topology/OpenPartialHomeomorph/LabelledCylinders.lean ======
section


set_option autoImplicit false

open Set

namespace OpenPartialHomeomorph

variable {N T M : Type*} [TopologicalSpace N] [TopologicalSpace T] [PartialOrder T]
  [OrderTopology T] [TopologicalSpace M]

theorem image_Icc_subset_interior_union_upper_boundary
    (e : OpenPartialHomeomorph (N × T) M) {a b : T} {W : Set M}
    (hsource : univ ×ˢ Icc a b ⊆ e.source)
    (hcontained : e '' (univ ×ˢ Icc a b) ⊆ W)
    (hlower : e '' (univ ×ˢ ({a} : Set T)) ⊆ interior W) :
    e '' (univ ×ˢ Icc a b) ⊆ interior W ∪ e '' (univ ×ˢ ({b} : Set T)) := by
  have hsub : (univ : Set N) ×ˢ Ioo a b ⊆ univ ×ˢ Icc a b :=
    prod_mono_right Ioo_subset_Icc_self
  have hopen : IsOpen (e '' (univ ×ˢ Ioo a b)) :=
    e.isOpen_image_of_subset_source (isOpen_univ.prod (isOpen_Ioo' a b)) (hsub.trans hsource)
  have hint : e '' (univ ×ˢ Ioo a b) ⊆ interior W :=
    interior_maximal ((image_mono hsub).trans hcontained) hopen
  rintro y ⟨⟨z, t⟩, ⟨_, ht⟩, rfl⟩
  rcases ht.1.eq_or_lt with h | h
  · exact Or.inl (hlower ⟨(z, t), ⟨mem_univ _, h.symm⟩, rfl⟩)
  · rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr ⟨(z, t), ⟨mem_univ _, h'⟩, rfl⟩
    · exact Or.inl (hint ⟨(z, t), ⟨mem_univ _, h, h'⟩, rfl⟩)

end OpenPartialHomeomorph

namespace DifferentialGeometry.Topology

private theorem disjoint_of_frontier_faces_at_max
    {M ι : Type*} [TopologicalSpace M]
    (label : ℕ → ι) (face : ℕ → ι → Set M) (band W : ℕ → Set M)
    (hunchanged : ∀ n i, label n ≠ i → face (n + 1) i = face n i)
    (hW : Monotone W)
    (hcontained : ∀ n, band n ⊆ W (n + 1))
    (hinter : ∀ n, band n ∩ W n = face n (label n))
    (hfrontier : ∀ n, face n (label n) ⊆ frontier (W n))
    (hfilled : ∀ n, face n (label n) ⊆ interior (W (n + 1)))
    (hexposed : ∀ n, band n ⊆ interior (W (n + 1)) ∪ face (n + 1) (label n))
    (a b : ℕ) (hne : label a ≠ label b)
    (hdisjoint : Disjoint (face (max a b) (label a)) (face (max a b) (label b))) :
    Disjoint (band a) (band b) := by
  have hprop (a b : ℕ) (hab : a + 1 ≤ b) :
      band a ⊆ interior (W b) ∪ face b (label a) := by
    induction b, hab using Nat.le_induction with
    | base => exact hexposed a
    | succ b hab ih =>
      intro x hx
      rcases ih hx with hx | hx
      · exact Or.inl (interior_mono (hW (Nat.le_succ b)) hx)
      · by_cases hba : label b = label a
        · exact Or.inl (hfilled b (by simpa only [hba] using hx))
        · exact Or.inr ((hunchanged b (label a) hba).symm ▸ hx)
  have hlt (a b : ℕ) (hab : a < b)
      (hd : Disjoint (face b (label a)) (face b (label b))) :
      Disjoint (band a) (band b) := by
    apply disjoint_left.mpr
    intro x hxa hxb
    have hxW : x ∈ W b := hW (Nat.succ_le_of_lt hab) (hcontained a hxa)
    have hxbface : x ∈ face b (label b) := hinter b ▸ ⟨hxb, hxW⟩
    rcases hprop a b (Nat.succ_le_of_lt hab) hxa with hxint | hxface
    · exact (hfrontier b hxbface).2 hxint
    · exact disjoint_left.mp hd hxface hxbface
  rcases lt_trichotomy a b with hab | hab | hab
  · exact hlt a b hab (by simpa only [max_eq_right hab.le] using hdisjoint)
  · exact (hne (congrArg label hab)).elim
  · exact (hlt b a hab (by simpa only [max_eq_left hab.le] using hdisjoint.symm)).symm

end DifferentialGeometry.Topology

namespace OpenPartialHomeomorph

open DifferentialGeometry.Topology

theorem disjoint_cylinder_images_of_disjoint_frontier_faces
    {N T M ι : Type*} [TopologicalSpace N] [TopologicalSpace T]
    [PartialOrder T] [OrderTopology T] [TopologicalSpace M] {c d : T}
    (label : ℕ → ι) (face : ℕ → ι → Set M)
    (P : ℕ → OpenPartialHomeomorph (N × T) M)
    (hsource : ∀ n, univ ×ˢ Icc c d ⊆ (P n).source)
    (hlower : ∀ n, P n '' (univ ×ˢ ({c} : Set T)) ⊆ face n (label n))
    (hupper : ∀ n, P n '' (univ ×ˢ ({d} : Set T)) ⊆ face (n + 1) (label n))
    (hunchanged : ∀ n i, label n ≠ i → face (n + 1) i = face n i)
    (W : ℕ → Set M) (hW : Monotone W)
    (hcontained : ∀ n, P n '' (univ ×ˢ Icc c d) ⊆ W (n + 1))
    (hinter : ∀ n, P n '' (univ ×ˢ Icc c d) ∩ W n = face n (label n))
    (hfrontier : ∀ n, face n (label n) ⊆ frontier (W n))
    (hfilled : ∀ n, face n (label n) ⊆ interior (W (n + 1)))
    (a b : ℕ) (hne : label a ≠ label b)
    (hdisjoint : Disjoint (face (max a b) (label a)) (face (max a b) (label b))) :
    Disjoint (P a '' (univ ×ˢ Icc c d)) (P b '' (univ ×ˢ Icc c d)) := by
  apply disjoint_of_frontier_faces_at_max label face
    (fun n => P n '' (univ ×ˢ Icc c d)) W hunchanged hW hcontained
    hinter hfrontier hfilled _ a b hne hdisjoint
  intro n
  exact ((P n).image_Icc_subset_interior_union_upper_boundary (hsource n)
    (hcontained n) ((hlower n).trans (hfilled n))).trans (union_subset_union_right _ (hupper n))

theorem disjoint_cylinder_images_of_distinct_labels
    {N T M ι : Type*} [TopologicalSpace N] [TopologicalSpace T]
    [PartialOrder T] [OrderTopology T] [TopologicalSpace M] {c d : T}
    (label : ℕ → ι) (face : ℕ → ι → Set M)
    (P : ℕ → OpenPartialHomeomorph (N × T) M)
    (hsource : ∀ n, univ ×ˢ Icc c d ⊆ (P n).source)
    (hlower : ∀ n, P n '' (univ ×ˢ ({c} : Set T)) ⊆ face n (label n))
    (hupper : ∀ n, P n '' (univ ×ˢ ({d} : Set T)) ⊆ face (n + 1) (label n))
    (hunchanged : ∀ n i, label n ≠ i → face (n + 1) i = face n i)
    (W : ℕ → Set M) (hW : Monotone W)
    (hcontained : ∀ n, P n '' (univ ×ˢ Icc c d) ⊆ W (n + 1))
    (hinter : ∀ n, P n '' (univ ×ˢ Icc c d) ∩ W n = face n (label n))
    (hfrontier : ∀ n, face n (label n) ⊆ frontier (W n))
    (hfilled : ∀ n, face n (label n) ⊆ interior (W (n + 1)))
    (hdisjoint : ∀ n, (range label).Pairwise (fun i j => Disjoint (face n i) (face n j)))
    (a b : ℕ) (hne : label a ≠ label b) :
    Disjoint (P a '' (univ ×ˢ Icc c d)) (P b '' (univ ×ˢ Icc c d)) := by
  apply disjoint_cylinder_images_of_disjoint_frontier_faces label face P hsource hlower hupper
    hunchanged W hW hcontained hinter hfrontier hfilled a b hne
  exact hdisjoint (max a b) (mem_range_self a) (mem_range_self b) hne

end OpenPartialHomeomorph
end
-- ====== end DifferentialGeometry/Topology/OpenPartialHomeomorph/LabelledCylinders.lean ======

-- ====== begin DifferentialGeometry/Topology/Combinatorics/FairEnumeration.lean ======
section


set_option autoImplicit false

namespace Countable

theorem exists_sequence_strictMono_fibers (ι : Sort*) [Countable ι] [Nonempty ι] :
    ∃ f : ℕ → ι, ∀ i, ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n, f (s n) = i := by
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  refine ⟨fun n => g (Nat.unpair n).1, ?_⟩
  intro i
  obtain ⟨k, hk⟩ := hg i
  refine ⟨Nat.pair k, fun _ _ h => Nat.pair_lt_pair_right k h, ?_⟩
  intro n
  simpa only [Nat.unpair_pair] using hk

theorem exists_sequence_cofinal_fibers (ι : Sort*) [Countable ι] [Nonempty ι] :
    ∃ f : ℕ → ι, ∀ i N, ∃ n, N ≤ n ∧ f n = i := by
  obtain ⟨f, hf⟩ := exists_sequence_strictMono_fibers ι
  refine ⟨f, ?_⟩
  intro i N
  obtain ⟨s, hs, heq⟩ := hf i
  exact ⟨s N, hs.id_le N, heq N⟩

end Countable

theorem Set.Countable.exists_sequence_cofinal_fibers {α : Type*} {s : Set α}
    (hs : s.Countable) (hne : s.Nonempty) :
    ∃ f : ℕ → α, Set.range f = s ∧ ∀ i ∈ s, ∀ N, ∃ n, N ≤ n ∧ f n = i := by
  let _ : Countable s := hs.to_subtype
  let _ : Nonempty s := hne.to_subtype
  obtain ⟨f, hf⟩ := _root_.Countable.exists_sequence_cofinal_fibers s
  refine ⟨fun n => (f n).val, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro i ⟨n, rfl⟩
      exact (f n).property
    · intro i hi
      obtain ⟨n, _, hn⟩ := hf ⟨i, hi⟩ 0
      exact ⟨n, congrArg Subtype.val hn⟩
  · intro i hi N
    obtain ⟨n, hN, hn⟩ := hf ⟨i, hi⟩ N
    exact ⟨n, hN, congrArg Subtype.val hn⟩
end
-- ====== end DifferentialGeometry/Topology/Combinatorics/FairEnumeration.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialBandCoverage.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]

theorem SpatialNeck.nonempty_at_of_mem_image_central_band
    {g : SmoothRiemannianMetric I3 M} {eps alpha : ℝ} {p : M}
    (nk : SpatialNeck g eps p) (hsmall : alpha < 1 / 11)
    (hreserve : 13000 * eps ≤ alpha) {x : M}
    (hx : x ∈ nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4)) :
    Nonempty (SpatialNeck g alpha x) := by
  obtain ⟨⟨u, t⟩, ⟨_, ht⟩, hxt⟩ := hx
  obtain ⟨out, _⟩ := nk.exists_at_coordinate (a := t) hsmall hreserve u (by
    rw [abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact ⟨hxt.symm ▸ out⟩

theorem nonempty_spatial_neck_of_subset_iUnion_central_bands
    {g : SmoothRiemannianMetric I3 M} {eps alpha : ℝ} {ι : Type*}
    (hsmall : alpha < 1 / 11) (hreserve : 13000 * eps ≤ alpha)
    (A : ι → Set M) (point : ι → M) (nk : ∀ i, SpatialNeck g eps (point i))
    (hcover : ∀ i, A i ⊆ (nk i).map '' (univ ×ˢ Icc (-4 : ℝ) 4))
    {U : Set M} (hU : U ⊆ ⋃ i, A i) :
    ∀ x ∈ U, Nonempty (SpatialNeck g alpha x) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hU hx)
  exact (nk i).nonempty_at_of_mem_image_central_band hsmall hreserve (hcover i hi)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialBandCoverage.lean ======

-- ====== begin DifferentialGeometry/Topology/Compactness/SublevelEscape.lean ======
section


open Set Filter

theorem tendsto_atTop_of_isCompact_sublevel
    {X L : Type*} [TopologicalSpace X] [LinearOrder L] {f : X → L}
    (hcompact : ∀ b : L, IsCompact {x | f x ≤ b}) :
    Tendsto f (cocompact X) atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(hcompact b).compl_mem_cocompact] with x hx
  exact le_of_not_ge hx
end
-- ====== end DifferentialGeometry/Topology/Compactness/SublevelEscape.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialBandEscape.lean ======
section


open Set Manifold Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

theorem tendsto_spatial_neck_midpoint_cocompact_of_avoids_earlier_band
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    [T2Space M] (g : SmoothRiemannianMetric I3 M) {eps : ℝ}
    (heps : eps ≤ 1 / 156000) (p : ℕ → M) (neck : ∀ n, SpatialNeck g eps (p n))
    (havoid : ∀ i j : ℕ, i < j →
      (neck j).map ((neck j).center, 3 / 2) ∉
        (neck i).map '' (univ ×ˢ Icc (1 : ℝ) 2)) :
    Tendsto (fun n => (neck n).map ((neck n).center, 3 / 2)) atTop (cocompact M) := by
  classical
  apply hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  by_contra h
  have hfreq : ∃ᶠ n in atTop, (neck n).map ((neck n).center, 3 / 2) ∈ K := by
    simpa only [not_eventually, mem_compl_iff, not_not] using h
  obtain ⟨s, hs, hmem⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨i, j, hij, hj⟩ := exists_spatial_neck_unit_band_return_in_compact g hK heps
    (fun n => p (s n)) (fun n => neck (s n)) hmem
  exact havoid (s i) (s j) (hs hij) hj

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialBandEscape.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialScalarEscape.lean ======
section


open Set Manifold Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I3 M} {eps : ℝ}

theorem tendsto_spatial_neck_center_scalar_atTop_of_midpoint_cocompact
    (p : ℕ → M) (neck : ∀ n, SpatialNeck g eps (p n))
    (hcompact : ∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B})
    (hescape : Tendsto (fun n => (neck n).map ((neck n).center, 3 / 2))
      atTop (cocompact M)) :
    Tendsto (fun n => metricScalarAt g (p n)) atTop atTop := by
  have hmid : Tendsto (fun n => metricScalarAt g
      ((neck n).map ((neck n).center, 3 / 2))) atTop atTop :=
    (tendsto_atTop_of_isCompact_sublevel hcompact).comp hescape
  have hbound (n : ℕ) : metricScalarAt g ((neck n).map ((neck n).center, 3 / 2)) ≤
      (1 + 4323 * eps) * metricScalarAt g (p n) := by
    have hinv : (3 / 2 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (neck n).eps_pos).mpr (by linarith [(neck n).eps_small])
    have hsrc : ((neck n).center, 3 / 2) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ :=
      ⟨mem_univ _, by constructor <;> linarith⟩
    exact ((neck n).scalar_bounds_on_image_window ⟨_, hsrc, rfl⟩).2
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [hmid.eventually_ge_atTop ((1 + 4323 * eps) * B)] with n hn
  have hpos : 0 < 1 + 4323 * eps := by linarith [(neck n).eps_pos]
  exact (mul_le_mul_iff_right₀ hpos).mp (hn.trans (hbound n))

theorem eventually_disjoint_spatial_neck_window_of_center_scalar_tendsto_atTop
    (hsmall : 4323 * eps < 1) (p : ℕ → M) (neck : ∀ n, SpatialNeck g eps (p n))
    (hscalar : Tendsto (fun n => metricScalarAt g (p n)) atTop atTop)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ n in atTop, Disjoint K ((neck n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (metricScalar_smooth g).continuous.continuousOn
  have hpos : 0 < 1 - 4323 * eps := by linarith
  filter_upwards [hscalar.eventually_ge_atTop ((B + 1) / (1 - 4323 * eps))] with n hn
  apply disjoint_left.mpr
  intro y hyK hy
  have hl := ((neck n).scalar_bounds_on_image_window hy).1
  have hlo : B + 1 ≤ (1 - 4323 * eps) * metricScalarAt g (p n) := by
    have h := (div_le_iff₀ hpos).mp hn
    simpa only [mul_comm] using h
  have hup := hB ⟨y, hyK, rfl⟩
  linarith

theorem eventually_disjoint_spatial_neck_window_of_midpoint_avoids_earlier_band
    (heps : eps ≤ 1 / 156000) (p : ℕ → M) (neck : ∀ n, SpatialNeck g eps (p n))
    (hcompact : ∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B})
    (havoid : ∀ i j : ℕ, i < j →
      (neck j).map ((neck j).center, 3 / 2) ∉
        (neck i).map '' (univ ×ˢ Icc (1 : ℝ) 2))
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ n in atTop, Disjoint K ((neck n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) := by
  apply eventually_disjoint_spatial_neck_window_of_center_scalar_tendsto_atTop
    (by linarith) p neck _ hK
  exact tendsto_spatial_neck_center_scalar_atTop_of_midpoint_cocompact p neck hcompact
    (tendsto_spatial_neck_midpoint_cocompact_of_avoids_earlier_band g heps p neck havoid)

theorem eventually_disjoint_spatial_neck_central_band_of_midpoint_avoids_earlier_band
    (heps : eps ≤ 1 / 156000) (p : ℕ → M) (neck : ∀ n, SpatialNeck g eps (p n))
    (hcompact : ∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B})
    (havoid : ∀ i j : ℕ, i < j →
      (neck j).map ((neck j).center, 3 / 2) ∉
        (neck i).map '' (univ ×ˢ Icc (1 : ℝ) 2))
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ n in atTop, Disjoint K ((neck n).map '' (univ ×ˢ Icc (-4 : ℝ) 4)) := by
  filter_upwards [eventually_disjoint_spatial_neck_window_of_midpoint_avoids_earlier_band
    heps p neck hcompact havoid hK] with n hn
  apply hn.mono_right
  apply image_mono
  rintro ⟨q, t⟩ ⟨hq, ht⟩
  have hinv : (4 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) (neck n).eps_pos).mpr (by linarith)
  exact ⟨hq, by constructor <;> linarith [ht.1, ht.2]⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialScalarEscape.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/InfiniteSlabProduct.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Topology.Manifold

private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactlyCoherentSpace M]

theorem exists_proper_smooth_product_of_slabs_eq_on_first_slab
    (P : ℕ → PartialDiffeomorph IC I (S2 × ℝ) M ∞)
    (η : ℕ → S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P n).source)
    (hseam : ∀ n z, P (n + 1) (z, 0) = P n (η n z, 1))
    (hadjacent : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
      P (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1) = P n '' (univ ×ˢ ({1} : Set ℝ)))
    (hseparated : ∀ m n : ℕ, m + 1 < n →
      Disjoint (P m '' (univ ×ˢ Icc (0 : ℝ) 1)) (P n '' (univ ×ˢ Icc (0 : ℝ) 1)))
    (hescape : ∀ K : Set M, IsCompact K → ∀ᶠ n in atTop,
      Disjoint (P n '' (univ ×ˢ Icc (0 : ℝ) 1)) K) :
    ∃ Θ : S2 × ℝ → M,
      ContMDiffOn IC I ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      IsProperMap (fun z : S2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
      (let U : TopologicalSpace.Opens (S2 × ℝ) :=
        ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
       IsSmoothEmbedding IC I ∞ (fun z : U => Θ z)) ∧
      Θ '' (univ ×ˢ Ici (0 : ℝ)) = ⋃ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ (z, t) = P 0 (z, t)) ∧
      ∀ n : ℕ, Θ '' (univ ×ˢ Icc (n : ℝ) ((n : ℝ) + 1)) =
        P n '' (univ ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨Q, hQ0, hQs, hQi, hQu, hQseam⟩ :=
    exists_compatible_slab_parametrizations P η hsource hseam hadjacent
  have hQface (n) : Q n '' (univ ×ˢ ({1} : Set ℝ)) =
      P n '' (univ ×ˢ ({1} : Set ℝ)) := by
    obtain ⟨μ, hμ⟩ := hQu n
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, hzx⟩
      have : t = 1 := ht
      subst t
      exact ⟨(μ z, 1), ⟨mem_univ _, rfl⟩, (hμ z).symm.trans hzx⟩
    · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, hzx⟩
      have : t = 1 := ht
      subst t
      refine ⟨(μ.symm z, 1), ⟨mem_univ _, rfl⟩, (hμ _).trans ?_⟩
      exact (congrArg (fun q => P n (q, 1))
        (show μ (μ.symm z) = z from μ.apply_symm_apply z)).trans hzx
  have hQa (n) : Q n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
      Q (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1) = Q n '' (univ ×ˢ ({1} : Set ℝ)) := by
    rw [hQi, hQi, hQface]
    exact hadjacent n
  have hQsep (m n : ℕ) (hmn : m + 1 < n) :
      Disjoint (Q m '' (univ ×ˢ Icc (0 : ℝ) 1)) (Q n '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
    rw [hQi, hQi]
    exact hseparated m n hmn
  have hQesc (K : Set M) (hK : IsCompact K) : ∀ᶠ n in atTop,
      Disjoint (Q n '' (univ ×ˢ Icc (0 : ℝ) 1)) K := by
    simpa only [hQi] using hescape K hK
  obtain ⟨hproper, _, hrange, hbase, hstrip⟩ :=
    isProperMap_product_of_compatible_slabs Q hQs hQseam hQa hQsep hQesc
  let Θ := productChartMap (fun n => Q n)
  refine ⟨Θ, contMDiffOn_productChartMap_nonnegative Q hQs hQseam,
    productChartMap_injOn Q hQs hQa hQsep, hproper,
    isSmoothEmbedding_productChartMap_interior Q hQs hQseam hQa hQsep, ?_, ?_, ?_⟩
  · have heq : Θ '' (univ ×ˢ Ici (0 : ℝ)) = range (halfCylinderProductMap (fun n => Q n)) := by
      ext x
      constructor
      · rintro ⟨⟨z, t⟩, ht, htx⟩
        exact ⟨(z, ⟨t, ht.2⟩), htx⟩
      · rintro ⟨⟨z, t⟩, htx⟩
        exact ⟨(z, t.val), ⟨mem_univ _, t.property⟩, htx⟩
    rw [heq, hrange]
    simp only [hQi]
  · intro z t ht
    have h := hstrip 0 z t ht
    simpa only [halfCylinderProductMap, Nat.cast_zero, zero_add, hQ0, Θ] using h
  · intro n
    rw [← hQi n]
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ht, htx⟩
      have htt : t - (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
      have he := hstrip n z (t - n) htt
      have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans ht.2.1
      change Θ (z, (n : ℝ) + (t - n)) = Q n (z, t - n) at he
      rw [add_sub_cancel] at he
      exact ⟨(z, t - n), ⟨mem_univ _, htt⟩, he.symm.trans htx⟩
    · rintro ⟨⟨z, t⟩, ht, htx⟩
      exact ⟨(z, (n : ℝ) + t), ⟨mem_univ _, by linarith [ht.2.1], by linarith [ht.2.2]⟩,
        (hstrip n z t ht.2).trans htx⟩


theorem exists_proper_smooth_product_of_slabs
    (P : ℕ → PartialDiffeomorph IC I (S2 × ℝ) M ∞)
    (η : ℕ → S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P n).source)
    (hseam : ∀ n z, P (n + 1) (z, 0) = P n (η n z, 1))
    (hadjacent : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
      P (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1) = P n '' (univ ×ˢ ({1} : Set ℝ)))
    (hseparated : ∀ m n : ℕ, m + 1 < n →
      Disjoint (P m '' (univ ×ˢ Icc (0 : ℝ) 1)) (P n '' (univ ×ˢ Icc (0 : ℝ) 1)))
    (hescape : ∀ K : Set M, IsCompact K → ∀ᶠ n in atTop,
      Disjoint (P n '' (univ ×ˢ Icc (0 : ℝ) 1)) K) :
    ∃ Θ : S2 × ℝ → M,
      ContMDiffOn IC I ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      IsProperMap (fun z : S2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
      (let U : TopologicalSpace.Opens (S2 × ℝ) :=
        ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
       IsSmoothEmbedding IC I ∞ (fun z : U => Θ z)) ∧
      Θ '' (univ ×ˢ Ici (0 : ℝ)) = ⋃ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z, Θ (z, 0) = P 0 (z, 0)) ∧
      ∀ n : ℕ, Θ '' (univ ×ˢ Icc (n : ℝ) ((n : ℝ) + 1)) =
        P n '' (univ ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨Theta, hsmooth, hinj, hproper, hembed, hrange, hfirst, hstrip⟩ :=
    exists_proper_smooth_product_of_slabs_eq_on_first_slab P η
      hsource hseam hadjacent hseparated hescape
  exact ⟨Theta, hsmooth, hinj, hproper, hembed, hrange,
    fun z => hfirst z 0 ⟨le_rfl, zero_le_one⟩, hstrip⟩

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/InfiniteSlabProduct.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/ProperSlabEnd.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

theorem exists_proper_neck_product_of_fresh_slabs_eq_on_first_slab
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    [T2Space M] [CompactlyCoherentSpace M]
    (g : SmoothRiemannianMetric I3 M) {eps : ℝ} (heps : eps ≤ 1 / 156000)
    (p : ℕ → M) (neck : ∀ n, SpatialNeck g eps (p n))
    (hcompact : ∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B})
    (P : ℕ → PartialDiffeomorph IC I3 Cylinder M ∞)
    (η : ℕ → Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2)
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P n).source)
    (hseam : ∀ n z, P (n + 1) (z, 0) = P n (η n z, 1))
    (hadjacent : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
      P (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1) = P n '' (univ ×ˢ ({1} : Set ℝ)))
    (hseparated : ∀ m n : ℕ, m + 1 < n →
      Disjoint (P m '' (univ ×ˢ Icc (0 : ℝ) 1)) (P n '' (univ ×ˢ Icc (0 : ℝ) 1)))
    (hcontrolled : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      (neck n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hband : ∀ n, (neck n).map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆
      P n '' (univ ×ˢ Icc (0 : ℝ) 1))
 :
    ∃ Θ : Cylinder → M,
      ContMDiffOn IC I3 ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
      (let U : TopologicalSpace.Opens Cylinder :=
        ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
       IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ z)) ∧
      Θ '' (univ ×ˢ Ici (0 : ℝ)) = ⋃ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ (z, t) = P 0 (z, t)) ∧
      (∀ n : ℕ, Θ '' (univ ×ˢ Icc (n : ℝ) ((n : ℝ) + 1)) =
        P n '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
      ∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
        T ≤ t → B < metricScalarAt g (Θ (z, t.val)) := by
  have havoid (i j : ℕ) (hij : i < j) :
      (neck j).map ((neck j).center, 3 / 2) ∉ P i '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    let x := (neck j).map ((neck j).center, 3 / 2)
    have hlen : (2 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (neck j).eps_pos).mpr (by linarith)
    have hwindow : univ ×ˢ Ioo (1 : ℝ) 2 ⊆ (neck j).map.source := by
      intro z hz
      exact (neck j).domain ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    have hxo : IsOpen ((neck j).map '' (univ ×ˢ Ioo (1 : ℝ) 2)) :=
      (neck j).map.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (isOpen_univ.prod isOpen_Ioo) hwindow
    have hxint : x ∈ interior (P j '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
      apply mem_interior.mpr
      refine ⟨(neck j).map '' (univ ×ˢ Ioo (1 : ℝ) 2), ?_, hxo, ?_⟩
      · exact (image_mono (prod_mono_right Ioo_subset_Icc_self)).trans (hband j)
      · exact ⟨((neck j).center, 3 / 2), ⟨mem_univ _, by norm_num⟩, rfl⟩
    intro hxi
    by_cases hsucc : j = i + 1
    · subst j
      have hm := hadjacent i ▸ (show x ∈ P i '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
          P (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1) from ⟨hxi, interior_subset hxint⟩)
      obtain ⟨⟨z, t⟩, ⟨_, ht⟩, hz⟩ := hm
      have ht1 : t = 1 := ht
      subst t
      have hxface : x ∈ P (i + 1) '' (univ ×ˢ ({0} : Set ℝ)) := by
        refine ⟨((η i).symm z, 0), ⟨mem_univ _, rfl⟩, ?_⟩
        have he := hseam i ((η i).symm z)
        exact he.trans ((congrArg (fun q => P i (q, 1))
          (show η i ((η i).symm z) = z from (η i).apply_symm_apply z)).trans hz)
      have hclosed : IsClosed (P (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
        ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
          ((P (i + 1)).contMDiffOn_toFun.continuousOn.mono (hsource (i + 1)))).isClosed
      have hf := (P (i + 1)).toOpenPartialHomeomorph.image_frontier_of_subset_source
        (hsource (i + 1)) (isClosed_univ.prod isClosed_Icc) hclosed
      change P (i + 1) '' frontier (univ ×ˢ Icc (0 : ℝ) 1) =
        frontier (P (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) at hf
      rw [frontier_univ_prod_eq, frontier_Icc zero_le_one] at hf
      have hxfront : x ∈ frontier (P (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
        rw [← hf]
        exact image_mono (prod_mono_right (by intro a ha; exact Or.inl ha)) hxface
      exact hxfront.2 hxint
    · have hfar : i + 1 < j := by omega
      exact disjoint_left.mp (hseparated i j hfar) hxi (interior_subset hxint)
  have havoidband (i j : ℕ) (hij : i < j) :
      (neck j).map ((neck j).center, 3 / 2) ∉
        (neck i).map '' (univ ×ˢ Icc (1 : ℝ) 2) := fun h => havoid i j hij (hband i h)
  have hescape (K : Set M) (hK : IsCompact K) : ∀ᶠ n in atTop,
      Disjoint (P n '' (univ ×ˢ Icc (0 : ℝ) 1)) K := by
    filter_upwards [eventually_disjoint_spatial_neck_window_of_midpoint_avoids_earlier_band
      heps p neck hcompact havoidband hK] with n hn
    exact (hn.mono_right (hcontrolled n)).symm
  obtain ⟨Θ, hsmooth, hinj, hproper, hembed, hrange, hbase, hstrip⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_proper_smooth_product_of_slabs_eq_on_first_slab
      P η hsource hseam hadjacent hseparated hescape
  exact ⟨Θ, hsmooth, hinj, hproper, hembed, hrange, hbase, hstrip,
    fun B => DifferentialGeometry.Topology.uniform_scalar_divergence_of_isProperMap
      (metricScalarAt g) hcompact _ hproper B⟩


theorem exists_proper_neck_product_of_fresh_slabs
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    [T2Space M] [CompactlyCoherentSpace M]
    (g : SmoothRiemannianMetric I3 M) {eps : ℝ} (heps : eps ≤ 1 / 156000)
    (p : ℕ → M) (neck : ∀ n, SpatialNeck g eps (p n))
    (hcompact : ∀ B : ℝ, IsCompact {x : M | metricScalarAt g x ≤ B})
    (P : ℕ → PartialDiffeomorph IC I3 Cylinder M ∞)
    (η : ℕ → Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2)
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P n).source)
    (hseam : ∀ n z, P (n + 1) (z, 0) = P n (η n z, 1))
    (hadjacent : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
      P (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1) = P n '' (univ ×ˢ ({1} : Set ℝ)))
    (hseparated : ∀ m n : ℕ, m + 1 < n →
      Disjoint (P m '' (univ ×ˢ Icc (0 : ℝ) 1)) (P n '' (univ ×ˢ Icc (0 : ℝ) 1)))
    (hcontrolled : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      (neck n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hband : ∀ n, (neck n).map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆
      P n '' (univ ×ˢ Icc (0 : ℝ) 1))
 :
    ∃ Θ : Cylinder → M,
      ContMDiffOn IC I3 ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
      (let U : TopologicalSpace.Opens Cylinder :=
        ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
       IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ z)) ∧
      Θ '' (univ ×ˢ Ici (0 : ℝ)) = ⋃ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z, Θ (z, 0) = P 0 (z, 0)) ∧
      (∀ n : ℕ, Θ '' (univ ×ˢ Icc (n : ℝ) ((n : ℝ) + 1)) =
        P n '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
      ∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
        T ≤ t → B < metricScalarAt g (Θ (z, t.val)) := by
  obtain ⟨Theta, hsmooth, hinj, hproper, hembed, hrange, hfirst, hstrip, hscalar⟩ :=
    exists_proper_neck_product_of_fresh_slabs_eq_on_first_slab g heps p neck hcompact
      P η hsource hseam hadjacent hseparated hcontrolled hband
  exact ⟨Theta, hsmooth, hinj, hproper, hembed, hrange,
    fun z => hfirst z 0 ⟨le_rfl, zero_le_one⟩, hstrip, hscalar⟩


theorem scalar_le_on_first_slab_of_neck_product
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    [T2Space M] {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M}
    (nk : SpatialNeck g eps p)
    (P : PartialDiffeomorph IC I3 Cylinder M ∞) (Theta : Cylinder → M)
    (hfirst : ∀ z t, t ∈ Icc (0 : ℝ) 1 → Theta (z, t) = P (z, t))
    (hcontrolled : P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) :
    ∀ z t, t ∈ Icc (0 : ℝ) 1 →
      metricScalarAt g (Theta (z, t)) ≤ (1 + 4323 * eps) * metricScalarAt g p := by
  intro z t ht
  rw [hfirst z t ht]
  exact (nk.scalar_bounds_on_image_window (hcontrolled ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩)).2


theorem scalar_le_on_first_slab_of_original_base_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    [T2Space M] {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M}
    (nk : SpatialNeck g eps p) (P : PartialDiffeomorph IC I3 Cylinder M ∞)
    (Theta : Cylinder → M) (S : Set M) (hp : p ∈ S) (B : ℝ)
    (hB : ∀ x ∈ S, metricScalarAt g x ≤ B)
    (hfirst : ∀ z t, t ∈ Icc (0 : ℝ) 1 → Theta (z, t) = P (z, t))
    (hcontrolled : P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) :
    ∀ z t, t ∈ Icc (0 : ℝ) 1 →
      metricScalarAt g (Theta (z, t)) ≤ (1 + 4323 * eps) * B := by
  intro z t ht
  exact (scalar_le_on_first_slab_of_neck_product nk P Theta hfirst hcontrolled z t ht).trans
    (mul_le_mul_of_nonneg_left (hB p hp) (by have := nk.eps_pos; positivity))

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/ProperSlabEnd.lean ======

-- ====== begin DifferentialGeometry/Topology/Combinatorics/FiberEnumeration.lean ======
section


open Set

theorem Set.Finite.exists_strictMono_enumeration_fiber {I : Type*} {label : ℕ → I}
    (hfinite : (range label).Finite) :
    ∃ i : I, ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ n, label (s n) = i) ∧
      (∀ m, label m = i ↔ ∃ n, s n = m) ∧
      (∀ m, label m = i → s 0 ≤ m) ∧
      ∀ n m, s n < m → m < s (n + 1) → label m ≠ i := by
  let _ : Finite (range label) := hfinite.to_subtype
  obtain ⟨i, hi⟩ :=
    Finite.exists_infinite_fiber (fun n => (⟨label n, mem_range_self n⟩ : range label))
  have hinfinite : (Set.ofPred (fun m => label m = i.val)).Infinite := by
    have he : (fun n => (⟨label n, mem_range_self n⟩ : range label)) ⁻¹' {i} =
        Set.ofPred (fun m => label m = i.val) := by
      ext m
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, mem_ofPred]
    rw [← he]
    exact Set.infinite_coe_iff.mp hi
  let s := Nat.nth (fun m => label m = i.val)
  have hmono : StrictMono s := Nat.nth_strictMono hinfinite
  have hmem (n : ℕ) : label (s n) = i.val := Nat.nth_mem_of_infinite hinfinite n
  have hcover (m : ℕ) : label m = i.val ↔ ∃ n, s n = m := by
    change m ∈ Set.ofPred (fun m => label m = i.val) ↔ m ∈ range s
    rw [Nat.range_nth_of_infinite hinfinite]
  refine ⟨i.val, s, hmono, hmem, hcover, ?_, ?_⟩
  · intro m hm
    obtain ⟨n, rfl⟩ := (hcover m).mp hm
    exact hmono.monotone (Nat.zero_le n)
  · intro n m hnm hms hm
    exact hnm.not_ge (Nat.le_nth_of_lt_nth_succ hms hm)

theorem Finite.exists_strictMono_enumeration_fiber {I : Type*} [Finite I] (label : ℕ → I) :
    ∃ i : I, ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ n, label (s n) = i) ∧
      (∀ m, label m = i ↔ ∃ n, s n = m) ∧
      (∀ m, label m = i → s 0 ≤ m) ∧
      ∀ n m, s n < m → m < s (n + 1) → label m ≠ i :=
  (Set.toFinite (range label)).exists_strictMono_enumeration_fiber
end
-- ====== end DifferentialGeometry/Topology/Combinatorics/FiberEnumeration.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SurvivingSlabSelection.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E H N F G M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [CompactSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace G M] [T2Space M]
  {r : ℕ∞ω}

theorem exists_slab_sequence_of_infinite_updates
    (label : ℕ → ι) (i : ι) (hinfinite : {n | label n = i}.Infinite)
    (sphere : ℕ → ι → N → M)
    (hunchanged : ∀ n, label n ≠ i → sphere (n + 1) i = sphere n i)
    (P : ℕ → PartialDiffeomorph (I.prod 𝓘(ℝ)) J (N × ℝ) M r)
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P n).source)
    (μ : ℕ → Diffeomorph I I N N r)
    (hlower : ∀ n z, P n (z, 0) = sphere n (label n) z)
    (hupper : ∀ n z, P n (z, 1) = sphere (n + 1) (label n) (μ n z))
    (W : ℕ → Set M) (hW : Monotone W)
    (hcontained : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ W (n + 1))
    (hinter : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W n = range (sphere n (label n)))
    (hsphere_frontier : ∀ n, range (sphere n (label n)) ⊆ frontier (W n))
    (hfilled : ∀ n, range (sphere n (label n)) ⊆ interior (W (n + 1))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, label (s n) = i) ∧
      (∀ m, label m = i ↔ ∃ n, s n = m) ∧
      (∀ z, P (s 0) (z, 0) = sphere 0 i z) ∧
      (∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P (s n)).source) ∧
      (∀ n z, P (s (n + 1)) (z, 0) = P (s n) ((μ (s n)).symm z, 1)) ∧
      (∀ n, P (s n) '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
        P (s (n + 1)) '' (univ ×ˢ Icc (0 : ℝ) 1) =
        P (s n) '' (univ ×ˢ ({1} : Set ℝ))) ∧
      (∀ a b : ℕ, a + 1 < b →
        Disjoint (P (s a) '' (univ ×ˢ Icc (0 : ℝ) 1))
          (P (s b) '' (univ ×ˢ Icc (0 : ℝ) 1))) ∧
      (⋃ n, P (s n) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩ W 0 =
        range (sphere 0 i) ∩ W 0 := by
  obtain ⟨s, hmono, hlabel, hcover, _, _, hbase, hstates⟩ :=
    DifferentialGeometry.Topology.exists_strictMono_event_subsequence
      hinfinite (fun n => sphere n i) hunchanged
  have hpair (n : ℕ) (z : N) : P (s (n + 1)) (z, 0) =
      P (s n) ((μ (s n)).symm z, 1) := by
    rw [hlower, hupper, hlabel, hlabel]
    have hs := congrFun (hstates n) z
    exact hs.trans (congrArg (sphere (s n + 1) i)
      (show z = μ (s n) ((μ (s n)).symm z) from ((μ (s n)).apply_symm_apply z).symm))
  have hupper_range (n : ℕ) : P (s n) '' (univ ×ˢ ({1} : Set ℝ)) =
      range (sphere (s (n + 1)) (label (s (n + 1)))) := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, hz⟩
      have : t = 1 := ht
      subst t
      refine ⟨μ (s n) z, ?_⟩
      have he := hpair n (μ (s n) z)
      rw [hlower] at he
      have hmu : (μ (s n)).symm (μ (s n) z) = z := (μ (s n)).symm_apply_apply z
      exact he.trans ((congrArg (fun q => P (s n) (q, 1)) hmu).trans hz)
    · rintro ⟨z, hz⟩
      exact ⟨((μ (s n)).symm z, 1), ⟨mem_univ _, rfl⟩,
        (hpair n z).symm.trans ((hlower _ z).trans hz)⟩
  have hinitial : (⋃ n, P (s n) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩ W 0 =
      range (sphere 0 i) ∩ W 0 := by
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      refine ⟨?_, hxW⟩
      cases n with
      | zero =>
        have hxlow : x ∈ range (sphere (s 0) (label (s 0))) :=
          hinter _ ▸ ⟨hn, hW (Nat.zero_le _) hxW⟩
        simpa only [hlabel, hbase] using hxlow
      | succ n =>
        have hxlow : x ∈ range (sphere (s (n + 1)) (label (s (n + 1)))) :=
          hinter _ ▸ ⟨hn, hW (Nat.zero_le _) hxW⟩
        have hxup : x ∈ P (s n) '' (univ ×ˢ ({1} : Set ℝ)) :=
          hupper_range n ▸ hxlow
        obtain ⟨⟨z, t⟩, ⟨_, ht⟩, hz⟩ := hxup
        have ht1 : t = 1 := ht
        subst t
        have hzsource := hsource (s n) (show (z, (1 : ℝ)) ∈
          univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ _, by norm_num⟩)
        have hxold : x ∈ range (sphere (s n) (label (s n))) :=
          hinter _ ▸ ⟨⟨(z, 1), ⟨mem_univ _, by norm_num⟩, hz⟩,
            hW (Nat.zero_le _) hxW⟩
        obtain ⟨w, hw⟩ := hxold
        have hwsource := hsource (s n) (show (w, (0 : ℝ)) ∈
          univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ _, by norm_num⟩)
        have hEq : (z, (1 : ℝ)) = (w, 0) := (P (s n)).injOn hzsource hwsource
          (hz.trans ((hlower _ w).trans hw).symm)
        have hfalse : (1 : ℝ) = 0 := congrArg Prod.snd hEq
        exact (one_ne_zero hfalse).elim
    · rintro ⟨⟨z, hz⟩, hxW⟩
      refine ⟨mem_iUnion.mpr ⟨0, ?_⟩, hxW⟩
      refine ⟨(z, 0), ⟨mem_univ _, by norm_num⟩, ?_⟩
      rw [hlower, hlabel, hbase]
      exact hz
  refine ⟨s, hmono, hlabel, hcover, ?_, fun n => hsource _, hpair, ?_, ?_, hinitial⟩
  · intro z
    rw [hlower, hlabel]
    exact congrFun hbase z
  · intro n
    rw [hupper_range]
    apply Subset.antisymm
    · intro x hx
      have hinW : x ∈ W (s (n + 1)) :=
        hW (Nat.succ_le_of_lt (hmono (Nat.lt_succ_self n))) (hcontained _ hx.1)
      exact hinter _ ▸ ⟨hx.2, hinW⟩
    · intro x hx
      obtain ⟨z, hz⟩ := hx
      have hp : P (s n) ((μ (s n)).symm z, 1) = x :=
        (hpair n z).symm.trans ((hlower _ z).trans hz)
      exact ⟨⟨((μ (s n)).symm z, 1), ⟨mem_univ _, by norm_num⟩, hp⟩,
        ⟨(z, 0), ⟨mem_univ _, by norm_num⟩, (hlower _ z).trans hz⟩⟩
  · intro a b hab
    apply disjoint_left.mpr
    intro x hxA hxB
    have hsak : s a < s (a + 1) := hmono (Nat.lt_succ_self a)
    have hskb : s (a + 1) < s b := hmono hab
    have hxW : x ∈ W (s b) := hW (Nat.succ_le_of_lt (lt_trans hsak hskb)) (hcontained _ hxA)
    have hxSphere : x ∈ range (sphere (s b) (label (s b))) := hinter _ ▸ ⟨hxB, hxW⟩
    have hxfront := hsphere_frontier (s b) hxSphere
    have hfirst : x ∈ P (s a) '' (univ ×ˢ Icc (0 : ℝ) 1) := hxA
    by_cases hxint : x ∈ interior (P (s a) '' (univ ×ˢ Icc (0 : ℝ) 1))
    · exact hxfront.2 (interior_mono ((hcontained _).trans
        (hW (Nat.succ_le_of_lt (lt_trans hsak hskb)))) hxint)
    · have hxBfront : x ∈ frontier (P (s a) '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
        ⟨subset_closure hfirst, hxint⟩
      have hxsrc : ∃ q : N × ℝ, q ∈ univ ×ˢ ({0, 1} : Set ℝ) ∧ P (s a) q = x := by
        have hc : IsClosed (P (s a) '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
          ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
            ((P (s a)).contMDiffOn_toFun.continuousOn.mono (hsource _))).isClosed
        have hf := (P (s a)).toOpenPartialHomeomorph.image_frontier_of_subset_source
          (hsource (s a)) (isClosed_univ.prod isClosed_Icc) hc
        change P (s a) '' frontier (univ ×ˢ Icc (0 : ℝ) 1) =
          frontier (P (s a) '' (univ ×ˢ Icc (0 : ℝ) 1)) at hf
        rw [frontier_univ_prod_eq, frontier_Icc zero_le_one] at hf
        have hximage : x ∈ P (s a) '' (univ ×ˢ ({0, 1} : Set ℝ)) := hf.symm ▸ hxBfront
        exact hximage
      obtain ⟨⟨z, t⟩, ⟨_, ht⟩, hzx⟩ := hxsrc
      rcases ht with ht | ht
      · have : t = 0 := ht
        subst t
        have hxlow : x ∈ range (sphere (s a) (label (s a))) :=
          ⟨z, (hlower _ z).symm.trans hzx⟩
        exact hxfront.2 (interior_mono (hW (Nat.succ_le_of_lt (lt_trans hsak hskb)))
          (hfilled _ hxlow))
      · have : t = 1 := ht
        subst t
        have hxup : x ∈ range (sphere (s (a + 1)) (label (s (a + 1)))) :=
          hupper_range a ▸ ⟨(z, 1), ⟨mem_univ _, rfl⟩, hzx⟩
        exact hxfront.2 (interior_mono (hW (Nat.succ_le_of_lt hskb)) (hfilled _ hxup))

theorem exists_surviving_slab_sequence_of_finite_updates
    (label : ℕ → ι) (hlabels : (range label).Finite)
    (sphere : ℕ → ι → N → M)
    (hunchanged : ∀ n i, label n ≠ i → sphere (n + 1) i = sphere n i)
    (P : ℕ → PartialDiffeomorph (I.prod 𝓘(ℝ)) J (N × ℝ) M r)
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P n).source)
    (μ : ℕ → Diffeomorph I I N N r)
    (hlower : ∀ n z, P n (z, 0) = sphere n (label n) z)
    (hupper : ∀ n z, P n (z, 1) = sphere (n + 1) (label n) (μ n z))
    (W : ℕ → Set M) (hW : Monotone W)
    (hcontained : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ W (n + 1))
    (hinter : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W n = range (sphere n (label n)))
    (hsphere_frontier : ∀ n, range (sphere n (label n)) ⊆ frontier (W n))
    (hfilled : ∀ n, range (sphere n (label n)) ⊆ interior (W (n + 1))) :
    ∃ i : ι, ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, label (s n) = i) ∧
      (∀ z, P (s 0) (z, 0) = sphere 0 i z) ∧
      (∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P (s n)).source) ∧
      (∀ n z, P (s (n + 1)) (z, 0) = P (s n) ((μ (s n)).symm z, 1)) ∧
      (∀ n, P (s n) '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
        P (s (n + 1)) '' (univ ×ˢ Icc (0 : ℝ) 1) =
        P (s n) '' (univ ×ˢ ({1} : Set ℝ))) ∧
      (∀ a b : ℕ, a + 1 < b →
        Disjoint (P (s a) '' (univ ×ˢ Icc (0 : ℝ) 1))
          (P (s b) '' (univ ×ˢ Icc (0 : ℝ) 1))) ∧
      (⋃ n, P (s n) '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩ W 0 =
        range (sphere 0 i) ∩ W 0 := by
  obtain ⟨i, s, hmono, hlabel, _⟩ := hlabels.exists_strictMono_enumeration_fiber
  have hinfinite : {n | label n = i}.Infinite :=
    (Set.infinite_range_of_injective hmono.injective).mono (by
      rintro n ⟨m, rfl⟩
      exact hlabel m)
  obtain ⟨t, ht, hlabelt, _, hbase, hs, hseam, hadj, hsep, hinitial⟩ :=
    exists_slab_sequence_of_infinite_updates label i hinfinite sphere (fun n => hunchanged n i)
      P hsource μ hlower hupper W hW hcontained hinter hsphere_frontier hfilled
  exact ⟨i, t, ht, hlabelt, hbase, hs, hseam, hadj, hsep, hinitial⟩

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SurvivingSlabSelection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SelectedProperEnd.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

theorem exists_proper_neck_end_of_infinite_updates
    {M ι : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric I3 M) {eps : ℝ} (heps : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B})
    (label : ℕ → ι) (i : ι) (hinfinite : {n | label n = i}.Infinite)
    (sphere : ℕ → ι → Sphere 2 → M)
    (hunchanged : ∀ n, label n ≠ i → sphere (n + 1) i = sphere n i)
    (P : ℕ → PartialDiffeomorph IC I3 Cylinder M ∞)
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P n).source)
    (μ : ℕ → Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2)
    (hlower : ∀ n z, P n (z, 0) = sphere n (label n) z)
    (hupper : ∀ n z, P n (z, 1) = sphere (n + 1) (label n) (μ n z))
    (W : ℕ → Set M) (hW : Monotone W)
    (hcontained : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ W (n + 1))
    (hinter : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W n = range (sphere n (label n)))
    (hsphere : ∀ n, range (sphere n (label n)) ⊆ frontier (W n))
    (hfilled : ∀ n, range (sphere n (label n)) ⊆ interior (W (n + 1)))
    (point : ℕ → M) (neck : ∀ n, SpatialNeck g eps (point n))
    (hcontrolled : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      (neck n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hband : ∀ n, (neck n).map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆
      P n '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, label (s n) = i) ∧
      (∀ m, label m = i ↔ ∃ n, s n = m) ∧
      ∃ Θ : Cylinder → M,
        ContMDiffOn IC I3 ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
        InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
        IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
        (let U : TopologicalSpace.Opens Cylinder :=
          ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
         IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ z)) ∧
        Θ '' (univ ×ˢ Ici (0 : ℝ)) = ⋃ n, P (s n) '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
        Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ W 0 = range (sphere 0 i) ∩ W 0 ∧
        (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ (z, t) = P (s 0) (z, t)) ∧
        (∀ z, Θ (z, 0) = sphere 0 i z) ∧
        ∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
          T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ (z, t.val)) := by
  obtain ⟨s, hmono, hlabel, hcover, hbase, hs, hseam, hadj, hsep, hinitial⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_slab_sequence_of_infinite_updates
      label i hinfinite sphere hunchanged P hsource μ hlower hupper W hW
        hcontained hinter hsphere hfilled
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ThreeSpace M
  obtain ⟨Θ, hsm, hi, hp, he, hr, hb, _, hscalar⟩ :=
    exists_proper_neck_product_of_fresh_slabs_eq_on_first_slab g heps
      (fun n => point (s n)) (fun n => neck (s n))
      hcompact (fun n => P (s n)) (fun n => (μ (s n)).symm) hs hseam hadj hsep
      (fun n => hcontrolled (s n)) (fun n => hband (s n))
  refine ⟨s, hmono, hlabel, hcover, Θ, hsm, hi, hp, he, hr, ?_, hb, ?_, hscalar⟩
  · rw [hr]
    exact hinitial
  intro z
  exact (hb z 0 ⟨le_rfl, zero_le_one⟩).trans (hbase z)

theorem exists_proper_neck_end_of_finite_updates
    {M ι : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric I3 M) {eps : ℝ} (heps : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B})
    (label : ℕ → ι) (hlabels : (range label).Finite)
    (sphere : ℕ → ι → Sphere 2 → M)
    (hunchanged : ∀ n i, label n ≠ i → sphere (n + 1) i = sphere n i)
    (P : ℕ → PartialDiffeomorph IC I3 Cylinder M ∞)
    (hsource : ∀ n, univ ×ˢ Icc (0 : ℝ) 1 ⊆ (P n).source)
    (μ : ℕ → Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2)
    (hlower : ∀ n z, P n (z, 0) = sphere n (label n) z)
    (hupper : ∀ n z, P n (z, 1) = sphere (n + 1) (label n) (μ n z))
    (W : ℕ → Set M) (hW : Monotone W)
    (hcontained : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ W (n + 1))
    (hinter : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W n = range (sphere n (label n)))
    (hsphere : ∀ n, range (sphere n (label n)) ⊆ frontier (W n))
    (hfilled : ∀ n, range (sphere n (label n)) ⊆ interior (W (n + 1)))
    (point : ℕ → M) (neck : ∀ n, SpatialNeck g eps (point n))
    (hcontrolled : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      (neck n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hband : ∀ n, (neck n).map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆
      P n '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    ∃ i : ι, ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, label (s n) = i) ∧
      ∃ Θ : Cylinder → M,
        ContMDiffOn IC I3 ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
        InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
        IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
        (let U : TopologicalSpace.Opens Cylinder :=
          ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
         IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ z)) ∧
        Θ '' (univ ×ˢ Ici (0 : ℝ)) = ⋃ n, P (s n) '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
        Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ W 0 = range (sphere 0 i) ∩ W 0 ∧
        (∀ z, Θ (z, 0) = sphere 0 i z) ∧
        ∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
          T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ (z, t.val)) := by
  obtain ⟨i, s, hmono, hlabel, _⟩ := hlabels.exists_strictMono_enumeration_fiber
  have hinfinite : {n | label n = i}.Infinite :=
    (Set.infinite_range_of_injective hmono.injective).mono (by
      rintro n ⟨m, rfl⟩
      exact hlabel m)
  obtain ⟨t, ht, hlabelt, _, Θ, hsm, hi, hp, he, hr, hinitial, _, hb, hscalar⟩ :=
    exists_proper_neck_end_of_infinite_updates g heps hcompact label i hinfinite sphere
      (fun n => hunchanged n i) P hsource μ hlower hupper W hW hcontained hinter hsphere hfilled
      point neck hcontrolled hband
  exact ⟨i, t, ht, hlabelt, Θ, hsm, hi, hp, he, hr, hinitial, hb, hscalar⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SelectedProperEnd.lean ======

-- ====== begin DifferentialGeometry/Topology/Order/AntitoneSteps.lean ======
section


set_option autoImplicit false

namespace Antitone

variable {α : Type*} [Preorder α] [WellFoundedLT α]

theorem exists_forall_ge_of_or_succ_lt {f : ℕ → α} (hf : Antitone f)
    {P : ℕ → Prop} (hstep : ∀ n, P n ∨ f (n + 1) < f n) :
    ∃ N : ℕ, ∀ n, N ≤ n → P n := by
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition'
    (α := OrderDual α) (⟨f, hf⟩ : ℕ →o OrderDual α)
  refine ⟨N, ?_⟩
  intro n hn
  rcases hstep n with h | h
  · exact h
  · have hbad : f (n + 1) < f N := h.trans_le (hf hn)
    exact (hN (n + 1) (hn.trans (Nat.le_succ n)) hbad).elim

end Antitone

namespace DifferentialGeometry.Topology


theorem exists_eventually_eq_of_antitone_surviving
    {ι : Type*} {alive active : ℕ → Set ι}
    (hfinite : (alive 0).Finite) (halive : Antitone alive)
    (hactive : ∀ n, active n ⊆ alive n)
    (hsurvive : ∀ n, active n ∩ alive (n + 1) ⊆ active (n + 1)) :
    ∃ N : ℕ, ∀ n, N ≤ n → alive n = alive N ∧ active n = active N := by
  have hinactive : Antitone (fun n => alive n \ active n) := by
    apply antitone_nat_of_succ_le
    intro n x hx
    exact ⟨halive (Nat.le_succ n) hx.1, fun h => hx.2 (hsurvive n ⟨h, hx.1⟩)⟩
  let f (n : ℕ) : {s : Set ι // s.Finite} :=
    ⟨alive n, hfinite.subset (halive (Nat.zero_le n))⟩
  let g (n : ℕ) : {s : Set ι // s.Finite} :=
    ⟨alive n \ active n, (f n).property.subset Set.sdiff_subset⟩
  have hf : Antitone f := fun _ _ h => halive h
  have hg : Antitone g := fun _ _ h => hinactive h
  obtain ⟨N₁, hN₁⟩ := WellFoundedLT.antitone_chain_condition hf
  obtain ⟨N₂, hN₂⟩ := WellFoundedLT.antitone_chain_condition hg
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have ha : alive n = alive (max N₁ N₂) :=
    congrArg Subtype.val ((hN₁ n ((le_max_left _ _).trans hn)).symm.trans
      (hN₁ _ (le_max_left _ _)))
  have hi : alive n \ active n = alive (max N₁ N₂) \ active (max N₁ N₂) :=
    congrArg Subtype.val ((hN₂ n ((le_max_right _ _).trans hn)).symm.trans
      (hN₂ _ (le_max_right _ _)))
  refine ⟨ha, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    by_contra hxn
    exact (hi.symm ▸ ⟨ha ▸ hactive n hx, hxn⟩ : x ∈ alive n \ active n).2 hx
  · intro x hx
    by_contra hxn
    exact (hi ▸ ⟨ha.symm ▸ hactive _ hx, hxn⟩ :
      x ∈ alive (max N₁ N₂) \ active (max N₁ N₂)).2 hx


end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Order/AntitoneSteps.lean ======

-- ====== begin DifferentialGeometry/Topology/Compactness/FrontierSurvival.lean ======
section


set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Topology

theorem frontier_nonempty_of_compact_nonempty
    {M : Type*} [TopologicalSpace M] [PreconnectedSpace M] [NoncompactSpace M]
    {W : Set M} (hW : IsCompact W) (hne : W.Nonempty) : (frontier W).Nonempty := by
  by_contra h
  have hfront : frontier W = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have hfull : W = univ := (isClopen_iff_frontier_eq_empty.mpr hfront).eq_univ hne
  exact noncompact_univ (X := M) (by simpa only [hfull] using hW)

theorem exists_stable_nonempty_frontier_labels
    {M ι : Type*} [TopologicalSpace M] [PreconnectedSpace M] [NoncompactSpace M]
    (W : ℕ → Set M) (alive : ℕ → Set ι) (sphere : ℕ → ι → Set M)
    (hW : ∀ n, IsCompact (W n)) (hne : ∀ n, (W n).Nonempty)
    (hfront : ∀ n, frontier (W n) ⊆ ⋃ i ∈ alive n, sphere n i)
    (hfinite : (alive 0).Finite) (halive : Antitone alive) :
    ∃ N : ℕ, (alive N).Nonempty ∧ ∀ n, N ≤ n → alive n = alive N := by
  let A (n : ℕ) : {S : Set ι // S.Finite} :=
    ⟨alive n, hfinite.subset (halive (Nat.zero_le n))⟩
  have hA : Antitone A := fun m n hmn => halive hmn
  obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition hA
  have hnonempty : (alive N).Nonempty := by
    obtain ⟨x, hx⟩ := frontier_nonempty_of_compact_nonempty (hW N) (hne N)
    have hx' := hfront N hx
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp hx'
    exact ⟨i, hi⟩
  refine ⟨N, hnonempty, ?_⟩
  intro n hn
  exact (congrArg Subtype.val (hN n hn)).symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Compactness/FrontierSurvival.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/FiniteFrontierEnd.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric I3 M) (eps : ℝ)

private structure RecordedNeckSphere where
  point : M
  neck : SpatialNeck g eps point
  level : ℝ
  bound : |level| ≤ 4
  param : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2

private def RecordedNeckSphere.map (S : RecordedNeckSphere g eps) (q : Sphere 2) : M :=
  S.neck.map (S.param q, S.level)

omit [T2Space M] in
private theorem RecordedNeckSphere.range_map (S : RecordedNeckSphere g eps) :
    range S.map = range (fun q => S.neck.map (q, S.level)) := by
  ext x
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨S.param q, hq⟩
  · rintro ⟨q, hq⟩
    refine ⟨S.param.symm q, ?_⟩
    exact (congrArg (fun z => S.neck.map (z, S.level))
      (show S.param (S.param.symm q) = q from S.param.apply_symm_apply q)).trans hq

private theorem RecordedNeckSphere.closed_range (S : RecordedNeckSphere g eps) :
    IsClosed (range S.map) := by
  rw [S.range_map]
  have hlen : (4 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) S.neck.eps_pos).mpr (by linarith [S.neck.eps_small])
  apply IsCompact.isClosed
  apply isCompact_range
  exact S.neck.map.contMDiffOn_toFun.continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const)
    (fun q => S.neck.domain ⟨mem_univ _, by constructor <;>
      linarith [(abs_le.mp S.bound).1, (abs_le.mp S.bound).2]⟩)

variable (ι : Type v)

private structure NeckFrontierState where
  region : Set M
  compact : IsCompact region
  nonempty : region.Nonempty
  regular : closure (interior region) = region
  alive : Finset ι
  sphere : ι → RecordedNeckSphere g eps
  frontier : frontier region = ⋃ i ∈ alive, range (sphere i).map
  disjoint : (alive : Set ι).Pairwise
    (fun i j => Disjoint (range (sphere i).map) (range (sphere j).map))

omit [T2Space M] in
private theorem RecordedNeckSphere.isPreconnected_range (S : RecordedNeckSphere g eps) :
    IsPreconnected (range S.map) := by
  rw [S.range_map]
  have hlen : (4 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) S.neck.eps_pos).mpr (by linarith [S.neck.eps_small])
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  apply _root_.isPreconnected_range
  exact S.neck.map.contMDiffOn_toFun.continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const)
    (fun q => S.neck.domain ⟨mem_univ _, by constructor <;>
      linarith [(abs_le.mp S.bound).1, (abs_le.mp S.bound).2]⟩)

omit [T2Space M] in
private theorem NeckFrontierState.alive_nonempty [PreconnectedSpace M] [NoncompactSpace M]
    (S : NeckFrontierState g eps ι) : S.alive.Nonempty := by
  obtain ⟨x, hx⟩ := DifferentialGeometry.Topology.frontier_nonempty_of_compact_nonempty
    S.compact S.nonempty
  rw [S.frontier] at hx
  obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp hx
  exact ⟨i, hi⟩

private theorem NeckFrontierState.exists_outward_graph_of_neck
    (S : NeckFrontierState g eps ι) (i : ι) (hi : i ∈ S.alive)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hneck : Nonempty (SpatialNeck g eps
      ((S.sphere i).neck.map ((S.sphere i).neck.center, (S.sphere i).level)))) :
    ∃ (p : M) (nk : SpatialNeck g eps p) (f : Sphere 2 → ℝ)
      (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2),
      ContMDiff I2 𝓘(ℝ) ∞ f ∧ (∀ q, |f q| < 1 / 10) ∧ f nk.center = 0 ∧
      (∀ q, nk.map (q, f q) = RecordedNeckSphere.map g eps (S.sphere i) (η q)) ∧
      (∃ r > 0, ∀ t, 0 < t → t < r → nk.map (nk.center, t) ∉ S.region) ∧
      p ∈ range (S.sphere i).map := by
  let x := (S.sphere i).neck.map ((S.sphere i).neck.center, (S.sphere i).level)
  obtain ⟨nk₀⟩ := hneck
  have hgraph := (Classical.choose_spec (exists_spatial_neck_level_graph_tolerance.{u})).2
  obtain ⟨κ, f, hf, hfsmall, hfzero, _, heq⟩ :=
    hgraph eps heps M g (S.sphere i).point x (S.sphere i).neck nk₀
      (S.sphere i).neck.center nk₀.center (S.sphere i).level 0
      (S.sphere i).bound (by norm_num) nk₀.center_eq.symm
  simp only [sub_zero] at hfsmall
  let η := κ.trans (S.sphere i).param.symm
  have hmap (q) : nk₀.map (q, f q) = RecordedNeckSphere.map g eps (S.sphere i) (η q) := by
    rw [heq]
    exact congrArg (fun z => (S.sphere i).neck.map (z, (S.sphere i).level))
      (show κ q = (S.sphere i).param ((S.sphere i).param.symm (κ q)) from
        ((S.sphere i).param.apply_symm_apply _).symm)
  have hrange : range (fun q => nk₀.map (q, f q)) = range (S.sphere i).map := by
    ext y
    constructor
    · rintro ⟨q, hq⟩; exact ⟨η q, (hmap q).symm.trans hq⟩
    · rintro ⟨q, hq⟩
      exact ⟨η.symm q, (hmap _).trans ((congrArg (RecordedNeckSphere.map g eps (S.sphere i))
        (show η (η.symm q) = q from η.apply_symm_apply q)).trans hq)⟩
  let R : Set M := ⋃ j : {j // j ∈ S.alive ∧ j ≠ i}, range (S.sphere j.val).map
  have hRclosed : IsClosed R := by
    let _ : Finite {j // j ∈ S.alive ∧ j ≠ i} :=
      Set.Finite.to_subtype ((S.alive.finite_toSet).subset (t := {j | j ∈ S.alive ∧ j ≠ i})
        (fun _ h => h.1))
    exact isClosed_iUnion_of_finite (fun j => (S.sphere j.val).closed_range)
  have hfront : _root_.frontier S.region = range (fun q => nk₀.map (q, f q)) ∪ R := by
    rw [S.frontier, hrange]
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy
      by_cases hji : j = i
      · subst j; exact Or.inl hyj
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hj, hji⟩, hyj⟩)
    · rintro (hyi | hyr)
      · exact mem_iUnion₂.mpr ⟨i, hi, hyi⟩
      · obtain ⟨j, hyj⟩ := mem_iUnion.mp hyr
        exact mem_iUnion₂.mpr ⟨j.val, j.property.1, hyj⟩
  have hdis : Disjoint (range (fun q => nk₀.map (q, f q))) R := by
    rw [hrange]
    apply disjoint_iUnion_right.mpr
    intro j
    exact S.disjoint hi j.property.1 (Ne.symm j.property.2)
  obtain ⟨nk, h, _, hh, hhsmall, hhzero, hkeep, hout⟩ :=
    nk₀.exists_outward_graph_orientation f hf hfsmall hfzero S.regular hRclosed hfront hdis
  refine ⟨x, nk, h, η, hh, hhsmall, hhzero, fun q => (hkeep q).trans (hmap q), hout, ?_⟩
  rw [(S.sphere i).range_map]
  exact mem_range_self _

omit [IsManifold I3 ∞ M] in
private theorem filled_lower_face_of_cylinder_attachment
    (A : PartialDiffeomorph IC I3 Cylinder M ∞)
    (hA : univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source) {W R : Set M}
    (hW : closure (interior W) = W) (hR : IsClosed R)
    (hfront : _root_.frontier W = A '' (univ ×ˢ ({0} : Set ℝ)) ∪ R)
    (havoid : Disjoint R (A '' (univ ×ˢ Icc (0 : ℝ) 1)))
    (hinter : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W = A '' (univ ×ˢ ({0} : Set ℝ))) :
    A '' (univ ×ˢ ({0} : Set ℝ)) ⊆ interior (W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have hlow : A '' (univ ×ˢ ({0} : Set ℝ)) ⊆ W :=
    fun x hx => (hW ▸ isClosed_closure).frontier_subset (hfront.symm ▸ Or.inl hx)
  have hBclosed : IsClosed (A '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (A.contMDiffOn_toFun.continuousOn.mono hA)).isClosed
  have hBfront := A.toOpenPartialHomeomorph.image_frontier_of_subset_source hA
    (isClosed_univ.prod isClosed_Icc) hBclosed
  change A '' _root_.frontier (univ ×ˢ Icc (0 : ℝ) 1) =
    _root_.frontier (A '' (univ ×ˢ Icc (0 : ℝ) 1)) at hBfront
  rw [frontier_univ_prod_eq, frontier_Icc zero_le_one] at hBfront
  have hdis : Disjoint (interior (A '' (univ ×ˢ Icc (0 : ℝ) 1))) (interior W) := by
    rw [disjoint_left]
    intro x hxB hxW
    have hxlow := hinter ▸ (show x ∈ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W from
      ⟨interior_subset hxB, interior_subset hxW⟩)
    have hxfront : x ∈ _root_.frontier (A '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
      rw [← hBfront]
      exact image_mono (prod_mono_right (by intro t ht; exact Or.inl ht)) hxlow
    exact hxfront.2 hxB
  have hlowB : A '' (univ ×ˢ ({0} : Set ℝ)) ⊆ A '' (univ ×ˢ Icc (0 : ℝ) 1) :=
    image_mono (prod_mono_right (by intro t ht; have h : t = 0 := ht; subst t; norm_num))
  have hh := A.toOpenPartialHomeomorph.image_lower_boundary_subset_interior_union
    (by norm_num : (0 : ℝ) < 1) hA hW hR hdis hlow hfront.le (havoid.mono_right hlowB).symm
  change A '' (univ ×ˢ ({0} : Set ℝ)) ⊆ interior (A '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ W) at hh
  simpa only [union_comm] using hh

private def slabReparametrize (A : PartialDiffeomorph IC I3 Cylinder M ∞)
    (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) : PartialDiffeomorph IC I3 Cylinder M ∞ :=
  (η.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).toPartialDiffeomorph.trans A

omit [IsManifold I3 ∞ M] [T2Space M] in
private theorem slabReparametrize_apply (A : PartialDiffeomorph IC I3 Cylinder M ∞)
    (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (q : Sphere 2) (t : ℝ) :
    slabReparametrize A η (q, t) = A (η q, t) := rfl

omit [IsManifold I3 ∞ M] [T2Space M] in
private theorem slabReparametrize_image (A : PartialDiffeomorph IC I3 Cylinder M ∞)
    (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (L : Set ℝ) :
    slabReparametrize A η '' (univ ×ˢ L) = A '' (univ ×ˢ L) := by
  ext y
  constructor
  · rintro ⟨⟨q, t⟩, ht, hq⟩
    exact ⟨(η q, t), ⟨mem_univ _, ht.2⟩, hq⟩
  · rintro ⟨⟨q, t⟩, ht, hq⟩
    refine ⟨(η.symm q, t), ⟨mem_univ _, ht.2⟩, ?_⟩
    exact (congrArg (fun z => A (z, t))
      (show η (η.symm q) = q from η.apply_symm_apply q)).trans hq

omit [IsManifold I3 ∞ M] [T2Space M] in
private theorem slabReparametrize_source (A : PartialDiffeomorph IC I3 Cylinder M ∞)
    (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2)
    (hA : univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source) :
    univ ×ˢ Icc (0 : ℝ) 1 ⊆ (slabReparametrize A η).source :=
  fun _ hz => ⟨mem_univ _, hA ⟨mem_univ _, hz.2⟩⟩

private def OrdinaryNeckMoveAt (S T : NeckFrontierState g eps ι) (i : ι) : Prop :=
  T.alive = S.alive ∧ i ∈ S.alive ∧ ∃ (p : M) (nk : SpatialNeck g eps p)
    (P : PartialDiffeomorph IC I3 Cylinder M ∞),
    univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
    T.region = S.region ∪ P '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
    (∀ q, P (q, 0) = RecordedNeckSphere.map g eps (S.sphere i) q) ∧
    (∀ q, P (q, 1) = RecordedNeckSphere.map g eps (T.sphere i) q) ∧
    (∀ j, j ≠ i → T.sphere j = S.sphere j) ∧
    P '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ S.region = range (S.sphere i).map ∧
    range (S.sphere i).map ⊆ interior T.region ∧
    P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
    nk.map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆ P '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
    p ∈ range (S.sphere i).map ∧
    P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4)

private abbrev OrdinaryNeckMoveAtCentral (S T : NeckFrontierState g eps ι) (i : ι) : Prop :=
  OrdinaryNeckMoveAt g eps ι S T i

private def OrdinaryNeckMove (S T : NeckFrontierState g eps ι) : Prop :=
  T.alive = S.alive ∧ ∃ i ∈ S.alive, ∃ (p : M) (nk : SpatialNeck g eps p)
    (P : PartialDiffeomorph IC I3 Cylinder M ∞),
    univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
    T.region = S.region ∪ P '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
    (∀ q, P (q, 0) = RecordedNeckSphere.map g eps (S.sphere i) q) ∧
    (∀ q, P (q, 1) = RecordedNeckSphere.map g eps (T.sphere i) q) ∧
    (∀ j, j ≠ i → T.sphere j = S.sphere j) ∧
    P '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ S.region = range (S.sphere i).map ∧
    range (S.sphere i).map ⊆ interior T.region ∧
    P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
    nk.map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆ P '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
    p ∈ range (S.sphere i).map ∧
    P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4)

omit [T2Space M] in
private theorem recorded_face_nonempty (S : RecordedNeckSphere g eps) : (range S.map).Nonempty :=
  ⟨RecordedNeckSphere.map g eps S S.neck.center, S.neck.center, rfl⟩

omit [T2Space M] in
private theorem NeckFrontierState.adapt_frontier
    (S : NeckFrontierState g eps ι) (i : ι) (hi : i ∈ S.alive)
    {p : M} (nk : SpatialNeck g eps p) (f : Sphere 2 → ℝ)
    (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2)
    (hmap : ∀ q, nk.map (q, f q) = RecordedNeckSphere.map g eps (S.sphere i) (η q)) :
    _root_.frontier S.region = range (fun q => nk.map (q, f q)) ∪
      ⋃ j : {j // j ∈ S.alive ∧ j ≠ i}, range (fun q =>
        (S.sphere j.val).neck.map (q, (S.sphere j.val).level)) := by
  have hactive : range (fun q => nk.map (q, f q)) = range (S.sphere i).map := by
    ext x
    constructor
    · rintro ⟨q, hq⟩; exact ⟨η q, (hmap q).symm.trans hq⟩
    · rintro ⟨q, hq⟩
      exact ⟨η.symm q, (hmap _).trans ((congrArg (RecordedNeckSphere.map g eps (S.sphere i))
        (show η (η.symm q) = q from η.apply_symm_apply q)).trans hq)⟩
  rw [hactive, S.frontier]
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    by_cases hji : j = i
    · subst j; exact Or.inl hxj
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hj, hji⟩, (S.sphere j).range_map ▸ hxj⟩)
  · rintro (hxi | hxr)
    · exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxr
      exact mem_iUnion₂.mpr ⟨j.val, j.property.1, (S.sphere j.val).range_map.symm ▸ hxj⟩

private theorem NeckFrontierState.exists_step_at_of_neck_central
    (S : NeckFrontierState g eps ι) (i : ι) (hi : i ∈ S.alive)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (hneck : Nonempty (SpatialNeck g eps
      ((S.sphere i).neck.map ((S.sphere i).neck.center, (S.sphere i).level)))) :
    ∃ T : NeckFrontierState g eps ι, S.region ⊆ T.region ∧
      (IsPreconnected S.region → IsPreconnected T.region) ∧
      (IsPreconnected (interior S.region) → IsConnected (interior T.region)) ∧
      (∀ x ∈ interior T.region,
        (connectedComponentIn (interior T.region) x ∩ interior S.region).Nonempty) ∧
      (OrdinaryNeckMoveAtCentral g eps ι S T i ∨ (T.alive ⊂ S.alive ∧ T.sphere = S.sphere)) := by
  classical
  obtain ⟨p, nk, f, η, hf, hfsmall, hfzero, hmap, hout, hpoint⟩ :=
    NeckFrontierState.exists_outward_graph_of_neck g eps ι S i hi heps hneck
  let Other := {j // j ∈ S.alive ∧ j ≠ i}
  let _ : Finite Other := Set.Finite.to_subtype
    (S.alive.finite_toSet.subset (t := {j | j ∈ S.alive ∧ j ≠ i}) (fun _ h => h.1))
  have hactive : range (fun q => nk.map (q, f q)) = range (S.sphere i).map := by
    ext x
    constructor
    · rintro ⟨q, hq⟩; exact ⟨η q, (hmap q).symm.trans hq⟩
    · rintro ⟨q, hq⟩
      exact ⟨η.symm q, (hmap _).trans ((congrArg (RecordedNeckSphere.map g eps (S.sphere i))
        (show η (η.symm q) = q from η.apply_symm_apply q)).trans hq)⟩
  have hpair : Pairwise (fun j k : Other =>
      Disjoint (range (fun q => (S.sphere j.val).neck.map (q, (S.sphere j.val).level)))
        (range (fun q => (S.sphere k.val).neck.map (q, (S.sphere k.val).level)))) := by
    intro j k hjk
    rw [← (S.sphere j.val).range_map, ← (S.sphere k.val).range_map]
    exact S.disjoint j.property.1 k.property.1 (fun h => hjk (Subtype.ext h))
  have hav (j : Other) : Disjoint (range (fun q => nk.map (q, f q)))
      (range (fun q => (S.sphere j.val).neck.map (q, (S.sphere j.val).level))) := by
    rw [hactive, ← (S.sphere j.val).range_map]
    exact S.disjoint hi j.property.1 (Ne.symm j.property.2)
  have hstep :=
    (Classical.choose_spec (exists_spatial_neck_finite_frontier_step_tolerance.{u, v})).2
  rcases hstep eps hepsstep M g p nk Other (fun j => (S.sphere j.val).point)
    (fun j => (S.sphere j.val).neck) (fun j => (S.sphere j.val).level)
    (fun j => (S.sphere j.val).bound) hpair f hf hfsmall hfzero S.region S.regular
    (NeckFrontierState.adapt_frontier g eps ι S i hi nk f η hmap) hav hout with ho | hr
  · obtain ⟨A, hA, hformula, hzero, hone, hcompact, hinter, hregular, hfront, hfresh⟩ := ho
    let P := slabReparametrize A η.symm
    let B := A '' (univ ×ˢ Icc (0 : ℝ) 1)
    let newSphere : RecordedNeckSphere g eps := ⟨p, nk, 3, by norm_num, η.symm⟩
    let sp := Function.update S.sphere i newSphere
    have hsp_i : sp i = newSphere := Function.update_self _ _ _
    have hsp_ne (j) (hj : j ≠ i) : sp j = S.sphere j := Function.update_of_ne hj _ _
    have hnewfront : _root_.frontier (S.region ∪ B) = ⋃ j ∈ S.alive, range (sp j).map := by
      rw [hfront]
      ext x
      constructor
      · rintro (hx | hx)
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
          refine mem_iUnion₂.mpr ⟨j.val, j.property.1, ?_⟩
          rw [hsp_ne j.val j.property.2, (S.sphere j.val).range_map]
          exact hj
        · refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
          rw [hsp_i, RecordedNeckSphere.range_map]
          exact hx
      · intro hx
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        by_cases hji : j = i
        · subst j
          right
          rw [hsp_i, RecordedNeckSphere.range_map] at hxj
          exact hxj
        · left
          refine mem_iUnion.mpr ⟨⟨j, hj, hji⟩, ?_⟩
          rw [hsp_ne j hji, (S.sphere j).range_map] at hxj
          exact hxj
    have hnewdisjoint : (S.alive : Set ι).Pairwise
        (fun j k => Disjoint (range (sp j).map) (range (sp k).map)) := by
      intro j hj k hk hjk
      by_cases hji : j = i
      · subst j
        have hki : k ≠ i := Ne.symm hjk
        rw [hsp_i, hsp_ne k hki, RecordedNeckSphere.range_map]
        rw [disjoint_left]
        rintro x ⟨q, hqx⟩ hxold
        have hxB : x ∈ B := ⟨(q, 1), ⟨mem_univ _, by norm_num⟩, (hone q).trans hqx⟩
        have hxW := S.compact.isClosed.frontier_subset
          (S.frontier.symm ▸ mem_iUnion₂.mpr ⟨k, hk, hxold⟩)
        have hxactive : x ∈ range (S.sphere i).map := hactive ▸ (hinter ▸ ⟨hxB, hxW⟩)
        exact disjoint_left.mp (S.disjoint hi hk hjk) hxactive hxold
      · by_cases hki : k = i
        · subst k
          rw [hsp_ne j hji, hsp_i]
          rw [show range (RecordedNeckSphere.map g eps newSphere) =
            range (fun q => nk.map (q, (3 : ℝ))) from newSphere.range_map]
          rw [disjoint_left]
          rintro x hxold ⟨q, hqx⟩
          have hxB : x ∈ B := ⟨(q, 1), ⟨mem_univ _, by norm_num⟩, (hone q).trans hqx⟩
          have hxW := S.compact.isClosed.frontier_subset
            (S.frontier.symm ▸ mem_iUnion₂.mpr ⟨j, hj, hxold⟩)
          have hxactive : x ∈ range (S.sphere i).map := hactive ▸ (hinter ▸ ⟨hxB, hxW⟩)
          exact disjoint_left.mp (S.disjoint hj hi hjk) hxold hxactive
        · rw [hsp_ne j hji, hsp_ne k hki]
          exact S.disjoint hj hk hjk
    let T : NeckFrontierState g eps ι :=
      ⟨S.region ∪ B, S.compact.union hcompact, S.nonempty.mono subset_union_left,
        hregular, S.alive, sp, hnewfront, hnewdisjoint⟩
    have hPimg : P '' (univ ×ˢ Icc (0 : ℝ) 1) = B := slabReparametrize_image A η.symm _
    have hP0 (q) : P (q, 0) = RecordedNeckSphere.map g eps (S.sphere i) q := by
      change A (η.symm q, 0) = _
      exact (hzero _).trans ((hmap _).trans ((congrArg (RecordedNeckSphere.map g eps (S.sphere i))
        (show η (η.symm q) = q from η.apply_symm_apply q))))
    have hP1 (q) : P (q, 1) = RecordedNeckSphere.map g eps (T.sphere i) q := by
      change A (η.symm q, 1) = RecordedNeckSphere.map g eps (sp i) q
      rw [hsp_i]
      exact hone _
    have hface : A '' (univ ×ˢ ({0} : Set ℝ)) = range (S.sphere i).map := by
      rw [← hactive]
      ext x
      constructor
      · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, hq⟩
        have : t = 0 := ht
        subst t
        exact ⟨q, (hzero q).symm.trans hq⟩
      · rintro ⟨q, hq⟩
        exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, (hzero q).trans hq⟩
    let R := ⋃ j : Other, range (S.sphere j.val).map
    have hRclosed : IsClosed R := isClosed_iUnion_of_finite (fun j => (S.sphere j.val).closed_range)
    have hRavoid : Disjoint R B := by
      rw [disjoint_left]
      intro x hxR hxB
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxR
      have hxW := S.compact.isClosed.frontier_subset
        (S.frontier.symm ▸ mem_iUnion₂.mpr ⟨j.val, j.property.1, hxj⟩)
      have hxi : x ∈ range (S.sphere i).map := hactive ▸ (hinter ▸ ⟨hxB, hxW⟩)
      exact disjoint_left.mp (S.disjoint hi j.property.1 (Ne.symm j.property.2)) hxi hxj
    have hfr : _root_.frontier S.region = A '' (univ ×ˢ ({0} : Set ℝ)) ∪ R := by
      rw [hface]
      have hc := NeckFrontierState.adapt_frontier g eps ι S i hi nk f η hmap
      rw [hactive] at hc
      change _root_.frontier S.region = range (S.sphere i).map ∪
        ⋃ j : Other, range (S.sphere j.val).map
      simp only [RecordedNeckSphere.range_map]
      simpa only [RecordedNeckSphere.range_map] using hc
    have hfill : range (S.sphere i).map ⊆ interior T.region := by
      rw [← hface]
      exact filled_lower_face_of_cylinder_attachment A hA S.regular hRclosed hfr hRavoid
        (hinter.trans hactive |>.trans hface.symm)
    have hconnected (hS : IsPreconnected S.region) : IsPreconnected T.region := by
      let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
        (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
          (0 : ThreeSpace) zero_le_one)
      have hBc : IsPreconnected B := (isPreconnected_univ.prod isPreconnected_Icc).image A
        (A.contMDiffOn_toFun.continuousOn.mono hA)
      have hxW : A (nk.center, 0) ∈ S.region := S.compact.isClosed.frontier_subset
        ((S.frontier.symm ▸ mem_iUnion₂.mpr ⟨i, hi, hactive ▸ ⟨nk.center, (hzero _).symm⟩⟩))
      exact hS.union (A (nk.center, 0)) hxW
        ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩ hBc
    have hconnectedInterior (hS : IsPreconnected (interior S.region)) :
        IsConnected (interior T.region) := by
      let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
        (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
          (0 : ThreeSpace) zero_le_one)
      exact DifferentialGeometry.Topology.isConnected_interior_union_of_collar
        A.toOpenPartialHomeomorph zero_lt_one hA S.regular.symm.subset hS
        (hface.subset.trans hfill)
    have hcomponents (x : M) (hx : x ∈ interior T.region) :
        (connectedComponentIn (interior T.region) x ∩ interior S.region).Nonempty := by
      let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ThreeSpace M
      let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
        (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
          (0 : ThreeSpace) zero_le_one)
      exact DifferentialGeometry.Topology.connectedComponentIn_interior_union_collar_inter_interior_nonempty
        A.toOpenPartialHomeomorph zero_lt_one hA S.regular.symm.subset
        (hface.subset.trans hfill) hx
    refine ⟨T, subset_union_left, hconnected, hconnectedInterior, hcomponents,
      Or.inl ⟨rfl, hi, p, nk, P, slabReparametrize_source A η.symm hA, ?_, hP0,
        hP1, hsp_ne, ?_, hfill, ?_, ?_, hpoint, ?_⟩⟩
    · change S.region ∪ B = S.region ∪ P '' (univ ×ˢ Icc (0 : ℝ) 1)
      rw [hPimg]
    · rw [hPimg]
      exact hinter.trans hactive
    · rw [hPimg]
      rintro x ⟨⟨q, t⟩, ht, htx⟩
      refine ⟨(q, f q + (3 - f q) * t), ?_, (hformula q t).symm.trans htx⟩
      have hlen : (4 : ℝ) < eps⁻¹ :=
        (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith [nk.eps_small])
      have hgap : 0 < 3 - f q := by linarith [(abs_lt.mp (hfsmall q)).2]
      constructor
      · exact mem_univ _
      · constructor <;> nlinarith [ht.2.1, ht.2.2, (abs_lt.mp (hfsmall q)).1,
          (abs_lt.mp (hfsmall q)).2]
    · rw [hPimg]
      exact fun x hx => (hfresh hx).1
    · rw [hPimg]
      rintro x ⟨⟨q, t⟩, ht, htx⟩
      refine ⟨(q, f q + (3 - f q) * t), ?_, (hformula q t).symm.trans htx⟩
      constructor
      · exact mem_univ _
      · constructor <;> nlinarith [ht.2.1, ht.2.2, (abs_lt.mp (hfsmall q)).1,
          (abs_lt.mp (hfsmall q)).2]
  · obtain ⟨j, κ, A, hA, hzero, hone, hcompact, hinter, hregular, hfront⟩ := hr
    let alive := (S.alive.erase i).erase j.val
    let T : NeckFrontierState g eps ι := by
      refine ⟨S.region ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1), S.compact.union hcompact,
        S.nonempty.mono subset_union_left, hregular, alive, S.sphere, ?_, ?_⟩
      · rw [hfront]
        ext x
        constructor
        · intro hx
          obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
          refine mem_iUnion₂.mpr ⟨k.val.val, ?_, ?_⟩
          · simp only [alive, Finset.mem_erase]
            exact ⟨fun h => k.property (Subtype.ext h), k.val.property.2, k.val.property.1⟩
          · exact (S.sphere k.val.val).range_map.symm ▸ hxk
        · intro hx
          obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
          have hk' : k ≠ j.val ∧ k ≠ i ∧ k ∈ S.alive := by
            simpa only [alive, Finset.mem_erase] using hk
          refine mem_iUnion.mpr ⟨⟨⟨k, hk'.2.2, hk'.2.1⟩, ?_⟩, ?_⟩
          · exact fun h => hk'.1 (congrArg Subtype.val h)
          · exact (S.sphere k).range_map ▸ hxk
      · intro k hk l hl hkl
        exact S.disjoint (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)) hkl
    have hconnected (hS : IsPreconnected S.region) : IsPreconnected T.region := by
      let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
        (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
          (0 : ThreeSpace) zero_le_one)
      have hAc : IsPreconnected (A '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
        (isPreconnected_univ.prod isPreconnected_Icc).image A
          (A.contMDiffOn_toFun.continuousOn.mono hA)
      have hxW : A (nk.center, 0) ∈ S.region := S.compact.isClosed.frontier_subset
        ((S.frontier.symm ▸ mem_iUnion₂.mpr ⟨i, hi, hactive ▸ ⟨nk.center, (hzero _).symm⟩⟩))
      exact hS.union (A (nk.center, 0)) hxW
        ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩ hAc
    have hfill : A '' (univ ×ˢ ({0} : Set ℝ)) ⊆ interior T.region := by
      rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      have hxi : A (q, 0) ∈ range (S.sphere i).map :=
        hactive ▸ ⟨q, (hzero q).symm⟩
      have hxT : A (q, 0) ∈ T.region :=
        Or.inr ⟨(q, 0), ⟨mem_univ _, le_rfl, zero_le_one⟩, rfl⟩
      by_contra hnot
      have hxfront : A (q, 0) ∈ _root_.frontier T.region := ⟨subset_closure hxT, hnot⟩
      rw [T.frontier] at hxfront
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxfront
      have hkold : k ∈ S.alive := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      exact disjoint_left.mp (S.disjoint hi hkold hki.symm) hxi hxk
    have hconnectedInterior (hS : IsPreconnected (interior S.region)) :
        IsConnected (interior T.region) := by
      let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
        (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
          (0 : ThreeSpace) zero_le_one)
      exact DifferentialGeometry.Topology.isConnected_interior_union_of_collar
        A.toOpenPartialHomeomorph zero_lt_one hA S.regular.symm.subset hS hfill
    have hcomponents (x : M) (hx : x ∈ interior T.region) :
        (connectedComponentIn (interior T.region) x ∩ interior S.region).Nonempty := by
      let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ThreeSpace M
      let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
        (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
          (0 : ThreeSpace) zero_le_one)
      exact DifferentialGeometry.Topology.connectedComponentIn_interior_union_collar_inter_interior_nonempty
        A.toOpenPartialHomeomorph zero_lt_one hA S.regular.symm.subset
        hfill hx
    refine ⟨T, subset_union_left, hconnected, hconnectedInterior, hcomponents, Or.inr ⟨?_, rfl⟩⟩
    change alive ⊂ S.alive
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_⟩
    intro hsame
    have hmem : i ∈ alive := hsame.symm ▸ hi
    have hmem' := Finset.mem_of_mem_erase hmem
    exact (Finset.mem_erase.mp hmem').1 rfl

private theorem NeckFrontierState.sphere_subset_closure_component_of_ordinary_neck_move
    {S T : NeckFrontierState g eps ι} {i : ι}
    (hmove : OrdinaryNeckMoveAt g eps ι S T i) (x : M)
    (hincident : (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S i)) ∩
      closure (connectedComponentIn (interior (NeckFrontierState.region S)) x)).Nonempty) :
    range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere T i)) ⊆
      closure (connectedComponentIn (interior (NeckFrontierState.region T)) x) := by
  classical
  rcases hmove with ⟨_, hi, p, nk, P, hsource, hregion, hP0, hP1, _, hinter, _, _, _, _⟩
  let Other := {j // j ∈ NeckFrontierState.alive S ∧ j ≠ i}
  let R : Set M := ⋃ j : Other, range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S j.val))
  let _ : Finite Other := Set.Finite.to_subtype
    ((NeckFrontierState.alive S).finite_toSet.subset
      (t := {j | j ∈ NeckFrontierState.alive S ∧ j ≠ i}) (fun _ h => h.1))
  have hRclosed : IsClosed R :=
    isClosed_iUnion_of_finite (fun j : Other => RecordedNeckSphere.closed_range g eps
      (NeckFrontierState.sphere S j.val))
  have hface : P '' (univ ×ˢ ({0} : Set ℝ)) =
      range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S i)) := by
    ext z
    constructor
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht' : t = 0 := ht
      subst t
      exact ⟨q, (hP0 q).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, hP0 q⟩
  have hfront : _root_.frontier (NeckFrontierState.region S) =
      P '' (univ ×ˢ ({0} : Set ℝ)) ∪ R := by
    rw [hface, NeckFrontierState.frontier S]
    ext z
    constructor
    · intro hz
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz
      by_cases hji : j = i
      · subst j; exact Or.inl hzj
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hj, hji⟩, hzj⟩)
    · rintro (hzi | hzR)
      · exact mem_iUnion₂.mpr ⟨i, hi, hzi⟩
      · obtain ⟨j, hzj⟩ := mem_iUnion.mp hzR
        exact mem_iUnion₂.mpr ⟨j.val, j.property.1, hzj⟩
  have havoid : Disjoint R (P '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
    rw [disjoint_left]
    intro z hzR hzB
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hzR
    have hzW : z ∈ NeckFrontierState.region S := (NeckFrontierState.compact S).isClosed.frontier_subset
      ((NeckFrontierState.frontier S).symm ▸ mem_iUnion₂.mpr ⟨j.val, j.property.1, hzj⟩)
    have hzi : z ∈ range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S i)) :=
      hinter ▸ ⟨hzB, hzW⟩
    exact disjoint_left.mp (NeckFrontierState.disjoint S hi j.property.1 j.property.2.symm) hzi hzj
  have hseed : (P '' (univ ×ˢ Ioo (0 : ℝ) 1) ∩ (NeckFrontierState.region S)ᶜ).Nonempty := by
    refine ⟨P (nk.center, (1 : ℝ) / 2), ⟨(nk.center, (1 : ℝ) / 2),
      ⟨mem_univ _, by norm_num⟩, rfl⟩, ?_⟩
    intro hzW
    have hzB : P (nk.center, (1 : ℝ) / 2) ∈ P '' (univ ×ˢ Icc (0 : ℝ) 1) :=
      ⟨(nk.center, (1 : ℝ) / 2), ⟨mem_univ _, by norm_num⟩, rfl⟩
    have hzF : P (nk.center, (1 : ℝ) / 2) ∈
        range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S i)) :=
      hinter ▸ ⟨hzB, hzW⟩
    obtain ⟨q, hq⟩ := hzF
    have he := P.toPartialEquiv.injOn
      (hsource (show (nk.center, (1 : ℝ) / 2) ∈ univ ×ˢ Icc (0 : ℝ) 1 from
        ⟨mem_univ _, by norm_num⟩))
      (hsource (show (q, (0 : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 from
        ⟨mem_univ _, by norm_num⟩))
      ((hP0 q).trans hq).symm
    have := congrArg Prod.snd he
    norm_num at this
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) zero_le_one)
  have hsub := P.toOpenPartialHomeomorph.closed_cylinder_advance_subset_closure_component
    zero_lt_one hsource (NeckFrontierState.regular S) hRclosed hfront havoid hseed x
    (by change (P '' (univ ×ˢ ({0} : Set ℝ)) ∩
          closure (connectedComponentIn (interior (NeckFrontierState.region S)) x)).Nonempty
        rwa [hface])
  change P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
    closure (connectedComponentIn (interior (NeckFrontierState.region S ∪
      P '' (univ ×ˢ Icc (0 : ℝ) 1))) x) at hsub
  rw [← hregion] at hsub
  rintro z ⟨q, rfl⟩
  exact hsub ⟨(q, 1), ⟨mem_univ _, by norm_num⟩, hP1 q⟩

private theorem NeckFrontierState.incident_component_of_ordinary_neck_move
    {S T : NeckFrontierState g eps ι} {i j : ι}
    (hmove : OrdinaryNeckMoveAt g eps ι S T i) (x : M)
    (hincident : (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S j)) ∩
      closure (connectedComponentIn (interior (NeckFrontierState.region S)) x)).Nonempty) :
    x ∈ interior (NeckFrontierState.region T) ∧
      (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere T j)) ∩
        closure (connectedComponentIn (interior (NeckFrontierState.region T)) x)).Nonempty := by
  have hST : NeckFrontierState.region S ⊆ NeckFrontierState.region T := by
    rcases hmove with ⟨_, _, p, nk, P, _, hregion, _⟩
    rw [hregion]
    exact subset_union_left
  have hx : x ∈ interior (NeckFrontierState.region S) :=
    connectedComponentIn_nonempty_iff.mp
      (closure_nonempty_iff.mp ⟨hincident.choose, hincident.choose_spec.2⟩)
  refine ⟨interior_mono hST hx, ?_⟩
  by_cases hji : j = i
  · subst j
    have hsub := NeckFrontierState.sphere_subset_closure_component_of_ordinary_neck_move
      g eps ι hmove x hincident
    let q := (RecordedNeckSphere.neck (NeckFrontierState.sphere T i)).center
    exact ⟨RecordedNeckSphere.map g eps (NeckFrontierState.sphere T i) q,
      mem_range_self _, hsub (mem_range_self _)⟩
  · rcases hmove with ⟨_, _, p, nk, P, _, _, _, _, hother, _⟩
    obtain ⟨z, hzF, hzC⟩ := hincident
    exact ⟨z, (hother j hji).symm ▸ hzF,
      closure_mono (connectedComponentIn_mono x (interior_mono hST)) hzC⟩

private theorem NeckFrontierState.exists_step_at_of_neck_preserving_incident_components
    (S : NeckFrontierState g eps ι) (i : ι) (hi : i ∈ NeckFrontierState.alive S)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (hneck : Nonempty (SpatialNeck g eps
      ((RecordedNeckSphere.neck (NeckFrontierState.sphere S i)).map
        ((RecordedNeckSphere.neck (NeckFrontierState.sphere S i)).center,
          RecordedNeckSphere.level (NeckFrontierState.sphere S i))))) :
    ∃ T : NeckFrontierState g eps ι,
      NeckFrontierState.region S ⊆ NeckFrontierState.region T ∧
      (∀ k a, (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere S k)) ∩
        closure (connectedComponentIn (interior (NeckFrontierState.region S)) a)).Nonempty →
        a ∈ interior (NeckFrontierState.region T) ∧
          (range (RecordedNeckSphere.map g eps (NeckFrontierState.sphere T k)) ∩
            closure (connectedComponentIn (interior (NeckFrontierState.region T)) a)).Nonempty) ∧
      (OrdinaryNeckMoveAtCentral g eps ι S T i ∨
        (NeckFrontierState.alive T ⊂ NeckFrontierState.alive S ∧
          NeckFrontierState.sphere T = NeckFrontierState.sphere S)) := by
  obtain ⟨T, hST, _, _, _, hmove⟩ :=
    NeckFrontierState.exists_step_at_of_neck_central g eps ι S i hi heps hepsstep hneck
  refine ⟨T, hST, ?_, hmove⟩
  rcases hmove with hm | ⟨_, hsphere⟩
  · rcases hm with ⟨ha, hi', p, nk, P, hsource, hregion, hP0, hP1, hother,
      hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩
    have hordinary : OrdinaryNeckMoveAt g eps ι S T i :=
      ⟨ha, hi', p, nk, P, hsource, hregion, hP0, hP1, hother,
        hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩
    exact fun k a hincident => NeckFrontierState.incident_component_of_ordinary_neck_move
      g eps ι hordinary a hincident
  · intro k a hincident
    have haS : a ∈ interior (NeckFrontierState.region S) :=
      connectedComponentIn_nonempty_iff.mp
        (closure_nonempty_iff.mp ⟨hincident.choose, hincident.choose_spec.2⟩)
    refine ⟨interior_mono hST haS, ?_⟩
    obtain ⟨z, hzF, hzC⟩ := hincident
    exact ⟨z, (congrFun hsphere k).symm ▸ hzF,
      closure_mono (connectedComponentIn_mono a (interior_mono hST)) hzC⟩


private theorem NeckFrontierState.exists_step_at_of_neck
    (S : NeckFrontierState g eps ι) (i : ι) (hi : i ∈ S.alive)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (hneck : Nonempty (SpatialNeck g eps
      ((S.sphere i).neck.map ((S.sphere i).neck.center, (S.sphere i).level)))) :
    ∃ T : NeckFrontierState g eps ι, S.region ⊆ T.region ∧
      (OrdinaryNeckMoveAt g eps ι S T i ∨ (T.alive ⊂ S.alive ∧ T.sphere = S.sphere)) := by
  obtain ⟨T, hsub, _, _, _, hm | hr⟩ :=
    NeckFrontierState.exists_step_at_of_neck_central g eps ι S i hi heps hepsstep hneck
  · rcases hm with ⟨ha, hi', p, nk, P, hsource, hregion, hP0, hP1, hother,
      hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩
    exact ⟨T, hsub, Or.inl ⟨ha, hi', p, nk, P, hsource, hregion, hP0, hP1,
      hother, hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩⟩
  · exact ⟨T, hsub, Or.inr hr⟩

private theorem NeckFrontierState.exists_step_at_connected
    (S : NeckFrontierState g eps ι) (i : ι) (hi : i ∈ S.alive)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (hneck : Nonempty (SpatialNeck g eps
      ((S.sphere i).neck.map ((S.sphere i).neck.center, (S.sphere i).level)))) :
    ∃ T : NeckFrontierState g eps ι, S.region ⊆ T.region ∧
      (IsPreconnected S.region → IsPreconnected T.region) ∧
      (IsPreconnected (interior S.region) → IsConnected (interior T.region)) ∧
      (∀ x ∈ interior T.region,
        (connectedComponentIn (interior T.region) x ∩ interior S.region).Nonempty) ∧
      (OrdinaryNeckMoveAt g eps ι S T i ∨ (T.alive ⊂ S.alive ∧ T.sphere = S.sphere)) := by
  obtain ⟨T, hsub, hconn, hconnInterior, hcomponents, hm | hr⟩ :=
    NeckFrontierState.exists_step_at_of_neck_central g eps ι S i hi heps hepsstep hneck
  · rcases hm with ⟨ha, hi', p, nk, P, hsource, hregion, hP0, hP1, hother,
      hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩
    exact ⟨T, hsub, hconn, hconnInterior, hcomponents,
      Or.inl ⟨ha, hi', p, nk, P, hsource, hregion, hP0, hP1, hother,
        hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩⟩
  · exact ⟨T, hsub, hconn, hconnInterior, hcomponents, Or.inr hr⟩

private theorem NeckFrontierState.exists_step_at
    (S : NeckFrontierState g eps ι) (i : ι) (hi : i ∈ S.alive)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (allNeck : ∀ x ∈ _root_.frontier S.region, Nonempty (SpatialNeck g eps x)) :
    ∃ T : NeckFrontierState g eps ι, S.region ⊆ T.region ∧
      (OrdinaryNeckMoveAt g eps ι S T i ∨ (T.alive ⊂ S.alive ∧ T.sphere = S.sphere)) := by
  have hx : (S.sphere i).neck.map ((S.sphere i).neck.center, (S.sphere i).level) ∈
      _root_.frontier S.region := by
    rw [S.frontier]
    refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    rw [(S.sphere i).range_map]
    exact mem_range_self _
  obtain ⟨T, hsub, _, _, _, hmove⟩ :=
    NeckFrontierState.exists_step_at_of_neck_central g eps ι S i hi heps hepsstep (allNeck _ hx)
  rcases hmove with hm | hr
  · rcases hm with ⟨ha, hi', p, nk, P, hsource, hregion, hP0, hP1, hother,
      hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩
    exact ⟨T, hsub, Or.inl ⟨ha, hi', p, nk, P, hsource, hregion, hP0, hP1,
      hother, hinter, hfill, hcontrolled, hband, hpoint, hcentral⟩⟩
  · exact ⟨T, hsub, Or.inr hr⟩

private theorem NeckFrontierState.exists_step
    (S : NeckFrontierState g eps ι) (i : ι) (hi : i ∈ S.alive)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (allNeck : ∀ x ∈ _root_.frontier S.region, Nonempty (SpatialNeck g eps x)) :
    ∃ T : NeckFrontierState g eps ι, S.region ⊆ T.region ∧
      (OrdinaryNeckMove g eps ι S T ∨ (T.alive ⊂ S.alive ∧ T.sphere = S.sphere)) := by
  obtain ⟨T, hsub, ho | hr⟩ :=
    NeckFrontierState.exists_step_at g eps ι S i hi heps hepsstep allNeck
  · exact ⟨T, hsub, Or.inl ⟨ho.1, i, ho.2⟩⟩
  · exact ⟨T, hsub, Or.inr hr⟩

omit [T2Space M] in
private theorem NeckFrontierState.exists_scheduled_process_of_transition
    [PreconnectedSpace M] [NoncompactSpace M]
    (S₀ : NeckFrontierState g eps ι) (schedule : ℕ → ι)
    (P : NeckFrontierState g eps ι → Prop) (hP₀ : P S₀)
    (step : ∀ W, P W → ∀ i ∈ W.alive,
      ∃ V : NeckFrontierState g eps ι, W.region ⊆ V.region ∧ P V ∧
        (OrdinaryNeckMoveAt g eps ι W V i ∨ (V.alive ⊂ W.alive ∧ V.sphere = W.sphere))) :
    ∃ (S : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι), S 0 = S₀ ∧
      Monotone (fun n => (S n).region) ∧ Antitone (fun n => (S n).alive) ∧
      (∀ n, P (S n)) ∧ (∀ n, selected n ∈ (S n).alive) ∧
      (∀ n, schedule n ∈ (S n).alive → selected n = schedule n) ∧
      (∀ n, OrdinaryNeckMoveAt g eps ι (S n) (S (n + 1)) (selected n) ∨
        ((S (n + 1)).alive ⊂ (S n).alive ∧ (S (n + 1)).sphere = (S n).sphere)) ∧
      ∃ N : ℕ, ∀ n, N ≤ n →
        OrdinaryNeckMoveAt g eps ι (S n) (S (n + 1)) (selected n) := by
  classical
  let State := {S : NeckFrontierState g eps ι // P S}
  let pick (n : ℕ) (S : State) : ι :=
    if schedule n ∈ S.val.alive then schedule n
    else (NeckFrontierState.alive_nonempty g eps ι S.val).choose
  have hpick (n : ℕ) (S : State) : pick n S ∈ S.val.alive := by
    dsimp only [pick]
    split
    · assumption
    · exact (NeckFrontierState.alive_nonempty g eps ι S.val).choose_spec
  have hnext (n : ℕ) (S : State) : ∃ T : State, S.val.region ⊆ T.val.region ∧
      (OrdinaryNeckMoveAt g eps ι S.val T.val (pick n S) ∨
        (T.val.alive ⊂ S.val.alive ∧ T.val.sphere = S.val.sphere)) := by
    obtain ⟨T, hsub, hPT, hmove⟩ := step S.val S.property (pick n S) (hpick n S)
    exact ⟨⟨T, hPT⟩, hsub, hmove⟩
  choose next hnext using hnext
  let states : ℕ → State := Nat.rec ⟨S₀, hP₀⟩ (fun n S => next n S)
  let S : ℕ → NeckFrontierState g eps ι := fun n => (states n).val
  let selected (n) := pick n (states n)
  have hS (n : ℕ) : S (n + 1) = (next n (states n)).val := rfl
  have hmono : Monotone (fun n => (S n).region) := monotone_nat_of_le_succ (by
    intro n
    rw [hS]
    exact (hnext n (states n)).1)
  have hanti : Antitone (fun n => (S n).alive) := antitone_nat_of_succ_le (by
    intro n
    rw [hS]
    rcases (hnext n (states n)).2 with ho | hr
    · exact ho.1.le
    · exact hr.1.le)
  have hsteps (n) : OrdinaryNeckMoveAt g eps ι (S n) (S (n + 1)) (selected n) ∨
      ((S (n + 1)).alive ⊂ (S n).alive ∧ (S (n + 1)).sphere = (S n).sphere) := by
    rw [hS]
    exact (hnext n (states n)).2
  obtain ⟨N, hN⟩ := hanti.exists_forall_ge_of_or_succ_lt
    (fun n => (hsteps n).imp_right And.left)
  refine ⟨S, selected, rfl, hmono, hanti, fun n => (states n).property,
    fun n => hpick n (states n), ?_, hsteps, N, hN⟩
  intro n hn
  exact ite_eq_left hn

private theorem NeckFrontierState.exists_scheduled_process
    [PreconnectedSpace M] [NoncompactSpace M]
    (S₀ : NeckFrontierState g eps ι) (schedule : ℕ → ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (allNeck : ∀ x : M, x ∉ interior S₀.region → Nonempty (SpatialNeck g eps x)) :
    ∃ (S : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι), S 0 = S₀ ∧
      Monotone (fun n => (S n).region) ∧ Antitone (fun n => (S n).alive) ∧
      (∀ n, selected n ∈ (S n).alive) ∧
      (∀ n, schedule n ∈ (S n).alive → selected n = schedule n) ∧
      (∀ n, OrdinaryNeckMoveAt g eps ι (S n) (S (n + 1)) (selected n) ∨
        ((S (n + 1)).alive ⊂ (S n).alive ∧ (S (n + 1)).sphere = (S n).sphere)) ∧
      ∃ N : ℕ, ∀ n, N ≤ n →
        OrdinaryNeckMoveAt g eps ι (S n) (S (n + 1)) (selected n) := by
  obtain ⟨S, selected, hzero, hmono, hanti, _, hselected, hschedule, hsteps, htail⟩ :=
    NeckFrontierState.exists_scheduled_process_of_transition g eps ι S₀ schedule
      (fun W => S₀.region ⊆ W.region) Subset.rfl (by
        intro W hW i hi
        obtain ⟨V, hsub, hmove⟩ :=
          NeckFrontierState.exists_step_at g eps ι W i hi heps hepsstep
            (fun x hx => allNeck x (fun hxint => hx.2 (interior_mono hW hxint)))
        exact ⟨V, hsub, hW.trans hsub, hmove⟩)
  exact ⟨S, selected, hzero, hmono, hanti, hselected, hschedule, hsteps, htail⟩

private theorem NeckFrontierState.exists_ordinary_tail
    [PreconnectedSpace M] [NoncompactSpace M]
    (S₀ : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (allNeck : ∀ x : M, x ∉ interior S₀.region → Nonempty (SpatialNeck g eps x)) :
    ∃ S : ℕ → NeckFrontierState g eps ι, S 0 = S₀ ∧
      Monotone (fun n => (S n).region) ∧ Antitone (fun n => (S n).alive) ∧
      (∀ n, OrdinaryNeckMove g eps ι (S n) (S (n + 1)) ∨
        ((S (n + 1)).alive ⊂ (S n).alive ∧ (S (n + 1)).sphere = (S n).sphere)) ∧
      ∃ N : ℕ, ∀ n, N ≤ n → OrdinaryNeckMove g eps ι (S n) (S (n + 1)) := by
  classical
  let i := (NeckFrontierState.alive_nonempty g eps ι S₀).choose
  obtain ⟨S, selected, hzero, hmono, hanti, _, _, hsteps, N, hN⟩ :=
    NeckFrontierState.exists_scheduled_process g eps ι S₀ (fun _ => i) heps hepsstep allNeck
  have hordinary {S T : NeckFrontierState g eps ι} {j : ι}
      (h : OrdinaryNeckMoveAt g eps ι S T j) : OrdinaryNeckMove g eps ι S T :=
    ⟨h.1, j, h.2⟩
  exact ⟨S, hzero, hmono, hanti, fun n => (hsteps n).imp_left hordinary,
    N, fun n hn => hordinary (hN n hn)⟩

private theorem NeckFrontierState.exists_fair_process
    [PreconnectedSpace M] [NoncompactSpace M]
    (S₀ : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (allNeck : ∀ x : M, x ∉ interior S₀.region → Nonempty (SpatialNeck g eps x)) :
    ∃ (S : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι), S 0 = S₀ ∧
      Monotone (fun n => (S n).region) ∧ Antitone (fun n => (S n).alive) ∧
      (∀ n, selected n ∈ (S n).alive) ∧
      (∀ n, OrdinaryNeckMoveAt g eps ι (S n) (S (n + 1)) (selected n) ∨
        ((S (n + 1)).alive ⊂ (S n).alive ∧ (S (n + 1)).sphere = (S n).sphere)) ∧
      ∃ N : ℕ, (S N).alive.Nonempty ∧
        (∀ n, N ≤ n → (S n).alive = (S N).alive) ∧
        (∀ n, N ≤ n → OrdinaryNeckMoveAt g eps ι (S n) (S (n + 1)) (selected n)) ∧
        ∀ i ∈ (S N).alive,
          {n | OrdinaryNeckMoveAt g eps ι (S n) (S (n + 1)) i ∧ selected n = i}.Infinite := by
  classical
  obtain ⟨schedule, _, hfair⟩ := S₀.alive.finite_toSet.countable.exists_sequence_cofinal_fibers
    (NeckFrontierState.alive_nonempty g eps ι S₀)
  obtain ⟨S, selected, hzero, hmono, hanti, hselected, hschedule, hsteps, N, hN⟩ :=
    NeckFrontierState.exists_scheduled_process g eps ι S₀ schedule heps hepsstep allNeck
  have hstable (n : ℕ) (hn : N ≤ n) : (S n).alive = (S N).alive := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hN n hn).1.trans ih
  refine ⟨S, selected, hzero, hmono, hanti, hselected, hsteps, N,
    NeckFrontierState.alive_nonempty g eps ι (S N), hstable, hN, ?_⟩
  intro i hi
  apply Set.infinite_of_forall_exists_gt
  intro a
  have hi0 : i ∈ S₀.alive := by simpa only [hzero] using hanti (Nat.zero_le N) hi
  obtain ⟨n, hn, hsi⟩ := hfair i hi0 (max N (a + 1))
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hin : i ∈ (S n).alive := (hstable n hNn).symm ▸ hi
  have hselectedi : selected n = i := (hschedule n (hsi.symm ▸ hin)).trans hsi
  refine ⟨n, ?_, lt_of_lt_of_le (Nat.lt_succ_self a) ((le_max_right _ _).trans hn)⟩
  exact ⟨hselectedi ▸ hN n hNn, hselectedi⟩

private theorem NeckFrontierState.exists_fair_ordinary_tail
    [PreconnectedSpace M] [NoncompactSpace M]
    (S₀ : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (allNeck : ∀ x : M, x ∉ interior S₀.region → Nonempty (SpatialNeck g eps x)) :
    ∃ (S : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι), S₀.region ⊆ (S 0).region ∧
      Monotone (fun n => (S n).region) ∧
      (∀ n, (S n).alive = (S 0).alive) ∧
      (∀ n, OrdinaryNeckMoveAt g eps ι (S n) (S (n + 1)) (selected n)) ∧
      ∀ i ∈ (S 0).alive, {n | selected n = i}.Infinite := by
  obtain ⟨seq, selected, hzero, hmono, _, _, _, N, _, hstable, hN, hfair⟩ :=
    NeckFrontierState.exists_fair_process g eps ι S₀ heps hepsstep allNeck
  let S := fun n => seq (N + n)
  refine ⟨S, fun n => selected (N + n), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [S, Nat.add_zero, hzero] using hmono (Nat.zero_le N)
  · exact fun a b hab => hmono (Nat.add_le_add_left hab N)
  · intro n
    exact (hstable _ (Nat.le_add_right N n)).trans (congrArg NeckFrontierState.alive
      (show seq N = S 0 from rfl))
  · intro n
    simpa only [S, Nat.add_assoc] using hN (N + n) (Nat.le_add_right N n)
  · intro i hi
    have hinf := hfair i (show i ∈ (seq N).alive from hi)
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨n, hn, hgt⟩ := hinf.exists_gt (N + a)
    refine ⟨n - N, ?_, by omega⟩
    change selected (N + (n - N)) = i
    rw [Nat.add_sub_of_le (by omega)]
    exact hn.2

omit [T2Space M] in
private theorem NeckFrontierState.exists_fair_compressed_process_of_fair_process
    (S₀ : NeckFrontierState g eps ι)
    (process : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι)
    (hzero : process 0 = S₀)
    (hmono : Monotone (fun n => (process n).region))
    (hanti : Antitone (fun n => (process n).alive))
    (hselected : ∀ n, selected n ∈ (process n).alive)
    (hsteps : ∀ n, OrdinaryNeckMoveAt g eps ι (process n) (process (n + 1)) (selected n) ∨
      ((process (n + 1)).alive ⊂ (process n).alive ∧
        (process (n + 1)).sphere = (process n).sphere))
    (N : ℕ) (hne : (process N).alive.Nonempty)
    (hstable : ∀ n, N ≤ n → (process n).alive = (process N).alive)
    (hN : ∀ n, N ≤ n → OrdinaryNeckMoveAt g eps ι (process n) (process (n + 1)) (selected n))
    (hfair : ∀ i ∈ (process N).alive, {n | selected n = i}.Infinite) :
    ∃ (seq : ℕ → NeckFrontierState g eps ι) (label : ℕ → ι),
      Monotone (fun n => (seq n).region) ∧ Antitone (fun n => (seq n).alive) ∧
      S₀.region ⊆ (seq 0).region ∧ (seq 0).sphere = S₀.sphere ∧
      (seq 0).alive ⊆ S₀.alive ∧
      (∀ n, label n ∈ (seq n).alive) ∧
      ∃ N, (∀ n, ∃ (T : NeckFrontierState g eps ι),
        OrdinaryNeckMoveAt g eps ι (seq n) T (label n) ∧
        T.region ⊆ (seq (n + 1)).region ∧ T.sphere = (seq (n + 1)).sphere ∧
        (N ≤ n → T = seq (n + 1))) ∧
      (seq N).alive.Nonempty ∧
        (∀ n, N ≤ n → (seq n).alive = (seq N).alive) ∧
        (∀ n, N ≤ n → OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (label n)) ∧
        ∀ i ∈ (seq N).alive, {n | label n = i}.Infinite := by
  classical
  let S := process
  let event := fun n => OrdinaryNeckMoveAt g eps ι (S n) (S (n + 1)) (selected n)
  have hinfinite : {n | event n}.Infinite := (Ici_infinite N).mono (fun n hn => hN n hn)
  have hunchanged (n) (hn : ¬event n) : (S (n + 1)).sphere = (S n).sphere :=
    ((hsteps n).resolve_left hn).2
  obtain ⟨s, hsm, hs, hcover, _, hgap, hs0, hsucc⟩ :=
    DifferentialGeometry.Topology.exists_strictMono_event_subsequence hinfinite
      (fun n => (S n).sphere) hunchanged
  have hseqmono : Monotone (fun n => (S (s n)).region) := hmono.comp hsm.monotone
  have hseqanti : Antitone (fun n => (S (s n)).alive) := hanti.comp_monotone hsm.monotone
  have hsub : S₀.region ⊆ (S (s 0)).region := by
    simpa only [hzero] using hmono (Nat.zero_le (s 0))
  have hsame : (S (s 0)).sphere = S₀.sphere := hs0.trans (congrArg NeckFrontierState.sphere hzero)
  obtain ⟨k, hk⟩ := (hcover N).mp (hN N le_rfl)
  have hNk : N ≤ s k := hk.ge
  have hconsecutive (n) (hn : k ≤ n) : s (n + 1) = s n + 1 := by
    apply Nat.le_antisymm
    · by_contra hnot
      have hless : s n + 1 < s (n + 1) := Nat.lt_of_not_ge hnot
      exact hgap n (s n + 1) (Nat.lt_succ_self _) hless
        (hN _ ((hNk.trans (hsm.monotone hn)).trans (Nat.le_succ _)))
    · exact Nat.succ_le_of_lt (hsm (Nat.lt_succ_self n))
  have hbasealive : (S (s 0)).alive ⊆ S₀.alive := by
    simpa only [hzero] using hanti (Nat.zero_le (s 0))
  refine ⟨fun n => S (s n), fun n => selected (s n), hseqmono, hseqanti, hsub, hsame,
    hbasealive, fun n => hselected (s n), k, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨S (s n + 1), hs n, hmono (Nat.succ_le_of_lt (hsm (Nat.lt_succ_self n))),
      (hsucc n).symm, ?_⟩
    intro hn
    exact congrArg S (hconsecutive n hn).symm
  · exact (hstable (s k) hNk).symm ▸ hne
  · intro n hn
    exact (hstable (s n) (hNk.trans (hsm.monotone hn))).trans (hstable (s k) hNk).symm
  · intro n hn
    simpa only [hconsecutive n hn] using hs n
  · intro i hi
    have hiN : i ∈ (S N).alive := hstable (s k) hNk ▸ hi
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨m, hm, hgt⟩ := (hfair i hiN).exists_gt (max (s a) N)
    have hmevent : event m := hN m ((le_max_right _ _).trans hgt.le)
    obtain ⟨b, hb⟩ := (hcover m).mp hmevent
    refine ⟨b, ?_, hsm.lt_iff_lt.mp ?_⟩
    · change selected (s b) = i
      rw [hb]
      exact hm
    · exact hb.symm ▸ ((le_max_left _ _).trans_lt hgt)

private theorem NeckFrontierState.exists_fair_compressed_process
    [PreconnectedSpace M] [NoncompactSpace M]
    (S₀ : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (allNeck : ∀ x : M, x ∉ interior S₀.region → Nonempty (SpatialNeck g eps x)) :
    ∃ (seq : ℕ → NeckFrontierState g eps ι) (label : ℕ → ι),
      Monotone (fun n => (seq n).region) ∧ Antitone (fun n => (seq n).alive) ∧
      S₀.region ⊆ (seq 0).region ∧ (seq 0).sphere = S₀.sphere ∧
      (seq 0).alive ⊆ S₀.alive ∧
      (∀ n, label n ∈ (seq n).alive) ∧
      ∃ N, (∀ n, ∃ (T : NeckFrontierState g eps ι),
        OrdinaryNeckMoveAt g eps ι (seq n) T (label n) ∧
        T.region ⊆ (seq (n + 1)).region ∧ T.sphere = (seq (n + 1)).sphere ∧
        (N ≤ n → T = seq (n + 1))) ∧
      (seq N).alive.Nonempty ∧
        (∀ n, N ≤ n → (seq n).alive = (seq N).alive) ∧
        (∀ n, N ≤ n → OrdinaryNeckMoveAt g eps ι (seq n) (seq (n + 1)) (label n)) ∧
        ∀ i ∈ (seq N).alive, {n | label n = i}.Infinite := by
  obtain ⟨process, selected, hzero, hmono, hanti, hselected, hsteps, N, hne, hstable, hN, hfair⟩ :=
    NeckFrontierState.exists_fair_process g eps ι S₀ heps hepsstep allNeck
  exact NeckFrontierState.exists_fair_compressed_process_of_fair_process g eps ι S₀
    process selected hzero hmono hanti hselected hsteps N hne hstable hN
    (fun i hi => (hfair i hi).mono
      (s := {n | OrdinaryNeckMoveAt g eps ι (process n) (process (n + 1)) i ∧ selected n = i})
      (fun _ hn => hn.2))

private theorem NeckFrontierState.exists_original_end_family_of_fair_process
    [PreconnectedSpace M]
    (S₀ : NeckFrontierState g eps ι)
    (hepsrec : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B})
    (process : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι)
    (hzero : process 0 = S₀)
    (hmono : Monotone (fun n => (process n).region))
    (hanti : Antitone (fun n => (process n).alive))
    (hselected : ∀ n, selected n ∈ (process n).alive)
    (hsteps : ∀ n, OrdinaryNeckMoveAt g eps ι (process n) (process (n + 1)) (selected n) ∨
      ((process (n + 1)).alive ⊂ (process n).alive ∧
        (process (n + 1)).sphere = (process n).sphere))
    (N : ℕ) (hne : (process N).alive.Nonempty)
    (hstable : ∀ n, N ≤ n → (process n).alive = (process N).alive)
    (hN : ∀ n, N ≤ n → OrdinaryNeckMoveAt g eps ι (process n) (process (n + 1)) (selected n))
    (hfair : ∀ i ∈ (process N).alive, {n | selected n = i}.Infinite) :
    ∃ S : NeckFrontierState g eps ι, S₀.region ⊆ S.region ∧ S.alive ⊆ S₀.alive ∧
      ∃ Θ : {i // i ∈ S.alive} → Cylinder → M,
        (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
          InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
          IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
          (let U : TopologicalSpace.Opens Cylinder :=
            ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
           IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
          Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ S₀.region = range (S₀.sphere i.val).map ∧
          (∀ z, Θ i (z, 0) = RecordedNeckSphere.map g eps (S₀.sphere i.val) z) ∧
          (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
            T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
          ∃ (p : M) (nk : SpatialNeck g eps p)
            (P : PartialDiffeomorph IC I3 Cylinder M ∞),
            p ∈ range (S₀.sphere i.val).map ∧
            univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
            (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
            P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
        Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
          (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
        S.region ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ ∧
        ∀ alpha : ℝ, alpha < 1 / 11 → 13000 * eps ≤ alpha →
          ∀ i x, x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ)) →
            Nonempty (SpatialNeck g alpha x) := by
  classical
  obtain ⟨seq, label, hmono, hanti, hsub, hs0, hbasealive, hlabelalive, N, hsteps, hne,
    halive, hmove, hfair⟩ :=
    NeckFrontierState.exists_fair_compressed_process_of_fair_process g eps ι S₀
      process selected hzero hmono hanti hselected hsteps N hne hstable hN hfair
  choose next hordinary hnextsub hnexteq hnexttail using hsteps
  have hchoice (n) := (hordinary n).2.2
  choose point neck P hsource hrange hlower hupperraw hunchangedraw hinter hfilledraw
    hcontrolled hband hpoint hcentral using hchoice
  have hupper (n z) : P n (z, 1) =
      RecordedNeckSphere.map g eps ((seq (n + 1)).sphere (label n)) z := by
    rw [← hnexteq n]
    exact hupperraw n z
  have hunchanged (n i) (hne : i ≠ label n) : (seq (n + 1)).sphere i = (seq n).sphere i := by
    rw [← hnexteq n]
    exact hunchangedraw n i hne
  let sphere := fun n i => RecordedNeckSphere.map g eps ((seq n).sphere i)
  have hcontained (n) : P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ (seq (n + 1)).region := by
    apply Subset.trans _ (hnextsub n)
    rw [hrange n]
    exact subset_union_right
  have hfilled (n) : range (sphere n (label n)) ⊆ interior (seq (n + 1)).region :=
    (hfilledraw n).trans (interior_mono (hnextsub n))
  have hsphere (n) : range (sphere n (label n)) ⊆ _root_.frontier (seq n).region := by
    intro x hx
    rw [(seq n).frontier]
    exact mem_iUnion₂.mpr ⟨label n, hlabelalive n, hx⟩
  have hend (i : {i // i ∈ (seq N).alive}) :=
    exists_proper_neck_end_of_infinite_updates g hepsrec hcompact label i.val
      (hfair i.val i.property)
      sphere (fun n hn => congrArg (RecordedNeckSphere.map g eps)
        (hunchanged n i.val (Ne.symm hn)))
      P hsource (fun _ => Diffeomorph.refl I2 (Sphere 2) ∞) hlower hupper
      (fun n => (seq n).region) hmono hcontained hinter hsphere hfilled
      point neck hcontrolled hband
  choose select hselect hlabel hcover Θ hsm hinj hproper hembed hwhole hinitial hfirst hbase hscalar
    using hend
  let Ind := {i // i ∈ (seq N).alive}
  have hialive (i : Ind) (n) : i.val ∈ (seq n).alive := by
    rcases le_total n N with hn | hn
    · exact hanti hn i.property
    · exact (halive n hn).symm ▸ i.property
  have hinitialbase (i : Ind) : sphere 0 i.val = (S₀.sphere i.val).map := by
    dsimp only [sphere]
    rw [hs0]
  have hlowers (n) : P n '' (univ ×ˢ ({0} : Set ℝ)) ⊆ range (sphere n (label n)) := by
    rintro x ⟨⟨z, t⟩, ⟨_, ht⟩, hx⟩
    have : t = 0 := ht
    subst t
    exact ⟨z, (hlower n z).symm.trans hx⟩
  have huppers (n) : P n '' (univ ×ˢ ({1} : Set ℝ)) ⊆ range (sphere (n + 1) (label n)) := by
    rintro x ⟨⟨z, t⟩, ⟨_, ht⟩, hx⟩
    have : t = 1 := ht
    subst t
    exact ⟨z, (hupper n z).symm.trans hx⟩
  have hcross (i j : Ind) (hij : i ≠ j) (a b) :
      Disjoint (P (select i a) '' (univ ×ˢ Icc (0 : ℝ) 1))
        (P (select j b) '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
    apply OpenPartialHomeomorph.disjoint_cylinder_images_of_disjoint_frontier_faces
      label (fun n i => range (sphere n i)) (fun n => (P n).toOpenPartialHomeomorph)
      hsource hlowers huppers (fun n i hn => by
        dsimp only [sphere]
        rw [hunchanged n i (Ne.symm hn)]) (fun n => (seq n).region) hmono
      hcontained hinter hsphere hfilled (select i a) (select j b)
    · rw [hlabel i a, hlabel j b]
      exact fun h => hij (Subtype.ext h)
    · rw [hlabel i a, hlabel j b]
      exact (seq _).disjoint (hialive i _) (hialive j _) (fun h => hij (Subtype.ext h))
  have hdisjoint : Pairwise (fun i j : Ind => Disjoint
      (Θ i '' (univ ×ˢ Ici (0 : ℝ))) (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) := by
    intro i j hij
    rw [hwhole i, hwhole j]
    exact disjoint_iUnion_left.mpr
      (fun a => disjoint_iUnion_right.mpr (fun b => hcross i j hij a b))
  let _ : Finite Ind := (seq N).alive.finite_toSet.to_subtype
  let labels (n) : Ind := ⟨label (N + n), halive _ (Nat.le_add_right N n) ▸ hlabelalive _⟩
  have hopen : IsOpen (⋃ n, (seq (N + n)).region) := by
    apply DifferentialGeometry.Topology.isOpen_iUnion_of_recurrent_frontier_updates
      (fun n => (seq (N + n)).region) (fun n (i : Ind) => range (sphere (N + n) i.val)) labels
    · intro n x hx
      rw [(seq (N + n)).frontier] at hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨i, halive _ (Nat.le_add_right N n) ▸ hi⟩, hxi⟩
    · intro n i hn
      dsimp only [sphere]
      rw [show N + (n + 1) = (N + n) + 1 by omega,
        hunchanged _ i.val (fun h => hn (Subtype.ext h.symm))]
    · intro n
      simpa only [Nat.add_assoc] using hfilled (N + n)
    · intro i a
      obtain ⟨n, hn, hgt⟩ := (hfair i.val i.property).exists_gt (N + a)
      refine ⟨n - N, by omega, ?_⟩
      apply Subtype.ext
      change label (N + (n - N)) = i.val
      rw [Nat.add_sub_of_le (by omega)]
      exact hn
  have htailrange (n) : (seq (N + n + 1)).region =
      (seq (N + n)).region ∪ P (N + n) '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hnexttail (N + n) (Nat.le_add_right N n)]
    exact hrange (N + n)
  have hcoverall : (⋃ n, (seq (N + n)).region) =
      (seq N).region ∪ ⋃ i : Ind, Θ i '' (univ ×ˢ Ici (0 : ℝ)) := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro n
      induction n with
      | zero => exact subset_union_left
      | succ n ih =>
        rw [show N + (n + 1) = N + n + 1 by omega, htailrange n]
        apply union_subset ih
        intro x hx
        right
        let i : Ind := labels n
        obtain ⟨k, hk⟩ := (hcover i (N + n)).mp rfl
        refine mem_iUnion.mpr ⟨i, ?_⟩
        rw [hwhole i]
        exact mem_iUnion.mpr ⟨k, hk.symm ▸ hx⟩
    · apply union_subset
      · exact subset_iUnion (fun n => (seq (N + n)).region) 0
      · apply iUnion_subset
        intro i
        rw [hwhole i]
        apply iUnion_subset
        intro n
        exact (hcontained (select i n)).trans ((hmono (by omega :
          select i n + 1 ≤ N + (select i n + 1))).trans
          (subset_iUnion (fun n => (seq (N + n)).region) (select i n + 1)))
  have hendclosed (i : Ind) : IsClosed (Θ i '' (univ ×ˢ Ici (0 : ℝ))) := by
    have heq : Θ i '' (univ ×ˢ Ici (0 : ℝ)) =
        range (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) := by
      ext x
      constructor
      · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, hx⟩
        exact ⟨(z, ⟨t, ht⟩), hx⟩
      · rintro ⟨⟨z, t⟩, hx⟩
        exact ⟨(z, t.val), ⟨mem_univ _, t.property⟩, hx⟩
    rw [heq]
    exact (hproper i).isClosed_range
  have hfull : (seq N).region ∪ ⋃ i : Ind, Θ i '' (univ ×ˢ Ici (0 : ℝ)) = univ := by
    apply IsClopen.eq_univ
    · refine ⟨(seq N).compact.isClosed.union (isClosed_iUnion_of_finite hendclosed), ?_⟩
      rw [← hcoverall]
      exact hopen
    · exact (seq N).nonempty.mono subset_union_left
  have hsubset : S₀.region ⊆ (seq N).region := hsub.trans (hmono (Nat.zero_le N))
  have halivesub : (seq N).alive ⊆ S₀.alive := (hanti (Nat.zero_le N)).trans hbasealive
  have hpointwise (alpha : ℝ) (hsmall : alpha < 1 / 11) (hreserve : 13000 * eps ≤ alpha)
      (i : Ind) (x : M) (hx : x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ))) :
      Nonempty (SpatialNeck g alpha x) := by
    rw [hwhole i] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact (neck (select i n)).nonempty_at_of_mem_image_central_band hsmall hreserve
      (hcentral (select i n) hn)
  refine ⟨seq N, hsubset, halivesub, Θ, ?_, hdisjoint, hfull, hpointwise⟩
  intro i
  have hface : range (S₀.sphere i.val).map ⊆ S₀.region := fun x hx =>
    S₀.compact.isClosed.frontier_subset
      (S₀.frontier.symm ▸ mem_iUnion₂.mpr ⟨i.val, halivesub i.property, hx⟩)
  have hbase' (z) : Θ i (z, 0) = RecordedNeckSphere.map g eps (S₀.sphere i.val) z :=
    (hbase i z).trans (congrFun (hinitialbase i) z)
  have hinitial' : Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ S₀.region = range (S₀.sphere i.val).map := by
    ext x
    constructor
    · intro hx
      have hx' := (hinitial i ▸ (show x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ (seq 0).region from
        ⟨hx.1, hsub hx.2⟩)).1
      simpa only [hinitialbase i] using hx'
    · rintro ⟨z, hz⟩
      exact ⟨⟨(z, 0), ⟨mem_univ _, by norm_num⟩, (hbase' z).trans hz⟩, hface ⟨z, hz⟩⟩
  refine ⟨hsm i, hinj i, hproper i, hembed i, hinitial', hbase', hscalar i,
    point (select i 0), neck (select i 0), P (select i 0), ?_,
    hsource (select i 0), hfirst i, hcontrolled (select i 0)⟩
  obtain ⟨z, hz⟩ := hpoint (select i 0)
  exact ⟨z, (hbase' z).symm.trans ((hfirst i z 0 (by norm_num)).trans
    ((hlower (select i 0) z).trans hz))⟩

private theorem NeckFrontierState.exists_original_end_family
    [PreconnectedSpace M] [NoncompactSpace M]
    (S₀ : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (hepsrec : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B})
    (allNeck : ∀ x : M, x ∉ interior S₀.region → Nonempty (SpatialNeck g eps x)) :
    ∃ S : NeckFrontierState g eps ι, S₀.region ⊆ S.region ∧ S.alive ⊆ S₀.alive ∧
      ∃ Θ : {i // i ∈ S.alive} → Cylinder → M,
        (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
          InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
          IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
          (let U : TopologicalSpace.Opens Cylinder :=
            ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
           IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
          Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ S₀.region = range (S₀.sphere i.val).map ∧
          (∀ z, Θ i (z, 0) = RecordedNeckSphere.map g eps (S₀.sphere i.val) z) ∧
          (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
            T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
          ∃ (p : M) (nk : SpatialNeck g eps p)
            (P : PartialDiffeomorph IC I3 Cylinder M ∞),
            p ∈ range (S₀.sphere i.val).map ∧
            univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
            (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
            P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
        Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
          (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
        S.region ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ := by
  obtain ⟨process, selected, hzero, hmono, hanti, hselected, hsteps, N, hne, hstable, hN, hfair⟩ :=
    NeckFrontierState.exists_fair_process g eps ι S₀ heps hepsstep allNeck
  obtain ⟨S, hsub, halive, Θ, hends, hdisjoint, hfull, _⟩ :=
    NeckFrontierState.exists_original_end_family_of_fair_process g eps ι S₀ hepsrec hcompact
    process selected hzero hmono hanti hselected hsteps N hne hstable hN
    (fun i hi => (hfair i hi).mono
      (s := {n | OrdinaryNeckMoveAt g eps ι (process n) (process (n + 1)) i ∧ selected n = i})
      (fun _ hn => hn.2))
  exact ⟨S, hsub, halive, Θ, hends, hdisjoint, hfull⟩

private theorem NeckFrontierState.exists_saved_end_family_of_fair_process
    [PreconnectedSpace M]
    (S₀ : NeckFrontierState g eps ι)
    (hepsrec : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B})
    (process : ℕ → NeckFrontierState g eps ι) (selected : ℕ → ι)
    (hzero : process 0 = S₀)
    (hmono : Monotone (fun n => (process n).region))
    (hanti : Antitone (fun n => (process n).alive))
    (hselected : ∀ n, selected n ∈ (process n).alive)
    (hsteps : ∀ n, OrdinaryNeckMoveAt g eps ι (process n) (process (n + 1)) (selected n) ∨
      ((process (n + 1)).alive ⊂ (process n).alive ∧
        (process (n + 1)).sphere = (process n).sphere))
    (N : ℕ) (hne : (process N).alive.Nonempty)
    (hstable : ∀ n, N ≤ n → (process n).alive = (process N).alive)
    (hN : ∀ n, N ≤ n → OrdinaryNeckMoveAt g eps ι (process n) (process (n + 1)) (selected n))
    (hfair : ∀ i ∈ (process N).alive, {n | selected n = i}.Infinite) :
    ∃ S : NeckFrontierState g eps ι, S₀.region ⊆ S.region ∧ S.alive ⊆ S₀.alive ∧
      S.sphere = S₀.sphere ∧
      IsConnected S.region ∧
      ∃ Θ : {i // i ∈ S.alive} → Cylinder → M,
        (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
          InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
          IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
          (let U : TopologicalSpace.Opens Cylinder :=
            ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
           IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
          Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ S.region = range (S₀.sphere i.val).map ∧
          (∀ z, Θ i (z, 0) = RecordedNeckSphere.map g eps (S₀.sphere i.val) z) ∧
          (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
            T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
          ∃ (p : M) (nk : SpatialNeck g eps p)
            (P : PartialDiffeomorph IC I3 Cylinder M ∞),
            p ∈ range (S₀.sphere i.val).map ∧
            univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
            (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
            P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
        Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
          (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
        S.region ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ ∧
        ∀ alpha : ℝ, alpha < 1 / 11 → 13000 * eps ≤ alpha →
          ∀ i x, x ∈ Θ i '' (univ ×ˢ Ici (0 : ℝ)) →
            Nonempty (SpatialNeck g alpha x) := by
  classical
  obtain ⟨late, hsub, halive, Θ, hends, hdisjoint, hfull, hpointwise⟩ :=
    NeckFrontierState.exists_original_end_family_of_fair_process g eps ι S₀ hepsrec hcompact
      process selected hzero hmono hanti hselected hsteps N hne hstable hN hfair
  let Ind := {i // i ∈ late.alive}
  let _ : Finite Ind := late.alive.finite_toSet.to_subtype
  let E (i : Ind) := Θ i '' (univ ×ˢ Ici (0 : ℝ))
  let U (i : Ind) := Θ i '' (univ ×ˢ Ioi (0 : ℝ))
  let F (i : Ind) (z : Sphere 2 × ℝ≥0) := Θ i (z.1, z.2.val)
  have hErange (i) : E i = range (F i) := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, hx⟩
      exact ⟨(z, ⟨t, ht⟩), hx⟩
    · rintro ⟨⟨z, t⟩, hx⟩
      exact ⟨(z, t.val), ⟨mem_univ _, t.property⟩, hx⟩
  have hUimage (i) : U i = F i '' (univ ×ˢ Ioi (0 : ℝ≥0)) := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, hx⟩
      exact ⟨(z, ⟨t, ht.le⟩), ⟨mem_univ _, ht⟩, hx⟩
    · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, hx⟩
      exact ⟨(z, t.val), ⟨mem_univ _, ht⟩, hx⟩
  have hbase (i z) : F i (z, 0) = RecordedNeckSphere.map g eps (S₀.sphere i.val) z :=
    (hends i).2.2.2.2.2.1 z
  have hproper (i) : IsProperMap (F i) := (hends i).2.2.1
  have hFcontinuous (i) : Continuous (F i) := (hproper i).continuous
  have hFinj (i) : Function.Injective (F i) := by
    intro z w h
    have heq := (hends i).2.1 (show (z.1, z.2.val) ∈ univ ×ˢ Ici (0 : ℝ) from
      ⟨mem_univ _, z.2.property⟩) (show (w.1, w.2.val) ∈ univ ×ˢ Ici (0 : ℝ) from
      ⟨mem_univ _, w.2.property⟩) h
    have hfst : z.1 = w.1 := congrArg (fun q : Sphere 2 × ℝ => q.1) heq
    have hsnd : z.2.val = w.2.val := congrArg (fun q : Sphere 2 × ℝ => q.2) heq
    exact Prod.ext hfst (Subtype.ext hsnd)
  have hclosure (i) : closure (U i) = E i := by
    rw [hUimage, hErange]
    exact DifferentialGeometry.Topology.closure_image_positive_half_cylinder_of_isProperMap
      (F i) (hproper i)
  have hdiff (i) : E i \ U i = range (S₀.sphere i.val).map := by
    rw [hErange, hUimage,
      DifferentialGeometry.Topology.range_sdiff_image_positive_half_cylinder (F i) (hFinj i)]
    exact congrArg range (funext (hbase i))
  have hopen (i) : IsOpen (U i) := by
    let V : TopologicalSpace.Opens Cylinder :=
      ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
    have hembed : IsSmoothEmbedding IC I3 ∞ (fun z : V => Θ i z) := (hends i).2.2.2.1
    have hh := _root_.Manifold.isOpen_range_of_isSmoothEmbedding (by
      simp [ThreeSpace]) hembed
    convert hh using 1
    exact (image_eq_range (Θ i) (univ ×ˢ Ioi (0 : ℝ)))
  have hUsub (i) : U i ⊆ E i := image_mono (prod_mono_right Ioi_subset_Ici_self)
  let D := (⋃ i, U i)ᶜ
  have hBcompact (i : Ind) : IsCompact (range (S₀.sphere i.val).map) := by
    rw [← congrArg range (funext (hbase i))]
    apply isCompact_range
    exact (hFcontinuous i).comp (continuous_id.prodMk continuous_const)
  have hDcompact : IsCompact D :=
    DifferentialGeometry.Topology.isCompact_compl_iUnion_of_compact_remainders late.region
      late.compact U E hopen (fun i => by rw [hdiff i]; exact hBcompact i) hfull
  have hDsub : S₀.region ⊆ D := by
    intro x hx hxu
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxu
    have hxbase : x ∈ range (S₀.sphere i.val).map := (hends i).2.2.2.2.1 ▸ ⟨hUsub i hxi, hx⟩
    exact ((hdiff i).symm ▸ hxbase).2 hxi
  have hDfront : _root_.frontier D = ⋃ i : Ind, range (S₀.sphere i.val).map := by
    have hf := DifferentialGeometry.Topology.frontier_compl_iUnion_of_finite_disjoint_closures
      U hopen (by simpa only [hclosure] using hdisjoint)
    simpa only [D, hclosure, hdiff] using hf
  have hDregular : closure (interior D) = D := by
    apply DifferentialGeometry.Topology.closure_interior_eq_of_frontier_subset_closure_interior
      hDcompact.isClosed
    rw [hDfront]
    apply iUnion_subset
    intro i
    have hface : range (S₀.sphere i.val).map ⊆ S₀.region := fun x hx =>
      S₀.compact.isClosed.frontier_subset
        (S₀.frontier.symm ▸ mem_iUnion₂.mpr ⟨i.val, halive i.property, hx⟩)
    apply hface.trans
    rw [← S₀.regular]
    exact closure_mono (interior_mono hDsub)
  have hDE (i) : E i ∩ D = range (S₀.sphere i.val).map := by
    rw [inter_comm]
    exact (DifferentialGeometry.Topology.compl_iUnion_inter_of_pairwise_disjoint U E hUsub
      hdisjoint i).trans (hdiff i)
  have hDfull : D ∪ ⋃ i, E i = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ⋃ i, U i
    · right
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, hUsub i hxi⟩
    · exact Or.inl hx
  have hDconnect : IsConnected D := by
    refine ⟨S₀.nonempty.mono hDsub, ?_⟩
    apply DifferentialGeometry.Topology.isPreconnected_of_finite_closed_attachments E
      hDcompact.isClosed (fun i => hclosure i ▸ isClosed_closure)
    · intro i j hij
      rw [(hdisjoint hij).inter_eq]
      exact empty_subset _
    · intro i
      rw [inter_comm, hDE i]
      exact RecordedNeckSphere.isPreconnected_range g eps (S₀.sphere i.val)
    · rw [hDfull]
      exact isPreconnected_univ
  let saved : NeckFrontierState g eps ι :=
    { region := D
      compact := hDcompact
      nonempty := S₀.nonempty.mono hDsub
      regular := hDregular
      alive := late.alive
      sphere := S₀.sphere
      frontier := by
        rw [hDfront]
        ext x
        constructor
        · intro hx
          obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
          exact mem_iUnion₂.mpr ⟨i.val, i.property, hxi⟩
        · intro hx
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
      disjoint := fun i hi j hj hij => S₀.disjoint (halive hi) (halive hj) hij }
  refine ⟨saved, hDsub, halive, rfl, hDconnect, Θ, ?_, hdisjoint, hDfull, hpointwise⟩
  intro i
  obtain ⟨hsm, hi, hp, he, _, hb, hd, hfirst⟩ := hends i
  exact ⟨hsm, hi, hp, he, hDE i, hb, hd, hfirst⟩

private theorem NeckFrontierState.exists_saved_end_family
    [PreconnectedSpace M] [NoncompactSpace M]
    (S₀ : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (hepsrec : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B})
    (allNeck : ∀ x : M, x ∉ interior S₀.region → Nonempty (SpatialNeck g eps x)) :
    ∃ S : NeckFrontierState g eps ι, S₀.region ⊆ S.region ∧ S.alive ⊆ S₀.alive ∧
      S.sphere = S₀.sphere ∧
      IsConnected S.region ∧
      ∃ Θ : {i // i ∈ S.alive} → Cylinder → M,
        (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
          InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
          IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
          (let U : TopologicalSpace.Opens Cylinder :=
            ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
           IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
          Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ S.region = range (S₀.sphere i.val).map ∧
          (∀ z, Θ i (z, 0) = RecordedNeckSphere.map g eps (S₀.sphere i.val) z) ∧
          (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
            T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
          ∃ (p : M) (nk : SpatialNeck g eps p)
            (P : PartialDiffeomorph IC I3 Cylinder M ∞),
            p ∈ range (S₀.sphere i.val).map ∧
            univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
            (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
            P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
        Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
          (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
        S.region ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ := by
  obtain ⟨process, selected, hzero, hmono, hanti, hselected, hsteps, N, hne, hstable, hN, hfair⟩ :=
    NeckFrontierState.exists_fair_process g eps ι S₀ heps hepsstep allNeck
  obtain ⟨S, hsub, halive, hsphere, hconn, Θ, hends, hdisjoint, hfull, _⟩ :=
    NeckFrontierState.exists_saved_end_family_of_fair_process g eps ι S₀ hepsrec hcompact
    process selected hzero hmono hanti hselected hsteps N hne hstable hN
    (fun i hi => (hfair i hi).mono
      (s := {n | OrdinaryNeckMoveAt g eps ι (process n) (process (n + 1)) i ∧ selected n = i})
      (fun _ hn => hn.2))
  exact ⟨S, hsub, halive, hsphere, hconn, Θ, hends, hdisjoint, hfull⟩

private theorem NeckFrontierState.exists_end_family
    [PreconnectedSpace M] [NoncompactSpace M]
    (S₀ : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (hepsrec : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B})
    (allNeck : ∀ x : M, x ∉ interior S₀.region → Nonempty (SpatialNeck g eps x)) :
    ∃ S : NeckFrontierState g eps ι, S₀.region ⊆ S.region ∧ IsConnected S.region ∧
      ∃ Θ : {i // i ∈ S.alive} → Cylinder → M,
        (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
          InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
          IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
          (let U : TopologicalSpace.Opens Cylinder :=
            ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
           IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
          Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ S.region = range (S.sphere i.val).map ∧
          (∀ z, Θ i (z, 0) = RecordedNeckSphere.map g eps (S.sphere i.val) z) ∧
          (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
            T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
          ∃ (p : M) (nk : SpatialNeck g eps p)
            (P : PartialDiffeomorph IC I3 Cylinder M ∞),
            p ∈ range (S.sphere i.val).map ∧
            univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
            (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
            P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
        Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
          (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
        S.region ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ := by
  obtain ⟨S, hsub, _, hsphere, hconnected, Θ, hends, hdisjoint, hfull⟩ :=
    NeckFrontierState.exists_saved_end_family g eps ι S₀ heps hepsstep hepsrec hcompact allNeck
  refine ⟨S, hsub, hconnected, Θ, ?_, hdisjoint, hfull⟩
  intro i
  simpa only [hsphere] using hends i

private theorem NeckFrontierState.exists_proper_end_of_process
    (S₀ : NeckFrontierState g eps ι)
    (hepsrec : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B})
    (seq : ℕ → NeckFrontierState g eps ι) (hseq0 : seq 0 = S₀)
    (hmono : Monotone (fun n => (seq n).region))
    (hanti : Antitone (fun n => (seq n).alive))
    (hsteps : ∀ n, OrdinaryNeckMove g eps ι (seq n) (seq (n + 1)) ∨
      ((seq (n + 1)).alive ⊂ (seq n).alive ∧ (seq (n + 1)).sphere = (seq n).sphere))
    (N : ℕ) (hN : ∀ n, N ≤ n → OrdinaryNeckMove g eps ι (seq n) (seq (n + 1))) :
    ∃ i ∈ S₀.alive, ∃ Θ : Cylinder → M,
      ContMDiffOn IC I3 ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
      (let U : TopologicalSpace.Opens Cylinder :=
        ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
       IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ z)) ∧
      Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ S₀.region = range (S₀.sphere i).map ∧
      (∀ z, Θ (z, 0) = RecordedNeckSphere.map g eps (S₀.sphere i) z) ∧
      (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
        T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ (z, t.val))) ∧
      ∃ (p : M) (nk : SpatialNeck g eps p) (P : PartialDiffeomorph IC I3 Cylinder M ∞),
        p ∈ range (S₀.sphere i).map ∧
        univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
        (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ (z, t) = P (z, t)) ∧
        P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
  classical
  let event := fun n => OrdinaryNeckMove g eps ι (seq n) (seq (n + 1))
  have hinfinite : {n | event n}.Infinite :=
    (Ici_infinite N).mono (fun n hn => hN n hn)
  have hreturn (n) (hn : ¬ event n) : (seq (n + 1)).sphere = (seq n).sphere :=
    ((hsteps n).resolve_left hn).2
  obtain ⟨s, hsm, hsevent, _, _, _, hs0, hsucc⟩ :=
    DifferentialGeometry.Topology.exists_strictMono_event_subsequence hinfinite
      (fun n => (seq n).sphere) hreturn
  have hchoice (n) := (hsevent n).2
  choose label hlabel point neck P hsource hrange hlower hupper hunchanged hinter hfilled
    hcontrolled hband hpoint hcentral using hchoice
  have hlabels : (range label).Finite := S₀.alive.finite_toSet.subset (by
    rintro i ⟨n, rfl⟩
    rw [← hseq0]
    exact hanti (Nat.zero_le (s n)) (hlabel n))
  let sphere := fun n i => RecordedNeckSphere.map g eps ((seq (s n)).sphere i)
  have hsunchanged (n i) (hni : label n ≠ i) : sphere (n + 1) i = sphere n i := by
    dsimp only [sphere]
    rw [hsucc n, hunchanged n i (Ne.symm hni)]
  have hupper' (n z) : P n (z, 1) = sphere (n + 1) (label n) z := by
    dsimp only [sphere]
    rw [hsucc n]
    exact hupper n z
  have hsmono : Monotone (fun n => (seq (s n)).region) :=
    fun a b hab => hmono (hsm.monotone hab)
  have hcontained (n) : P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ (seq (s (n + 1))).region := by
    apply Subset.trans _ (hmono (Nat.succ_le_of_lt (hsm (Nat.lt_succ_self n))))
    change P n '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ (seq (s n + 1)).region
    rw [hrange n]
    exact subset_union_right
  have hsphere (n) : range (sphere n (label n)) ⊆ _root_.frontier (seq (s n)).region := by
    intro x hx
    rw [(seq (s n)).frontier]
    exact mem_iUnion₂.mpr ⟨label n, hlabel n, hx⟩
  have hfilled' (n) : range (sphere n (label n)) ⊆ interior (seq (s (n + 1))).region :=
    (hfilled n).trans
      (interior_mono (hmono (Nat.succ_le_of_lt (hsm (Nat.lt_succ_self n)))))
  obtain ⟨i, occurrence, hoccmono, hocclabel, _⟩ :=
    hlabels.exists_strictMono_enumeration_fiber
  have hifiber : {n | label n = i}.Infinite :=
    (Set.infinite_range_of_injective hoccmono.injective).mono (by
      rintro n ⟨m, rfl⟩
      exact hocclabel m)
  obtain ⟨select, _, hsame, _, Θ, hcont, hinj, hproper, hembed, _, hinitial,
    hfirst, hbase, hscalar⟩ :=
    exists_proper_neck_end_of_infinite_updates g hepsrec hcompact label i hifiber sphere
      (fun n => hsunchanged n i) P hsource (fun _ => Diffeomorph.refl I2 (Sphere 2) ∞)
      hlower hupper'
      (fun n => (seq (s n)).region) hsmono hcontained hinter hsphere hfilled'
      point neck hcontrolled hband
  have hilabel : i ∈ S₀.alive := by
    rw [← hseq0]
    have hi := hanti (Nat.zero_le (s (select 0))) (hlabel (select 0))
    simpa only [hsame] using hi
  have hlow : range (S₀.sphere i).map ⊆ S₀.region := fun x hx =>
    S₀.compact.isClosed.frontier_subset (S₀.frontier.symm ▸ mem_iUnion₂.mpr ⟨i, hilabel, hx⟩)
  have hsphere0 : sphere 0 i = (S₀.sphere i).map := by
    dsimp only [sphere]
    rw [hs0, hseq0]
  have hinitial' : Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ S₀.region = range (S₀.sphere i).map := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ (seq (s 0)).region :=
        ⟨hx.1, hmono (Nat.zero_le (s 0)) (by simpa only [hseq0] using hx.2)⟩
      have hxbase := (hinitial ▸ hx').1
      simpa only [hsphere0] using hxbase
    · intro hx
      obtain ⟨z, hz⟩ := hx
      have heq : Θ (z, 0) = RecordedNeckSphere.map g eps (S₀.sphere i) z :=
        (hbase z).trans (congrFun hsphere0 z)
      exact ⟨⟨(z, 0), ⟨mem_univ _, by norm_num⟩, heq.trans hz⟩, hlow ⟨z, hz⟩⟩
  have hbase' (z) : Θ (z, 0) = RecordedNeckSphere.map g eps (S₀.sphere i) z :=
    (hbase z).trans (congrFun hsphere0 z)
  refine ⟨i, hilabel, Θ, hcont, hinj, hproper, hembed, hinitial', hbase', hscalar,
    point (select 0), neck (select 0), P (select 0), ?_, hsource (select 0), hfirst,
    hcontrolled (select 0)⟩
  obtain ⟨z, hz⟩ := hpoint (select 0)
  refine ⟨z, ?_⟩
  exact (hbase' z).symm.trans ((hfirst z 0 (by norm_num)).trans
    ((hlower (select 0) z).trans hz))

private theorem NeckFrontierState.exists_proper_end
    [PreconnectedSpace M] [NoncompactSpace M]
    (S₀ : NeckFrontierState g eps ι)
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (hepsrec : eps ≤ 1 / 156000)
    (hcompact : ∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B})
    (allNeck : ∀ x : M, x ∉ interior S₀.region → Nonempty (SpatialNeck g eps x)) :
    ∃ i ∈ S₀.alive, ∃ Θ : Cylinder → M,
      ContMDiffOn IC I3 ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
      IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
      (let U : TopologicalSpace.Opens Cylinder :=
        ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
       IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ z)) ∧
      Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ S₀.region = range (S₀.sphere i).map ∧
      (∀ z, Θ (z, 0) = RecordedNeckSphere.map g eps (S₀.sphere i) z) ∧
      (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
        T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ (z, t.val))) ∧
      ∃ (p : M) (nk : SpatialNeck g eps p) (P : PartialDiffeomorph IC I3 Cylinder M ∞),
        p ∈ range (S₀.sphere i).map ∧
        univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
        (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ (z, t) = P (z, t)) ∧
        P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
  obtain ⟨seq, hseq0, hmono, hanti, hsteps, N, hN⟩ :=
    NeckFrontierState.exists_ordinary_tail g eps ι S₀ heps hepsstep allNeck
  exact NeckFrontierState.exists_proper_end_of_process g eps ι S₀ hepsrec hcompact
    seq hseq0 hmono hanti hsteps N hN

theorem exists_spatial_neck_proper_end_with_first_slab_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → W.Nonempty → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          (∀ x : M, x ∉ interior W → Nonempty (SpatialNeck g eps x)) →
          (∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B}) →
          ∃ (i : ι) (Θ : Cylinder → M),
            ContMDiffOn IC I3 ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
            InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
            IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
            (let U : TopologicalSpace.Opens Cylinder :=
              ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
             IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ z)) ∧
            Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ W = range (fun z => (neck i).map (z, level i)) ∧
            (∀ z, Θ (z, 0) = (neck i).map (z, level i)) ∧
            (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
              T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ (z, t.val))) ∧
            ∃ (p : M) (nk : SpatialNeck g eps p)
              (P : PartialDiffeomorph IC I3 Cylinder M ∞),
              p ∈ range (fun z => (neck i).map (z, level i)) ∧
              univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
              (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ (z, t) = P (z, t)) ∧
              P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
                nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
  classical
  let eta₁ := Classical.choose (exists_spatial_neck_level_graph_tolerance.{u})
  let eta₂ := Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v})
  have heta₁ : 0 < eta₁ :=
    (Classical.choose_spec (exists_spatial_neck_level_graph_tolerance.{u})).1
  have heta₂ : 0 < eta₂ :=
    (Classical.choose_spec (exists_spatial_neck_finite_frontier_step_tolerance.{u, v})).1
  refine ⟨min eta₁ (min eta₂ (1 / 156000)), lt_min heta₁ (lt_min heta₂ (by norm_num)), ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hne hreg ι _ point neck level hlevel hpair
    hfront hneck hscalar
  let _ : Fintype ι := Fintype.ofFinite ι
  let sphere : ι → RecordedNeckSphere g eps := fun i =>
    ⟨point i, neck i, level i, hlevel i, Diffeomorph.refl I2 (Sphere 2) ∞⟩
  let S : NeckFrontierState g eps ι :=
    { region := W
      compact := hW
      nonempty := hne
      regular := hreg
      alive := Finset.univ
      sphere := sphere
      frontier := by
        change frontier W = ⋃ i ∈ Finset.univ, range (fun q => (neck i).map (q, level i))
        simpa only [Finset.mem_univ, iUnion_true] using hfront
      disjoint := fun i _ j _ hij => hpair hij }
  obtain ⟨i, _, Θ, hsm, hinj, hproper, hembed, hinitial, hbase, hdiverge, hfirst⟩ :=
    NeckFrontierState.exists_proper_end g eps ι S
      (heps.trans (min_le_left _ _))
      (heps.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (heps.trans ((min_le_right _ _).trans (min_le_right _ _))) hscalar hneck
  exact ⟨i, Θ, hsm, hinj, hproper, hembed, hinitial, hbase, hdiverge, hfirst⟩

theorem exists_spatial_neck_proper_end_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → W.Nonempty → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          (∀ x : M, x ∉ interior W → Nonempty (SpatialNeck g eps x)) →
          (∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B}) →
          ∃ (i : ι) (Θ : Cylinder → M),
            ContMDiffOn IC I3 ∞ Θ (univ ×ˢ Ici (0 : ℝ)) ∧
            InjOn Θ (univ ×ˢ Ici (0 : ℝ)) ∧
            IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ (z.1, z.2.val)) ∧
            (let U : TopologicalSpace.Opens Cylinder :=
              ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
             IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ z)) ∧
            Θ '' (univ ×ˢ Ici (0 : ℝ)) ∩ W = range (fun z => (neck i).map (z, level i)) ∧
            (∀ z, Θ (z, 0) = (neck i).map (z, level i)) ∧
            ∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
              T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ (z, t.val)) := by
  obtain ⟨eta, heta, h⟩ := exists_spatial_neck_proper_end_with_first_slab_tolerance.{u, v}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hne hreg ι _ point neck level hlevel hpair
    hfront hneck hscalar
  obtain ⟨i, Θ, hsm, hinj, hproper, hembed, hinitial, hbase, hdiverge, _⟩ :=
    h eps heps M g W hW hne hreg ι point neck level hlevel hpair hfront hneck hscalar
  exact ⟨i, Θ, hsm, hinj, hproper, hembed, hinitial, hbase, hdiverge⟩

theorem exists_spatial_neck_finite_end_decomposition_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → W.Nonempty → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          (∀ x : M, x ∉ interior W → Nonempty (SpatialNeck g eps x)) →
          (∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B}) →
          ∃ (K : Set M) (m : ℕ) (Θ : Fin m → Cylinder → M),
            W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
            (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
                T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
            Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
              (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
            frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
            K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ := by
  classical
  let eta₁ := Classical.choose (exists_spatial_neck_level_graph_tolerance.{u})
  let eta₂ := Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v})
  have heta₁ : 0 < eta₁ :=
    (Classical.choose_spec (exists_spatial_neck_level_graph_tolerance.{u})).1
  have heta₂ : 0 < eta₂ :=
    (Classical.choose_spec (exists_spatial_neck_finite_frontier_step_tolerance.{u, v})).1
  refine ⟨min eta₁ (min eta₂ (1 / 156000)), lt_min heta₁ (lt_min heta₂ (by norm_num)), ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hne hreg ι _ point neck level hlevel hpair
    hfront hneck hscalar
  let _ : Fintype ι := Fintype.ofFinite ι
  let sphere : ι → RecordedNeckSphere g eps := fun i =>
    ⟨point i, neck i, level i, hlevel i, Diffeomorph.refl I2 (Sphere 2) ∞⟩
  let S : NeckFrontierState g eps ι :=
    { region := W
      compact := hW
      nonempty := hne
      regular := hreg
      alive := Finset.univ
      sphere := sphere
      frontier := by
        change frontier W = ⋃ i ∈ Finset.univ, range (fun q => (neck i).map (q, level i))
        simpa only [Finset.mem_univ, iUnion_true] using hfront
      disjoint := fun i _ j _ hij => hpair hij }
  obtain ⟨T, hsub, hconnect, Θ, hends, hdisjoint, hfull⟩ :=
    NeckFrontierState.exists_end_family g eps ι S
      (heps.trans (min_le_left _ _))
      (heps.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (heps.trans ((min_le_right _ _).trans (min_le_right _ _))) hscalar hneck
  let Ind := {i // i ∈ T.alive}
  let _ : Fintype Ind := T.alive.fintypeCoeSort
  let e : Ind ≃ Fin (Fintype.card Ind) := Fintype.equivFin Ind
  let ends (i : Fin (Fintype.card Ind)) := Θ (e.symm i)
  have hneI : Nonempty Ind := (NeckFrontierState.alive_nonempty g eps ι T).to_subtype
  let _ : Nonempty Ind := hneI
  have hbase (i : Ind) : range (fun z => Θ i (z, 0)) = range (T.sphere i.val).map :=
    congrArg range (funext (hends i).2.2.2.2.2.1)
  have hindices : (⋃ i : Fin (Fintype.card Ind), ends i '' (univ ×ˢ Ici (0 : ℝ))) =
      ⋃ i : Ind, Θ i '' (univ ×ˢ Ici (0 : ℝ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e.symm i, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨e i, ?_⟩
      simpa only [ends, Equiv.symm_apply_apply] using hxi
  refine ⟨T.region, Fintype.card Ind, ends, hsub, T.compact, hconnect, T.regular,
    Fintype.card_pos, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hsm, hinj, hp, he, hi, hb, hd, p, nk, P, hpoint, hsource, hfirst, hcontrolled⟩ :=
      hends (e.symm i)
    refine ⟨hsm, hinj, hp, he, hi.trans (hbase _).symm, hd, p, nk, P, ?_,
      hsource, hfirst, hcontrolled⟩
    exact (hbase _).symm ▸ hpoint
  · intro i j hij
    exact hdisjoint (fun h => hij (e.symm.injective h))
  · rw [T.frontier]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      let j : Ind := ⟨i, hi⟩
      refine mem_iUnion.mpr ⟨e j, ?_⟩
      change x ∈ range (fun z => Θ (e.symm (e j)) (z, 0))
      rw [e.symm_apply_apply, hbase j]
      exact hxi
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [show range (fun z => ends i (z, 0)) = range (T.sphere (e.symm i).val).map from
        hbase (e.symm i)] at hxi
      exact mem_iUnion₂.mpr ⟨(e.symm i).val, (e.symm i).property, hxi⟩
  · rw [hindices]
    exact hfull

theorem exists_spatial_neck_saved_end_decomposition_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (W : Set M),
          IsCompact W → W.Nonempty → closure (interior W) = W →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          (∀ x : M, x ∉ interior W → Nonempty (SpatialNeck g eps x)) →
          (∀ B : ℝ, IsCompact {x : M | Geometry.Curvature.metricScalarAt g x ≤ B}) →
          ∃ (K : Set M) (m : ℕ) (origin : Fin m → ι) (Θ : Fin m → Cylinder → M),
            W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
            Function.Injective origin ∧ frontier K ⊆ frontier W ∧
            (∀ i z, Θ i (z, 0) = (neck (origin i)).map (z, level (origin i))) ∧
            (∀ i, ContMDiffOn IC I3 ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding IC I3 ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (t : ℝ≥0),
                T ≤ t → B < Geometry.Curvature.metricScalarAt g (Θ i (z, t.val))) ∧
              ∃ (p : M) (nk : SpatialNeck g eps p)
                (P : PartialDiffeomorph IC I3 Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
            Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
              (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
            frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
            K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ := by
  classical
  let eta₁ := Classical.choose (exists_spatial_neck_level_graph_tolerance.{u})
  let eta₂ := Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v})
  have heta₁ : 0 < eta₁ :=
    (Classical.choose_spec (exists_spatial_neck_level_graph_tolerance.{u})).1
  have heta₂ : 0 < eta₂ :=
    (Classical.choose_spec (exists_spatial_neck_finite_frontier_step_tolerance.{u, v})).1
  refine ⟨min eta₁ (min eta₂ (1 / 156000)), lt_min heta₁ (lt_min heta₂ (by norm_num)), ?_⟩
  intro eps heps M _ _ _ _ _ _ g W hW hne hreg ι _ point neck level hlevel hpair
    hfront hneck hscalar
  let _ : Fintype ι := Fintype.ofFinite ι
  let sphere : ι → RecordedNeckSphere g eps := fun i =>
    ⟨point i, neck i, level i, hlevel i, Diffeomorph.refl I2 (Sphere 2) ∞⟩
  let S : NeckFrontierState g eps ι :=
    { region := W
      compact := hW
      nonempty := hne
      regular := hreg
      alive := Finset.univ
      sphere := sphere
      frontier := by
        change frontier W = ⋃ i ∈ Finset.univ, range (fun q => (neck i).map (q, level i))
        simpa only [Finset.mem_univ, iUnion_true] using hfront
      disjoint := fun i _ j _ hij => hpair hij }
  obtain ⟨T, hsub, halive, hspheres, hconnect, Θ, hends, hdisjoint, hfull⟩ :=
    NeckFrontierState.exists_saved_end_family g eps ι S
      (heps.trans (min_le_left _ _))
      (heps.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (heps.trans ((min_le_right _ _).trans (min_le_right _ _))) hscalar hneck
  let Ind := {i // i ∈ T.alive}
  let _ : Fintype Ind := T.alive.fintypeCoeSort
  let e : Ind ≃ Fin (Fintype.card Ind) := Fintype.equivFin Ind
  let ends (i : Fin (Fintype.card Ind)) := Θ (e.symm i)
  have hneI : Nonempty Ind := (NeckFrontierState.alive_nonempty g eps ι T).to_subtype
  let _ : Nonempty Ind := hneI
  have hbase (i : Ind) : range (fun z => Θ i (z, 0)) = range (T.sphere i.val).map := by
    rw [hspheres]
    exact congrArg range (funext (hends i).2.2.2.2.2.1)
  have hindices : (⋃ i : Fin (Fintype.card Ind), ends i '' (univ ×ˢ Ici (0 : ℝ))) =
      ⋃ i : Ind, Θ i '' (univ ×ˢ Ici (0 : ℝ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e.symm i, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨e i, ?_⟩
      simpa only [ends, Equiv.symm_apply_apply] using hxi
  let origin (i : Fin (Fintype.card Ind)) := (e.symm i).val
  have horigin : Function.Injective origin := fun i j h => e.symm.injective (Subtype.ext h)
  have hfrontsub : frontier T.region ⊆ frontier W := by
    rw [T.frontier]
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    rw [hspheres] at hxi
    exact S.frontier.symm ▸ mem_iUnion₂.mpr ⟨i, halive hi, hxi⟩
  have hbaseorigin (i z) : ends i (z, 0) = (neck (origin i)).map (z, level (origin i)) :=
    (hends (e.symm i)).2.2.2.2.2.1 z
  refine ⟨T.region, Fintype.card Ind, origin, ends, hsub, T.compact, hconnect, T.regular,
    Fintype.card_pos, horigin, hfrontsub, hbaseorigin, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hsm, hinj, hp, he, hi, hb, hd, p, nk, P, hpoint, hsource, hfirst, hcontrolled⟩ :=
      hends (e.symm i)
    refine ⟨hsm, hinj, hp, he, hi.trans (by rw [hspheres] at hbase; exact (hbase _).symm),
      hd, p, nk, P, ?_,
      hsource, hfirst, hcontrolled⟩
    have hbaseS : range (fun z => Θ (e.symm i) (z, 0)) = range (S.sphere (e.symm i).val).map := by
      simpa only [hspheres] using hbase (e.symm i)
    exact hbaseS.symm ▸ hpoint
  · intro i j hij
    exact hdisjoint (fun h => hij (e.symm.injective h))
  · rw [T.frontier]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      let j : Ind := ⟨i, hi⟩
      refine mem_iUnion.mpr ⟨e j, ?_⟩
      change x ∈ range (fun z => Θ (e.symm (e j)) (z, 0))
      rw [e.symm_apply_apply, hbase j]
      exact hxi
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [show range (fun z => ends i (z, 0)) = range (T.sphere (e.symm i).val).map from
        hbase (e.symm i)] at hxi
      exact mem_iUnion₂.mpr ⟨(e.symm i).val, (e.symm i).property, hxi⟩
  · rw [hindices]
    exact hfull

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/FiniteFrontierEnd.lean ======
