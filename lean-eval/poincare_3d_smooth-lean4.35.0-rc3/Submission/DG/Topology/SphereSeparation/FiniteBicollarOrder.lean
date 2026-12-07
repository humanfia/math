-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/BicollarCompactBand.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarBandExtension.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarSlices.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarSliceOrder.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarAxialOrder.lean, DifferentialGeometry/Topology/SphereSeparation/FiniteBicollarOrder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Submission.DG.Topology.SphereSeparation.BicollarComponents
import Submission.DG.Topology.SphereSeparation.BicollarLineReparametrization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarCompactBand.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {A M : Type*} [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A]
  [TopologicalSpace M] [T2Space M]
  (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ)

include hφ

omit [T2Space M] in
theorem bicollar_band_compact_connected {s t : ℝ} (hst : s ≤ t) :
    IsCompact (φ '' ((univ : Set A) ×ˢ Icc s t)) ∧
      IsConnected (φ '' ((univ : Set A) ×ˢ Icc s t)) :=
  ⟨(isCompact_univ.prod isCompact_Icc).image hφ.continuous,
    (isConnected_univ.prod (isConnected_Icc hst)).image φ hφ.continuous.continuousOn⟩


theorem bicollar_band_closure {s t : ℝ} (hst : s < t) :
    closure (φ '' ((univ : Set A) ×ˢ Ioo s t)) =
      φ '' ((univ : Set A) ×ˢ Icc s t) := by
  apply Subset.antisymm
  · apply closure_minimal
    · exact image_mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
    · exact (bicollar_band_compact_connected φ hφ hst.le).1.isClosed
  · have h := image_closure_subset_closure_image hφ.continuous
      (s := (univ : Set A) ×ˢ Ioo s t)
    rw [closure_prod_eq, closure_univ, closure_Ioo hst.ne] at h
    exact h

omit [CompactSpace A] [ConnectedSpace A] [T2Space M] in
theorem bicollar_band_interior (s t : ℝ) :
    interior (φ '' ((univ : Set A) ×ˢ Icc s t)) =
      φ '' ((univ : Set A) ×ˢ Ioo s t) := by
  let C : Set (A × ℝ) := (univ : Set A) ×ˢ Icc s t
  have hCint : interior C = (univ : Set A) ×ˢ Ioo s t := by
    dsimp only [C]
    rw [interior_prod_eq, interior_univ, interior_Icc]
  have hpre : φ ⁻¹' interior (φ '' C) = interior C := by
    rw [hφ.isOpenMap.preimage_interior_eq_interior_preimage hφ.continuous,
      preimage_image_eq _ hφ.injective]
  change interior (φ '' C) = φ '' ((univ : Set A) ×ˢ Ioo s t)
  rw [← hCint]
  apply Subset.antisymm
  · intro q hq
    obtain ⟨x, _hx, rfl⟩ := interior_subset hq
    have hx : x ∈ φ ⁻¹' interior (φ '' C) := hq
    rw [hpre] at hx
    exact ⟨x, hx, rfl⟩
  · exact hφ.isOpenMap.image_interior_subset C


theorem bicollar_band_frontier {s t : ℝ} (hst : s < t) :
    frontier (φ '' ((univ : Set A) ×ˢ Icc s t)) =
      range (fun y => φ (y, s)) ∪ range (fun y => φ (y, t)) := by
  rw [frontier, (bicollar_band_compact_connected φ hφ hst.le).1.isClosed.closure_eq,
    bicollar_band_interior φ hφ s t]
  ext q
  constructor
  · rintro ⟨⟨⟨y, z⟩, ⟨_, hzlo, hzhi⟩, rfl⟩, hnot⟩
    by_cases hzs : z = s
    · exact Or.inl ⟨y, by rw [hzs]⟩
    by_cases hzt : z = t
    · exact Or.inr ⟨y, by rw [hzt]⟩
    exact False.elim (hnot ⟨(y, z), ⟨mem_univ _,
      lt_of_le_of_ne hzlo (Ne.symm hzs), lt_of_le_of_ne hzhi hzt⟩, rfl⟩)
  · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · refine ⟨⟨(y, s), ⟨mem_univ _, le_rfl, hst.le⟩, rfl⟩, ?_⟩
      rintro ⟨⟨y', z⟩, ⟨_, hzlo, _hzhi⟩, heq⟩
      have hz := congrArg Prod.snd (hφ.injective heq)
      change z = s at hz
      exact (ne_of_gt hzlo) hz
    · refine ⟨⟨(y, t), ⟨mem_univ _, hst.le, le_rfl⟩, rfl⟩, ?_⟩
      rintro ⟨⟨y', z⟩, ⟨_, _hzlo, hzhi⟩, heq⟩
      have hz := congrArg Prod.snd (hφ.injective heq)
      change z = t at hz
      exact (ne_of_lt hzhi) hz

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarCompactBand.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarBandExtension.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

theorem connectedComponentIn_compl_frontier_eq
    {M : Type*} [TopologicalSpace M] {D : Set M}
    (hD : IsConnected D) (hDopen : IsOpen D) {x : M} (hx : x ∈ D) :
    connectedComponentIn (frontier D)ᶜ x = D := by
  have hDavoid : D ⊆ (frontier D)ᶜ := by
    intro q hq hqfr
    exact hqfr.2 (hDopen.interior_eq.symm ▸ hq)
  have hsub : D ⊆ connectedComponentIn (frontier D)ᶜ x :=
    hD.isPreconnected.subset_connectedComponentIn hx hDavoid
  apply Subset.antisymm ?_ hsub
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hDopen
  · exact ⟨x, mem_connectedComponentIn (hDavoid hx), hx⟩
  · rintro q ⟨hqcl, hqcomp⟩
    by_contra hqnot
    have hqfr : q ∈ frontier D := by
      rw [frontier, hDopen.interior_eq]
      exact ⟨hqcl, hqnot⟩
    exact connectedComponentIn_subset (frontier D)ᶜ x hqcomp hqfr

theorem bicollar_band_extends_compact_side
    {A M : Type*} [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ)
    {s t : ℝ} (hst : s < t) (B : Set M)
    (hBconn : IsConnected B) (hBopen : IsOpen B) (hBc : IsCompact (closure B))
    (hBclosure : closure B = B ∪ range (fun y => φ (y, s)))
    (hnegative : ∀ y z, z < s → φ (y, z) ∈ B)
    (hpositive : ∀ y z, s < z → φ (y, z) ∉ B) :
    let D := B ∪ φ '' ((univ : Set A) ×ˢ Iio t)
    IsConnected D ∧ IsOpen D ∧ IsCompact (closure D) ∧
      closure D = closure B ∪ φ '' ((univ : Set A) ×ˢ Icc s t) ∧
      closure B ⊆ D ∧ frontier D = range (fun y => φ (y, t)) := by
  classical
  let Ht : Set M := φ '' ((univ : Set A) ×ˢ Iio t)
  let D : Set M := B ∪ Ht
  let L : Set M := closure B ∪ φ '' ((univ : Set A) ×ˢ Icc s t)
  have hHtopen : IsOpen Ht := hφ.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hDopen : IsOpen D := hBopen.union hHtopen
  have hHtconn : IsConnected Ht :=
    (isConnected_univ.prod isConnected_Iio).image φ hφ.continuous.continuousOn
  let a : A := Classical.arbitrary A
  have hDconn : IsConnected D := hBconn.union
    ⟨φ (a, s - 1), hnegative a (s - 1) (by linarith),
      ⟨(a, s - 1), ⟨mem_univ _, by change s - 1 < t; linarith⟩, rfl⟩⟩ hHtconn
  have hLc : IsCompact L := hBc.union (bicollar_band_compact_connected φ hφ hst.le).1
  have hBclsub : closure B ⊆ D := by
    rw [hBclosure]
    rintro q (hqB | ⟨y, rfl⟩)
    · exact Or.inl hqB
    · exact Or.inr ⟨(y, s), ⟨mem_univ _, hst⟩, rfl⟩
  have hDsubL : D ⊆ L := by
    rintro q (hqB | ⟨⟨y, z⟩, ⟨_, hz⟩, rfl⟩)
    · exact Or.inl (subset_closure hqB)
    · by_cases hzs : z < s
      · exact Or.inl (subset_closure (hnegative y z hzs))
      · exact Or.inr ⟨(y, z), ⟨mem_univ _, le_of_not_gt hzs, hz.le⟩, rfl⟩
  have hhalfClosure : φ '' ((univ : Set A) ×ˢ Iic t) ⊆ closure Ht := by
    have hc := image_closure_subset_closure_image hφ.continuous
      (s := (univ : Set A) ×ˢ Iio t)
    rw [closure_prod_eq, closure_univ, closure_Iio] at hc
    exact hc
  have hLsubDcl : L ⊆ closure D := by
    apply union_subset (closure_mono subset_union_left)
    intro q hq
    apply closure_mono (subset_union_right : Ht ⊆ D)
    apply hhalfClosure
    obtain ⟨⟨y, z⟩, ⟨_, _hzlo, hzhi⟩, rfl⟩ := hq
    exact ⟨(y, z), ⟨mem_univ _, hzhi⟩, rfl⟩
  have hDclosure : closure D = L :=
    Subset.antisymm (closure_minimal hDsubL hLc.isClosed) hLsubDcl
  have hDavoid (y : A) : φ (y, t) ∉ D := by
    rintro (hyB | ⟨⟨y', z⟩, ⟨_, hz⟩, heq⟩)
    · exact hpositive y t hst hyB
    · have hzt := congrArg Prod.snd (hφ.injective heq)
      change z = t at hzt
      exact (ne_of_lt hz) hzt
  have hfront : frontier D = range (fun y => φ (y, t)) := by
    rw [frontier, hDclosure, hDopen.interior_eq]
    ext q
    constructor
    · rintro ⟨hqL, hqnot⟩
      rcases hqL with hqB | ⟨⟨y, z⟩, ⟨_, _hzlo, hzhi⟩, rfl⟩
      · exact False.elim (hqnot (hBclsub hqB))
      · have hzt : z = t := by
          apply le_antisymm hzhi
          apply le_of_not_gt
          intro hzt
          exact hqnot (Or.inr ⟨(y, z), ⟨mem_univ _, hzt⟩, rfl⟩)
        exact ⟨y, by rw [hzt]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨Or.inr ⟨(y, t), ⟨mem_univ _, hst.le, le_rfl⟩, rfl⟩, hDavoid y⟩
  refine ⟨hDconn, hDopen, ?_, hDclosure, hBclsub, hfront⟩
  rw [hDclosure]
  exact hLc

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarBandExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarSlices.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions


def bicollarLowerSide {A M : Type*} [TopologicalSpace M]
    (φ : A × ℝ → M) (a : A) (c : ℝ) : Set M :=
  connectedComponentIn (range (fun y => φ (y, c)))ᶜ (φ (a, c - 1))


def bicollarUpperSide {A M : Type*} [TopologicalSpace M]
    (φ : A × ℝ → M) (a : A) (c : ℝ) : Set M :=
  connectedComponentIn (range (fun y => φ (y, c)))ᶜ (φ (a, c + 1))

private theorem bicollar_slice_components_of_sides
    {A M : Type*} [TopologicalSpace M]
    (φ : A × ℝ → M) (a : A) (c : ℝ)
    (B E : Set M)
    (hB : IsConnected B) (hE : IsConnected E) (hBop : IsOpen B) (hEop : IsOpen E)
    (hBE : Disjoint B E) (hcover : B ∪ E = (range (fun y => φ (y, c)))ᶜ)
    (hBfr : frontier B = range (fun y => φ (y, c)))
    (hEfr : frontier E = range (fun y => φ (y, c)))
    (hBcl : closure B = B ∪ range (fun y => φ (y, c)))
    (hEcl : closure E = E ∪ range (fun y => φ (y, c)))
    (hcomponents : ∀ x ∈ (range (fun y => φ (y, c)))ᶜ,
      connectedComponentIn (range (fun y => φ (y, c)))ᶜ x = B ∨
      connectedComponentIn (range (fun y => φ (y, c)))ᶜ x = E)
    (hnegative : ∀ y z, z < c → φ (y, z) ∈ B)
    (hpositive : ∀ y z, c < z → φ (y, z) ∈ E) :
    IsConnected (bicollarLowerSide φ a c) ∧ IsConnected (bicollarUpperSide φ a c) ∧
      IsOpen (bicollarLowerSide φ a c) ∧ IsOpen (bicollarUpperSide φ a c) ∧
      Disjoint (bicollarLowerSide φ a c) (bicollarUpperSide φ a c) ∧
      bicollarLowerSide φ a c ∪ bicollarUpperSide φ a c =
        (range (fun y => φ (y, c)))ᶜ ∧
      frontier (bicollarLowerSide φ a c) = range (fun y => φ (y, c)) ∧
      frontier (bicollarUpperSide φ a c) = range (fun y => φ (y, c)) ∧
      closure (bicollarLowerSide φ a c) =
        bicollarLowerSide φ a c ∪ range (fun y => φ (y, c)) ∧
      closure (bicollarUpperSide φ a c) =
        bicollarUpperSide φ a c ∪ range (fun y => φ (y, c)) ∧
      (∀ y z, z < c → φ (y, z) ∈ bicollarLowerSide φ a c) ∧
      (∀ y z, c < z → φ (y, z) ∈ bicollarUpperSide φ a c) := by
  have hBlo : φ (a, c - 1) ∈ B := hnegative a (c - 1) (by linarith)
  have hEhi : φ (a, c + 1) ∈ E := hpositive a (c + 1) (by linarith)
  have hloAvoid : φ (a, c - 1) ∈ (range (fun y => φ (y, c)))ᶜ := by
    rw [← hcover]
    exact Or.inl hBlo
  have hhiAvoid : φ (a, c + 1) ∈ (range (fun y => φ (y, c)))ᶜ := by
    rw [← hcover]
    exact Or.inr hEhi
  have hlower : bicollarLowerSide φ a c = B := by
    rcases hcomponents _ hloAvoid with hcomp | hcomp
    · exact hcomp
    · have hmem := mem_connectedComponentIn hloAvoid
      rw [hcomp] at hmem
      exact False.elim (Set.disjoint_left.mp hBE hBlo hmem)
  have hupper : bicollarUpperSide φ a c = E := by
    rcases hcomponents _ hhiAvoid with hcomp | hcomp
    · have hmem := mem_connectedComponentIn hhiAvoid
      rw [hcomp] at hmem
      exact False.elim (Set.disjoint_left.mp hBE hmem hEhi)
    · exact hcomp
  rw [hlower, hupper]
  exact ⟨hB, hE, hBop, hEop, hBE, hcover, hBfr, hEfr, hBcl, hEcl,
    hnegative, hpositive⟩

theorem bicollar_slice_components
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ) (a : A) (c : ℝ) :
    IsConnected (bicollarLowerSide φ a c) ∧ IsConnected (bicollarUpperSide φ a c) ∧
      IsOpen (bicollarLowerSide φ a c) ∧ IsOpen (bicollarUpperSide φ a c) ∧
      Disjoint (bicollarLowerSide φ a c) (bicollarUpperSide φ a c) ∧
      bicollarLowerSide φ a c ∪ bicollarUpperSide φ a c =
        (range (fun y => φ (y, c)))ᶜ ∧
      frontier (bicollarLowerSide φ a c) = range (fun y => φ (y, c)) ∧
      frontier (bicollarUpperSide φ a c) = range (fun y => φ (y, c)) ∧
      closure (bicollarLowerSide φ a c) =
        bicollarLowerSide φ a c ∪ range (fun y => φ (y, c)) ∧
      closure (bicollarUpperSide φ a c) =
        bicollarUpperSide φ a c ∪ range (fun y => φ (y, c)) ∧
      (∀ y z, z < c → φ (y, z) ∈ bicollarLowerSide φ a c) ∧
      (∀ y z, c < z → φ (y, z) ∈ bicollarUpperSide φ a c) := by
  let τ : A × ℝ ≃ₜ A × ℝ := (Homeomorph.refl A).prodCongr (Homeomorph.addRight c)
  let ψ : A × ℝ → M := fun p => φ (p.1, p.2 + c)
  have hψ : IsOpenEmbedding ψ := hφ.comp τ.isOpenEmbedding
  obtain ⟨B, E, hB, hE, hBop, hEop, hBE, hcover, hBfr, hEfr, hBcl, hEcl,
    hcomponents, hneg, hpos⟩ := bicollar_complement_components ψ hψ
  have hcenter : range (fun y => ψ (y, 0)) = range (fun y => φ (y, c)) := by
    simp only [ψ, zero_add]
  rw [hcenter] at hcover hBfr hEfr hBcl hEcl hcomponents
  have hnegative (y : A) (z : ℝ) (hz : z < c) : φ (y, z) ∈ B := by
    have h := hneg y (z - c) (sub_neg.mpr hz)
    simpa only [ψ, sub_add_cancel] using h
  have hpositive (y : A) (z : ℝ) (hz : c < z) : φ (y, z) ∈ E := by
    have h := hpos y (z - c) (sub_pos.mpr hz)
    simpa only [ψ, sub_add_cancel] using h
  exact bicollar_slice_components_of_sides φ a c B E hB hE hBop hEop hBE hcover
    hBfr hEfr hBcl hEcl hcomponents hnegative hpositive

theorem bicollar_slice_components_of_homotopic_disjoint
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [LocallyConnectedSpace M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ)
    (r : C(M, M)) (hr : ContinuousMap.Homotopic r (ContinuousMap.id M))
    (hdisjoint : Disjoint (range r) (range (fun y => φ (y, 0)))) (a : A) (c : ℝ) :
    IsConnected (bicollarLowerSide φ a c) ∧ IsConnected (bicollarUpperSide φ a c) ∧
      IsOpen (bicollarLowerSide φ a c) ∧ IsOpen (bicollarUpperSide φ a c) ∧
      Disjoint (bicollarLowerSide φ a c) (bicollarUpperSide φ a c) ∧
      bicollarLowerSide φ a c ∪ bicollarUpperSide φ a c =
        (range (fun y => φ (y, c)))ᶜ ∧
      frontier (bicollarLowerSide φ a c) = range (fun y => φ (y, c)) ∧
      frontier (bicollarUpperSide φ a c) = range (fun y => φ (y, c)) ∧
      closure (bicollarLowerSide φ a c) =
        bicollarLowerSide φ a c ∪ range (fun y => φ (y, c)) ∧
      closure (bicollarUpperSide φ a c) =
        bicollarUpperSide φ a c ∪ range (fun y => φ (y, c)) ∧
      (∀ y z, z < c → φ (y, z) ∈ bicollarLowerSide φ a c) ∧
      (∀ y z, c < z → φ (y, z) ∈ bicollarUpperSide φ a c) := by
  obtain ⟨B, E, hB, hE, hBop, hEop, hBE, hcover, hBfr, hEfr, hBcl, hEcl,
    hcomponents, hnegative, hpositive⟩ :=
      bicollar_slice_complement_components_of_homotopic_disjoint φ hφ r hr hdisjoint c
  exact bicollar_slice_components_of_sides φ a c B E hB hE hBop hEop hBE hcover
    hBfr hEfr hBcl hEcl hcomponents hnegative hpositive

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarSlices.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarSliceOrder.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

section SliceComponents

variable {A M : Type*} [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A]
  [TopologicalSpace M] [T2Space M]
  (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ) (a : A)
  (hcomponents : ∀ c : ℝ,
    IsConnected (bicollarLowerSide φ a c) ∧ IsConnected (bicollarUpperSide φ a c) ∧
      IsOpen (bicollarLowerSide φ a c) ∧ IsOpen (bicollarUpperSide φ a c) ∧
      Disjoint (bicollarLowerSide φ a c) (bicollarUpperSide φ a c) ∧
      bicollarLowerSide φ a c ∪ bicollarUpperSide φ a c =
        (range (fun y => φ (y, c)))ᶜ ∧
      frontier (bicollarLowerSide φ a c) = range (fun y => φ (y, c)) ∧
      frontier (bicollarUpperSide φ a c) = range (fun y => φ (y, c)) ∧
      closure (bicollarLowerSide φ a c) =
        bicollarLowerSide φ a c ∪ range (fun y => φ (y, c)) ∧
      closure (bicollarUpperSide φ a c) =
        bicollarUpperSide φ a c ∪ range (fun y => φ (y, c)) ∧
      (∀ y z, z < c → φ (y, z) ∈ bicollarLowerSide φ a c) ∧
      (∀ y z, c < z → φ (y, z) ∈ bicollarUpperSide φ a c))

include hcomponents

omit [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A] [T2Space M] in
private theorem bicollar_lower_closure_subset_of_slice_components {s t : ℝ} (hst : s < t) :
    closure (bicollarLowerSide φ a s) ⊆ bicollarLowerSide φ a t := by
  obtain ⟨hBs, _hEs, _hBsop, _hEsop, hBEs, _hcs, _hBfs, _hEfs, hBcls, _hEcls,
    hns, hps⟩ := hcomponents s
  obtain ⟨_hBt, _hEt, hBtop, hEtop, hBEt, hct, _hBft, _hEft, _hBclt, _hEclt,
    hnt, _hpt⟩ := hcomponents t
  have havoid : bicollarLowerSide φ a s ⊆ (range (fun y => φ (y, t)))ᶜ := by
    intro q hq
    rintro ⟨y, rfl⟩
    exact Set.disjoint_left.mp hBEs hq (hps y t hst)
  have hsub : bicollarLowerSide φ a s ⊆ bicollarLowerSide φ a t :=
    hBs.isPreconnected.subset_left_of_subset_union hBtop hEtop hBEt
      (by rw [hct]; exact havoid)
      ⟨φ (a, s - 1), hns a (s - 1) (by linarith), hnt a (s - 1) (by linarith)⟩
  rw [hBcls]
  apply union_subset hsub
  rintro q ⟨y, rfl⟩
  exact hnt y s hst

include hφ in
private theorem bicollar_extension_eq_lower_of_slice_components {s t : ℝ} (hst : s < t)
    (hBc : IsCompact (closure (bicollarLowerSide φ a s))) :
    let D := bicollarLowerSide φ a s ∪ φ '' ((univ : Set A) ×ˢ Iio t)
    D = bicollarLowerSide φ a t ∧
      IsCompact (closure D) ∧
      closure D = closure (bicollarLowerSide φ a s) ∪
        φ '' ((univ : Set A) ×ˢ Icc s t) := by
  obtain ⟨hBs, _hEs, hBsop, _hEsop, hBEs, _hcs, _hBfs, _hEfs, hBcls, _hEcls,
    hns, hps⟩ := hcomponents s
  obtain ⟨hDconn, hDopen, hDc, hDcl, _hBsub, hDfr⟩ :=
    bicollar_band_extends_compact_side φ hφ hst (bicollarLowerSide φ a s)
      hBs hBsop hBc hBcls hns
      (fun y z hz hmem => Set.disjoint_left.mp hBEs hmem (hps y z hz))
  let D := bicollarLowerSide φ a s ∪ φ '' ((univ : Set A) ×ˢ Iio t)
  have hpoint : φ (a, t - 1) ∈ D :=
    Or.inr ⟨(a, t - 1), ⟨mem_univ _, by change t - 1 < t; linarith⟩, rfl⟩
  have heq := connectedComponentIn_compl_frontier_eq hDconn hDopen hpoint
  rw [hDfr] at heq
  exact ⟨heq.symm, hDc, hDcl⟩

include hφ in
private theorem bicollar_lower_compact_of_zero_of_slice_components
    (hzero : IsCompact (closure (bicollarLowerSide φ a 0))) (c : ℝ) :
    IsCompact (closure (bicollarLowerSide φ a c)) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · exact hzero.of_isClosed_subset isClosed_closure
      ((bicollar_lower_closure_subset_of_slice_components φ a hcomponents hc).trans subset_closure)
  · exact hzero
  · obtain ⟨heq, hcompact, _hclosure⟩ :=
      bicollar_extension_eq_lower_of_slice_components φ hφ a hcomponents hc hzero
    rwa [heq] at hcompact

omit [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A] [T2Space M] in
private theorem bicollar_lower_regular_open_of_slice_components (c : ℝ) :
    interior (closure (bicollarLowerSide φ a c)) = bicollarLowerSide φ a c := by
  classical
  obtain ⟨_hB, _hE, _hBop, _hEop, hBE, hcover, _hBfr, _hEfr, hBcl, hEcl,
    _hn, _hp⟩ := hcomponents c
  have hBC : closure (bicollarLowerSide φ a c) = (bicollarUpperSide φ a c)ᶜ := by
    rw [hBcl]
    ext x
    have hu : (x ∈ bicollarLowerSide φ a c ∨ x ∈ bicollarUpperSide φ a c) ↔
        x ∉ range (fun y => φ (y, c)) :=
      Iff.of_eq (congrArg (fun U : Set M => x ∈ U) hcover)
    have hd : ¬ (x ∈ bicollarLowerSide φ a c ∧ x ∈ bicollarUpperSide φ a c) :=
      fun hx => Set.disjoint_left.mp hBE hx.1 hx.2
    change (x ∈ bicollarLowerSide φ a c ∨ x ∈ range (fun y => φ (y, c))) ↔
      x ∉ bicollarUpperSide φ a c
    tauto
  have hEC : closure (bicollarUpperSide φ a c) = (bicollarLowerSide φ a c)ᶜ := by
    rw [hEcl]
    ext x
    have hu : (x ∈ bicollarLowerSide φ a c ∨ x ∈ bicollarUpperSide φ a c) ↔
        x ∉ range (fun y => φ (y, c)) :=
      Iff.of_eq (congrArg (fun U : Set M => x ∈ U) hcover)
    have hd : ¬ (x ∈ bicollarLowerSide φ a c ∧ x ∈ bicollarUpperSide φ a c) :=
      fun hx => Set.disjoint_left.mp hBE hx.1 hx.2
    change (x ∈ bicollarUpperSide φ a c ∨ x ∈ range (fun y => φ (y, c))) ↔
      x ∉ bicollarLowerSide φ a c
    tauto
  rw [hBC, interior_compl, hEC, compl_compl]

include hφ in
private theorem bicollar_ordered_band_of_slice_components
    (hzero : IsCompact (closure (bicollarLowerSide φ a 0)))
    {s t : ℝ} (hst : s < t) :
    closure (bicollarLowerSide φ a s) ⊆ bicollarLowerSide φ a t ∧
      closure (bicollarLowerSide φ a t) =
        closure (bicollarLowerSide φ a s) ∪ φ '' ((univ : Set A) ×ˢ Icc s t) ∧
      (φ '' ((univ : Set A) ×ˢ Icc s t))ᶜ =
        bicollarLowerSide φ a s ∪ bicollarUpperSide φ a t := by
  obtain ⟨hD, _hDc, hDcl⟩ := bicollar_extension_eq_lower_of_slice_components φ hφ a hcomponents hst
    (bicollar_lower_compact_of_zero_of_slice_components φ hφ a hcomponents hzero s)
  rw [hD] at hDcl
  refine ⟨bicollar_lower_closure_subset_of_slice_components φ a hcomponents hst, hDcl, ?_⟩
  obtain ⟨_hBs, _hEs, _hBsop, _hEsop, hBEs, _hcs, _hBfs, _hEfs, hBcls, _hEcls,
    _hns, hps⟩ := hcomponents s
  obtain ⟨_hBt, _hEt, _hBtop, hEtop, hBEt, hct, _hBft, _hEft, hBclt, _hEclt,
    _hnt, _hpt⟩ := hcomponents t
  let Q : Set M := φ '' ((univ : Set A) ×ˢ Icc s t)
  have hSs : range (fun y => φ (y, s)) ⊆ Q := by
    rintro q ⟨y, rfl⟩
    exact ⟨(y, s), ⟨mem_univ _, le_rfl, hst.le⟩, rfl⟩
  have hclQ : closure (bicollarLowerSide φ a t) = bicollarLowerSide φ a s ∪ Q := by
    rw [hDcl, hBcls, union_assoc, union_eq_self_of_subset_left hSs]
  have hQnotB : Disjoint Q (bicollarLowerSide φ a s) := by
    rw [Set.disjoint_left]
    rintro q ⟨⟨y, z⟩, ⟨_, hzlo, _hzhi⟩, rfl⟩ hqB
    rcases eq_or_lt_of_le hzlo with hz | hz
    · have hqavoid := connectedComponentIn_subset
        (range (fun y => φ (y, s)))ᶜ (φ (a, s - 1)) hqB
      exact hqavoid ⟨y, by rw [hz]⟩
    · exact Set.disjoint_left.mp hBEs hqB (hps y z hz)
  have hQnotE : Disjoint Q (bicollarUpperSide φ a t) := by
    have havoid : closure (bicollarLowerSide φ a t) ⊆ (bicollarUpperSide φ a t)ᶜ :=
      closure_minimal hBEt.subset_compl_right hEtop.isClosed_compl
    rw [Set.disjoint_left]
    intro q hqQ hqE
    apply havoid _ hqE
    rw [hclQ]
    exact Or.inr hqQ
  have hcover : closure (bicollarLowerSide φ a t) ∪ bicollarUpperSide φ a t = univ := by
    apply Set.eq_univ_of_forall
    intro q
    by_cases hqt : q ∈ range (fun y => φ (y, t))
    · left
      rw [hBclt]
      exact Or.inr hqt
    · have hq : q ∈ bicollarLowerSide φ a t ∪ bicollarUpperSide φ a t := by
        rw [hct]
        exact hqt
      rcases hq with hqB | hqE
      · exact Or.inl (subset_closure hqB)
      · exact Or.inr hqE
  change Qᶜ = bicollarLowerSide φ a s ∪ bicollarUpperSide φ a t
  ext q
  constructor
  · intro hq
    have hqu : q ∈ closure (bicollarLowerSide φ a t) ∪ bicollarUpperSide φ a t := by
      rw [hcover]
      exact mem_univ q
    rcases hqu with hqcl | hqE
    · rw [hclQ] at hqcl
      exact Or.inl (hqcl.resolve_right hq)
    · exact Or.inr hqE
  · rintro (hqB | hqE) hqQ
    · exact Set.disjoint_left.mp hQnotB hqQ hqB
    · exact Set.disjoint_left.mp hQnotE hqQ hqE

omit [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A] [T2Space M] in
private theorem bicollar_path_crosses_slice_of_slice_components (c : ℝ) {x y : M}
    (hx : x ∈ bicollarLowerSide φ a c) (hy : y ∈ bicollarUpperSide φ a c)
    (γ : Path x y) : ∃ u, γ u ∈ range (fun z => φ (z, c)) := by
  by_contra! havoid
  obtain ⟨_hB, _hE, hBop, hEop, hBE, hcover, _hBfr, _hEfr, _hBcl, _hEcl,
    _hn, _hp⟩ := hcomponents c
  have hsub : range γ ⊆ bicollarLowerSide φ a c ∪ bicollarUpperSide φ a c := by
    rw [hcover]
    rintro q ⟨u, rfl⟩
    exact havoid u
  have hlower : range γ ⊆ bicollarLowerSide φ a c :=
    (isConnected_range γ.continuous).isPreconnected.subset_left_of_subset_union
      hBop hEop hBE hsub ⟨x, ⟨0, γ.source⟩, hx⟩
  exact Set.disjoint_left.mp hBE (hlower ⟨1, γ.target⟩) hy

include hφ in
private theorem bicollar_upper_noncompact_of_slice_components [NoncompactSpace M]
    (hzero : IsCompact (closure (bicollarLowerSide φ a 0))) (c : ℝ) :
    ¬ IsCompact (closure (bicollarUpperSide φ a c)) := by
  intro hEc
  have hBc := bicollar_lower_compact_of_zero_of_slice_components φ hφ a hcomponents hzero c
  obtain ⟨_hB, _hE, _hBop, _hEop, _hBE, hcover, _hBfr, _hEfr, hBcl, _hEcl,
    _hn, _hp⟩ := hcomponents c
  have hu : closure (bicollarLowerSide φ a c) ∪
      closure (bicollarUpperSide φ a c) = univ := by
    apply Set.eq_univ_of_forall
    intro q
    by_cases hqS : q ∈ range (fun y => φ (y, c))
    · left
      rw [hBcl]
      exact Or.inr hqS
    · have hq : q ∈ bicollarLowerSide φ a c ∪ bicollarUpperSide φ a c := by
        rw [hcover]
        exact hqS
      rcases hq with hqB | hqE
      · exact Or.inl (subset_closure hqB)
      · exact Or.inr (subset_closure hqE)
  exact noncompact_univ M (hu ▸ hBc.union hEc)

end SliceComponents

section SimplyConnected

variable {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
  [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
  (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ) (a : A)

include hφ

theorem bicollar_lower_closure_subset {s t : ℝ} (hst : s < t) :
    closure (bicollarLowerSide φ a s) ⊆ bicollarLowerSide φ a t := by
  exact bicollar_lower_closure_subset_of_slice_components φ a
    (bicollar_slice_components φ hφ a) hst

theorem bicollar_lower_compact_of_zero
    (hzero : IsCompact (closure (bicollarLowerSide φ a 0))) (c : ℝ) :
    IsCompact (closure (bicollarLowerSide φ a c)) := by
  exact bicollar_lower_compact_of_zero_of_slice_components φ hφ a
    (bicollar_slice_components φ hφ a) hzero c

theorem bicollar_lower_regular_open (c : ℝ) :
    interior (closure (bicollarLowerSide φ a c)) = bicollarLowerSide φ a c := by
  exact bicollar_lower_regular_open_of_slice_components φ a
    (bicollar_slice_components φ hφ a) c

theorem bicollar_ordered_band
    (hzero : IsCompact (closure (bicollarLowerSide φ a 0)))
    {s t : ℝ} (hst : s < t) :
    closure (bicollarLowerSide φ a s) ⊆ bicollarLowerSide φ a t ∧
      closure (bicollarLowerSide φ a t) =
        closure (bicollarLowerSide φ a s) ∪ φ '' ((univ : Set A) ×ˢ Icc s t) ∧
      (φ '' ((univ : Set A) ×ˢ Icc s t))ᶜ =
        bicollarLowerSide φ a s ∪ bicollarUpperSide φ a t := by
  exact bicollar_ordered_band_of_slice_components φ hφ a
    (bicollar_slice_components φ hφ a) hzero hst

theorem bicollar_path_crosses_slice (c : ℝ) {x y : M}
    (hx : x ∈ bicollarLowerSide φ a c) (hy : y ∈ bicollarUpperSide φ a c)
    (γ : Path x y) : ∃ u, γ u ∈ range (fun z => φ (z, c)) := by
  exact bicollar_path_crosses_slice_of_slice_components φ a
    (bicollar_slice_components φ hφ a) c hx hy γ

theorem bicollar_upper_noncompact [NoncompactSpace M]
    (hzero : IsCompact (closure (bicollarLowerSide φ a 0))) (c : ℝ) :
    ¬ IsCompact (closure (bicollarUpperSide φ a c)) := by
  exact bicollar_upper_noncompact_of_slice_components φ hφ a
    (bicollar_slice_components φ hφ a) hzero c

end SimplyConnected

section HomotopicDisjoint

variable {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
  [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [LocallyConnectedSpace M]
  (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ)
  (r : C(M, M)) (hr : ContinuousMap.Homotopic r (ContinuousMap.id M))
  (hdisjoint : Disjoint (range r) (range (fun y => φ (y, 0)))) (a : A)

include hφ hr hdisjoint

theorem bicollar_lower_closure_subset_of_homotopic_disjoint {s t : ℝ} (hst : s < t) :
    closure (bicollarLowerSide φ a s) ⊆ bicollarLowerSide φ a t := by
  exact bicollar_lower_closure_subset_of_slice_components φ a
    (bicollar_slice_components_of_homotopic_disjoint φ hφ r hr hdisjoint a) hst

theorem bicollar_lower_compact_of_zero_of_homotopic_disjoint
    (hzero : IsCompact (closure (bicollarLowerSide φ a 0))) (c : ℝ) :
    IsCompact (closure (bicollarLowerSide φ a c)) := by
  exact bicollar_lower_compact_of_zero_of_slice_components φ hφ a
    (bicollar_slice_components_of_homotopic_disjoint φ hφ r hr hdisjoint a) hzero c

theorem bicollar_lower_regular_open_of_homotopic_disjoint (c : ℝ) :
    interior (closure (bicollarLowerSide φ a c)) = bicollarLowerSide φ a c := by
  exact bicollar_lower_regular_open_of_slice_components φ a
    (bicollar_slice_components_of_homotopic_disjoint φ hφ r hr hdisjoint a) c

theorem bicollar_ordered_band_of_homotopic_disjoint
    (hzero : IsCompact (closure (bicollarLowerSide φ a 0)))
    {s t : ℝ} (hst : s < t) :
    closure (bicollarLowerSide φ a s) ⊆ bicollarLowerSide φ a t ∧
      closure (bicollarLowerSide φ a t) =
        closure (bicollarLowerSide φ a s) ∪ φ '' ((univ : Set A) ×ˢ Icc s t) ∧
      (φ '' ((univ : Set A) ×ˢ Icc s t))ᶜ =
        bicollarLowerSide φ a s ∪ bicollarUpperSide φ a t := by
  exact bicollar_ordered_band_of_slice_components φ hφ a
    (bicollar_slice_components_of_homotopic_disjoint φ hφ r hr hdisjoint a) hzero hst

theorem bicollar_path_crosses_slice_of_homotopic_disjoint (c : ℝ) {x y : M}
    (hx : x ∈ bicollarLowerSide φ a c) (hy : y ∈ bicollarUpperSide φ a c)
    (γ : Path x y) : ∃ u, γ u ∈ range (fun z => φ (z, c)) := by
  exact bicollar_path_crosses_slice_of_slice_components φ a
    (bicollar_slice_components_of_homotopic_disjoint φ hφ r hr hdisjoint a) c hx hy γ

theorem bicollar_upper_noncompact_of_homotopic_disjoint [NoncompactSpace M]
    (hzero : IsCompact (closure (bicollarLowerSide φ a 0))) (c : ℝ) :
    ¬ IsCompact (closure (bicollarUpperSide φ a c)) := by
  exact bicollar_upper_noncompact_of_slice_components φ hφ a
    (bicollar_slice_components_of_homotopic_disjoint φ hφ r hr hdisjoint a) hzero c

end HomotopicDisjoint

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarSliceOrder.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarAxialOrder.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Metric Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

theorem bicollar_axial_strictMono (a : ℝ) (ha : 0 < a) :
    StrictMono (OpenPartialHomeomorph.univBall (0 : ℝ) a) := by
  have hinj : Function.Injective (OpenPartialHomeomorph.univBall (0 : ℝ) a) := by
    intro x y hxy
    have hx := (OpenPartialHomeomorph.univBall (0 : ℝ) a).left_inv
      (by simp : x ∈ (OpenPartialHomeomorph.univBall (0 : ℝ) a).source)
    have hy := (OpenPartialHomeomorph.univBall (0 : ℝ) a).left_inv
      (by simp : y ∈ (OpenPartialHomeomorph.univBall (0 : ℝ) a).source)
    exact hx.symm.trans ((congrArg
      (OpenPartialHomeomorph.univBall (0 : ℝ) a).symm hxy).trans hy)
  rcases (OpenPartialHomeomorph.continuous_univBall (0 : ℝ) a).strictMono_of_inj
    hinj with hmono | hanti
  · exact hmono
  · have hpos : 0 < OpenPartialHomeomorph.univBall (0 : ℝ) a 1 :=
      (bicollarLineHomeomorph_positive_iff a ha (PUnit.unit : PUnit.{1}) 1).mpr zero_lt_one
    have hneg := hanti (zero_lt_one : (0 : ℝ) < 1)
    rw [OpenPartialHomeomorph.univBall_apply_zero] at hneg
    exact False.elim (lt_asymm hpos hneg)


theorem bicollar_axial_apply_inverse (a : ℝ) (ha : 0 < a) (s : ℝ)
    (hs : -a < s ∧ s < a) :
    OpenPartialHomeomorph.univBall (0 : ℝ) a
      ((OpenPartialHomeomorph.univBall (0 : ℝ) a).symm s) = s := by
  apply (OpenPartialHomeomorph.univBall (0 : ℝ) a).right_inv
  rw [OpenPartialHomeomorph.univBall_target _ ha, Real.ball_eq_Ioo]
  simpa using hs


theorem bicollarLineHomeomorph_slice {A : Type*} [TopologicalSpace A]
    (a : ℝ) (ha : 0 < a) (s : ℝ) (hs : -a < s ∧ s < a) (y : A) :
    bicollarLineHomeomorph a ha
      (y, (OpenPartialHomeomorph.univBall (0 : ℝ) a).symm s) = ⟨(y, s), hs⟩ := by
  apply Subtype.ext
  exact Prod.ext rfl (bicollar_axial_apply_inverse a ha s hs)


theorem bicollar_axial_inverse_lt_iff (a : ℝ) (ha : 0 < a) (s t : ℝ)
    (hs : -a < s ∧ s < a) (ht : -a < t ∧ t < a) :
    (OpenPartialHomeomorph.univBall (0 : ℝ) a).symm s <
      (OpenPartialHomeomorph.univBall (0 : ℝ) a).symm t ↔ s < t := by
  have h := (bicollar_axial_strictMono a ha).lt_iff_lt
    (a := (OpenPartialHomeomorph.univBall (0 : ℝ) a).symm s)
    (b := (OpenPartialHomeomorph.univBall (0 : ℝ) a).symm t)
  rw [bicollar_axial_apply_inverse a ha s hs, bicollar_axial_apply_inverse a ha t ht] at h
  exact h.symm

theorem bicollarLineHomeomorph_image_band {A : Type*} [TopologicalSpace A]
    (a : ℝ) (ha : 0 < a) (s t : ℝ)
    (hs : -a < s ∧ s < a) (ht : -a < t ∧ t < a) :
    bicollarLineHomeomorph (A := A) a ha ''
        ((univ : Set A) ×ˢ Icc
          ((OpenPartialHomeomorph.univBall (0 : ℝ) a).symm s)
          ((OpenPartialHomeomorph.univBall (0 : ℝ) a).symm t)) =
      {q | s ≤ q.val.2 ∧ q.val.2 ≤ t} := by
  let f := OpenPartialHomeomorph.univBall (0 : ℝ) a
  have hmono := bicollar_axial_strictMono a ha
  have hfs : f (f.symm s) = s := bicollar_axial_apply_inverse a ha s hs
  have hft : f (f.symm t) = t := bicollar_axial_apply_inverse a ha t ht
  ext q
  constructor
  · rintro ⟨⟨y, z⟩, ⟨_, hsz, hzt⟩, rfl⟩
    change s ≤ f z ∧ f z ≤ t
    exact ⟨hfs ▸ hmono.monotone hsz, hft ▸ hmono.monotone hzt⟩
  · intro hq
    change s ≤ q.val.2 ∧ q.val.2 ≤ t at hq
    refine ⟨(bicollarLineHomeomorph a ha).symm q, ⟨mem_univ _, ?_, ?_⟩,
      (bicollarLineHomeomorph a ha).apply_symm_apply q⟩
    · change f.symm s ≤ f.symm q.val.2
      apply hmono.le_iff_le.mp
      rw [hfs, bicollar_axial_apply_inverse a ha q.val.2 q.property]
      exact hq.1
    · change f.symm q.val.2 ≤ f.symm t
      apply hmono.le_iff_le.mp
      rw [hft, bicollar_axial_apply_inverse a ha q.val.2 q.property]
      exact hq.2

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarAxialOrder.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FiniteBicollarOrder.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Metric Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

section SimplyConnected

variable {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
  [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
  (r : ℝ) (hr : 0 < r)
  (φ : {p : A × ℝ // -r < p.2 ∧ p.2 < r} → M) (hφ : IsOpenEmbedding φ) (a : A)

include hφ

local notation "Φ" => φ ∘ bicollarLineHomeomorph r hr
local notation "σ" => OpenPartialHomeomorph.symm (OpenPartialHomeomorph.univBall (0 : ℝ) r)

theorem finite_bicollar_ordered_band
    (hzero : IsCompact (closure (bicollarLowerSide Φ a 0)))
    (s t : ℝ) (hs : -r < s ∧ s < r) (ht : -r < t ∧ t < r) (hst : s < t) :
    closure (bicollarLowerSide Φ a (σ s)) ⊆ bicollarLowerSide Φ a (σ t) ∧
      closure (bicollarLowerSide Φ a (σ t)) =
        closure (bicollarLowerSide Φ a (σ s)) ∪ φ '' {q | s ≤ q.val.2 ∧ q.val.2 ≤ t} ∧
      (φ '' {q | s ≤ q.val.2 ∧ q.val.2 ≤ t})ᶜ =
        bicollarLowerSide Φ a (σ s) ∪ bicollarUpperSide Φ a (σ t) := by
  have hΦ : IsOpenEmbedding Φ := hφ.comp (bicollarLineHomeomorph r hr).isOpenEmbedding
  have hστ := (bicollar_axial_inverse_lt_iff r hr s t hs ht).mpr hst
  have hband : Φ '' ((univ : Set A) ×ˢ Icc (σ s) (σ t)) =
      φ '' {q | s ≤ q.val.2 ∧ q.val.2 ≤ t} := by
    rw [image_comp, bicollarLineHomeomorph_image_band r hr s t hs ht]
  obtain ⟨hnested, hclosure, hcompl⟩ := bicollar_ordered_band Φ hΦ a hzero hστ
  rw [hband] at hclosure hcompl
  exact ⟨hnested, hclosure, hcompl⟩

theorem finite_bicollar_slice_frontiers (s : ℝ) (hs : -r < s ∧ s < r) :
    frontier (bicollarLowerSide Φ a (σ s)) = range (fun y => φ ⟨(y, s), hs⟩) ∧
      frontier (bicollarUpperSide Φ a (σ s)) = range (fun y => φ ⟨(y, s), hs⟩) ∧
      interior (closure (bicollarLowerSide Φ a (σ s))) = bicollarLowerSide Φ a (σ s) := by
  have hΦ : IsOpenEmbedding Φ := hφ.comp (bicollarLineHomeomorph r hr).isOpenEmbedding
  have hslice : range (fun y => Φ (y, σ s)) = range (fun y => φ ⟨(y, s), hs⟩) := by
    congr 1
    funext y
    change φ (bicollarLineHomeomorph r hr (y, σ s)) = φ ⟨(y, s), hs⟩
    rw [bicollarLineHomeomorph_slice r hr s hs y]
  obtain ⟨_hB, _hE, _hBop, _hEop, _hBE, _hcover, hBfr, hEfr, _hBcl, _hEcl,
    _hn, _hp⟩ := bicollar_slice_components Φ hΦ a (σ s)
  rw [hslice] at hBfr hEfr
  exact ⟨hBfr, hEfr, bicollar_lower_regular_open Φ hΦ a (σ s)⟩

theorem finite_bicollar_path_crosses_slice (s : ℝ) (hs : -r < s ∧ s < r)
    {x y : M} (hx : x ∈ bicollarLowerSide Φ a (σ s))
    (hy : y ∈ bicollarUpperSide Φ a (σ s)) (γ : Path x y) :
    ∃ u, γ u ∈ range (fun z => φ ⟨(z, s), hs⟩) := by
  have hΦ : IsOpenEmbedding Φ := hφ.comp (bicollarLineHomeomorph r hr).isOpenEmbedding
  obtain ⟨u, z, hz⟩ := bicollar_path_crosses_slice Φ hΦ a (σ s) hx hy γ
  refine ⟨u, z, ?_⟩
  change φ (bicollarLineHomeomorph r hr (z, σ s)) = γ u at hz
  rwa [bicollarLineHomeomorph_slice r hr s hs z] at hz

end SimplyConnected

section HomotopicDisjoint

variable {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
  [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [LocallyConnectedSpace M]
  (r : ℝ) (hr : 0 < r)
  (φ : {p : A × ℝ // -r < p.2 ∧ p.2 < r} → M) (hφ : IsOpenEmbedding φ) (a : A)

local notation "Φ" => φ ∘ bicollarLineHomeomorph r hr
local notation "σ" => OpenPartialHomeomorph.symm (OpenPartialHomeomorph.univBall (0 : ℝ) r)

include hφ in
theorem finite_bicollar_ordered_band_of_homotopic_disjoint
    (ρ : C(M, M)) (hρ : ContinuousMap.Homotopic ρ (ContinuousMap.id M))
    (hdisjoint : Disjoint (range ρ)
      (range (fun y => φ ⟨(y, 0), by constructor <;> linarith⟩)))
    (hzero : IsCompact (closure (bicollarLowerSide Φ a 0)))
    (s t : ℝ) (hs : -r < s ∧ s < r) (ht : -r < t ∧ t < r) (hst : s < t) :
    closure (bicollarLowerSide Φ a (σ s)) ⊆ bicollarLowerSide Φ a (σ t) ∧
      closure (bicollarLowerSide Φ a (σ t)) =
        closure (bicollarLowerSide Φ a (σ s)) ∪ φ '' {q | s ≤ q.val.2 ∧ q.val.2 ≤ t} ∧
      (φ '' {q | s ≤ q.val.2 ∧ q.val.2 ≤ t})ᶜ =
        bicollarLowerSide Φ a (σ s) ∪ bicollarUpperSide Φ a (σ t) := by
  have hΦ : IsOpenEmbedding Φ := hφ.comp (bicollarLineHomeomorph r hr).isOpenEmbedding
  have hcenter : range (fun y => Φ (y, 0)) =
      range (fun y => φ ⟨(y, 0), by constructor <;> linarith⟩) := by
    congr 1
    funext y
    apply congrArg φ
    exact Subtype.ext (bicollarLineHomeomorph_center r hr y)
  have hdisjointΦ : Disjoint (range ρ) (range (fun y => Φ (y, 0))) := by
    rwa [hcenter]
  have hστ := (bicollar_axial_inverse_lt_iff r hr s t hs ht).mpr hst
  have hband : Φ '' ((univ : Set A) ×ˢ Icc (σ s) (σ t)) =
      φ '' {q | s ≤ q.val.2 ∧ q.val.2 ≤ t} := by
    rw [image_comp, bicollarLineHomeomorph_image_band r hr s t hs ht]
  obtain ⟨hnested, hclosure, hcompl⟩ :=
    bicollar_ordered_band_of_homotopic_disjoint Φ hΦ ρ hρ hdisjointΦ a hzero hστ
  rw [hband] at hclosure hcompl
  exact ⟨hnested, hclosure, hcompl⟩

end HomotopicDisjoint

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FiniteBicollarOrder.lean ======
