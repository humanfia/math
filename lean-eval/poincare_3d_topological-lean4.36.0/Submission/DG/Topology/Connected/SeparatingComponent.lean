-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/PhragmenBrouwer.lean, DifferentialGeometry/Topology/Connected/SeparatingComponent.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Tactic.NormNum
import Submission.DG.Topology.Connected.Separation
import Submission.DG.Topology.VanKampen.CoverCycle

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Connected/PhragmenBrouwer.lean ======
section


open Set

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

theorem separates_or_separates_of_union [SimplyConnectedSpace X] [LocallyConnectedSpace X]
    (hpath : ∀ U : Set X, IsOpen U → IsConnected U → IsPathConnected U)
    {C D H K : Set X} (hC : IsClosed C) (hD : IsClosed D) (hCD : Disjoint C D)
    (hH : IsPreconnected H) (hK : IsPreconnected K) (h : Separates (C ∪ D) H K) :
    Separates C H K ∨ Separates D H K := by
  classical
  have hHC : H ⊆ Cᶜ := h.left_subset_compl.trans (compl_subset_compl.mpr subset_union_left)
  have hHD : H ⊆ Dᶜ := h.left_subset_compl.trans (compl_subset_compl.mpr subset_union_right)
  have hKC : K ⊆ Cᶜ := h.right_subset_compl.trans (compl_subset_compl.mpr subset_union_left)
  have hKD : K ⊆ Dᶜ := h.right_subset_compl.trans (compl_subset_compl.mpr subset_union_right)
  rcases H.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Or.inl (separates_empty_left hC hKC)
  rcases K.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact Or.inl (separates_empty_left hC hHC).symm
  by_contra! hn
  obtain ⟨p⟩ := (joinedIn_compl_of_not_separates hpath hC hH hK hHC hKC hn.1 hx hy).joined_subtype
  obtain ⟨q⟩ := (joinedIn_compl_of_not_separates hpath hD hH hK hHD hKD hn.2 hx hy).joined_subtype
  obtain ⟨A, B, hA, hB, hd, heq, hHA, hKB⟩ := h
  let label : ↥(Dᶜ) → ℤˣ := fun z => if z.val ∈ A then -1 else 1
  have hlabel : ∀ (a b : ↑(Cᶜ ∩ Dᶜ)) (_ : Path a b),
      label ⟨a.val, a.property.2⟩ = label ⟨b.val, b.property.2⟩ := by
    intro a b r
    let f := fun t => (r t).val
    have hR : IsPreconnected (range f) :=
      (isConnected_range (continuous_subtype_val.comp r.continuous)).isPreconnected
    have hRA : range f ⊆ A ∪ B := by
      rintro z ⟨t, rfl⟩
      exact heq.symm ▸ show f t ∈ (C ∪ D)ᶜ from
        fun hz => hz.elim (r t).property.1 (r t).property.2
    have ha : a.val ∈ range f := ⟨0, congrArg Subtype.val r.source⟩
    have hb : b.val ∈ range f := ⟨1, congrArg Subtype.val r.target⟩
    rcases hR.subset_or_subset hA hB hd hRA with hs | hs
    · simp only [label, hs ha, hs hb, ite_true]
    · have hna : a.val ∉ A := fun haA => disjoint_left.mp hd haA (hs ha)
      have hnb : b.val ∉ A := fun hbA => disjoint_left.mp hd hbA (hs hb)
      simp only [label, hna, hnb, ite_false]
  have hcover : Cᶜ ∪ Dᶜ = (univ : Set X) := by
    rw [← compl_inter, disjoint_iff_inter_eq_empty.mp hCD, compl_empty]
  have hyA : y ∉ A := fun hyA => disjoint_left.mp hd hyA (hKB hy)
  have hne : label ⟨y, hKD hy⟩ * (label ⟨x, hHD hx⟩)⁻¹ ≠ 1 := by
    norm_num [label, hyA, hHA hx]
  exact VanKampen.not_simplyConnectedSpace_of_cover_cycle Cᶜ Dᶜ
    hC.isOpen_compl hD.isOpen_compl hcover x y (hHC hx) (hKC hy) (hHD hx) (hKD hy)
    p q label hlabel hne inferInstance

theorem phragmen_brouwer [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {C D H K : Set X} (hC : IsClosed C) (hD : IsClosed D) (hCD : Disjoint C D)
    (hH : IsPreconnected H) (hK : IsPreconnected K) (h : Separates (C ∪ D) H K) :
    Separates C H K ∨ Separates D H K := by
  apply separates_or_separates_of_union (fun U hU hconn => ?_) hC hD hCD hH hK h
  exact hU.isConnected_iff_isPathConnected.mp hconn

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/PhragmenBrouwer.lean ======

-- ====== begin DifferentialGeometry/Topology/Connected/SeparatingComponent.lean ======
section


open Set

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyConnectedSpace X]

theorem exists_separates_of_finite_iUnion
    (hpath : ∀ U : Set X, IsOpen U → IsConnected U → IsPathConnected U)
    {ι : Type*} [Finite ι] (C : ι → Set X) (hC : ∀ i, IsClosed (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) {H K : Set X}
    (hH : IsConnected H) (hK : IsConnected K) (h : Separates (⋃ i, C i) H K) :
    ∃ i, Separates (C i) H K := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (s : Finset ι) : Separates (⋃ i ∈ s, C i) H K →
      ∃ i ∈ s, Separates (C i) H K := by
    induction s using Finset.induction_on with
    | empty =>
      intro hs
      obtain ⟨x, hx⟩ := hH.nonempty
      obtain ⟨y, hy⟩ := hK.nonempty
      have hs' : Separates ∅ H K := by simpa using hs
      exact False.elim (hs'.not_mem_connectedComponentIn hx hy (by
        simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]))
    | @insert i s hi ih =>
      intro hs
      rw [Finset.set_biUnion_insert] at hs
      have hsclosed : IsClosed (⋃ j ∈ s, C j) := isClosed_biUnion_finset fun j _ => hC j
      have hdis : Disjoint (C i) (⋃ j ∈ s, C j) := by
        apply disjoint_iUnion_right.mpr
        intro j
        apply disjoint_iUnion_right.mpr
        intro hj
        exact hd (fun heq => hi (heq ▸ hj))
      rcases separates_or_separates_of_union hpath (hC i) hsclosed hdis
        hH.isPreconnected hK.isPreconnected hs with hsep | hsep
      · exact ⟨i, Finset.mem_insert_self _ _, hsep⟩
      · obtain ⟨j, hj, hsep⟩ := ih hsep
        exact ⟨j, Finset.mem_insert_of_mem hj, hsep⟩
  obtain ⟨i, _, hi⟩ := aux Finset.univ (by simpa using h)
  exact ⟨i, hi⟩

theorem exists_separating_connectedComponentIn
    (hpath : ∀ U : Set X, IsOpen U → IsConnected U → IsPathConnected U)
    {C H K : Set X} [Finite (ConnectedComponents C)] (hC : IsClosed C)
    (hH : IsConnected H) (hK : IsConnected K) (h : Separates C H K) :
    ∃ x ∈ C, Separates (connectedComponentIn C x) H K := by
  classical
  let p : ConnectedComponents C → C := fun c => ConnectedComponents.surjective_coe c |>.choose
  have hp : ∀ c, ConnectedComponents.mk (p c) = c :=
    fun c => (ConnectedComponents.surjective_coe c).choose_spec
  let A : ConnectedComponents C → Set X := fun c => Subtype.val '' connectedComponent (p c)
  have hA : ∀ c, IsClosed (A c) := fun _ =>
    hC.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hd : Pairwise (fun c d => Disjoint (A c) (A d)) := by
    intro c d hcd
    apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    have heq : w = z := Subtype.ext hzw
    subst w
    have hcomp := (connectedComponent_eq hz).trans (connectedComponent_eq hw).symm
    have hclass := ConnectedComponents.coe_eq_coe.mpr hcomp
    exact hcd ((hp c).symm.trans (hclass.trans (hp d)))
  have hcover : ⋃ c, A c = C := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨c, rfl⟩, z, _, rfl⟩
      exact z.property
    · intro x hx
      let z : C := ⟨x, hx⟩
      have hz : z ∈ connectedComponent (p (ConnectedComponents.mk z)) :=
        ConnectedComponents.coe_eq_coe'.mp (hp (ConnectedComponents.mk z)).symm
      exact mem_iUnion.mpr ⟨ConnectedComponents.mk z, z, hz, rfl⟩
  obtain ⟨c, hc⟩ := exists_separates_of_finite_iUnion hpath A hA hd hH hK (hcover.symm ▸ h)
  refine ⟨(p c).val, (p c).property, ?_⟩
  rwa [connectedComponentIn_eq_image (p c).property]

omit [LocallyConnectedSpace X] in
theorem exists_separating_component [LocallyPathConnectedSpace X]
    {C H K : Set X} [Finite (ConnectedComponents C)] (hC : IsClosed C)
    (hH : IsConnected H) (hK : IsConnected K) (h : Separates C H K) :
    ∃ x ∈ C, Separates (connectedComponentIn C x) H K :=
  exists_separating_connectedComponentIn (fun _ hU hc => hU.isConnected_iff_isPathConnected.mp hc)
    hC hH hK h

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/SeparatingComponent.lean ======
