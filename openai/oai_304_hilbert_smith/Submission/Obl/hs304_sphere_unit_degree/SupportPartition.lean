import Submission.Obl.hs304_sphere_unit_degree.SupportTopology

set_option autoImplicit false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CharacterGeometry

noncomputable section

/-- The literal inclusion between nested open subspaces. -/
def nestedOpenInclusion (X : TestSpace) (U V : Opens X.top) (hUV : U ≤ V) :
    C((openSpace X U).top, (openSpace X V).top) :=
  ⟨fun x => ⟨x.val, hUV x.property⟩, by fun_prop⟩

theorem nestedOpenInclusion_open (X : TestSpace) (U V : Opens X.top) (hUV : U ≤ V) :
    Topology.IsOpenEmbedding (nestedOpenInclusion X U V hUV) := by
  apply Topology.IsOpenEmbedding.of_comp _ (openSpaceInclusion_open X V)
  exact openSpaceInclusion_open X U

theorem nestedOpenInclusion_range (X : TestSpace) (U V : Opens X.top) (hUV : U ≤ V) :
    Set.range (nestedOpenInclusion X U V hUV) = {x | x.val ∈ U} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩

/-- Each member of a disjoint two-open cover is also closed, so its inclusion
is proper without requiring either member to be compact. -/
theorem open_partition_left_proper {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (i : X → Z) (k : Y → Z)
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (hd : Disjoint (Set.range i) (Set.range k))
    (hc : Set.range i ∪ Set.range k = Set.univ) : IsProperMap i := by
  have heq : Set.range i = (Set.range k)ᶜ := by
    ext z
    constructor
    · intro hz hz'
      exact Set.disjoint_left.mp hd hz hz'
    · intro hz
      have hm : z ∈ Set.range i ∪ Set.range k := by rw [hc]; trivial
      exact hm.resolve_right hz
  exact (show Topology.IsClosedEmbedding i from
    ⟨hi.isEmbedding, heq ▸ hk.isOpen_range.isClosed_compl⟩).isProperMap

/-- The actual preimages of a target open under the two branches form a
proper clopen partition of its preimage under the glued map. -/
structure OpenPreimagePartition (X Y : TestSpace)
    (f g F : C(X.top, Y.top)) (N : Opens Y.top) where
  left : C((openSpace X (mapPreimageOpen X Y f N)).top,
    (openSpace X (mapPreimageOpen X Y F N)).top)
  right : C((openSpace X (mapPreimageOpen X Y g N)).top,
    (openSpace X (mapPreimageOpen X Y F N)).top)
  left_open : Topology.IsOpenEmbedding left
  right_open : Topology.IsOpenEmbedding right
  left_proper : IsProperMap left
  right_proper : IsProperMap right
  disjoint : Disjoint (Set.range left) (Set.range right)
  cover : Set.range left ∪ Set.range right = Set.univ
  left_inclusion : (openSpaceInclusion X (mapPreimageOpen X Y F N)).comp left =
    openSpaceInclusion X (mapPreimageOpen X Y f N)
  right_inclusion : (openSpaceInclusion X (mapPreimageOpen X Y F N)).comp right =
    openSpaceInclusion X (mapPreimageOpen X Y g N)
  left_map : (mapOverOpen X Y F N).comp left = mapOverOpen X Y f N
  right_map : (mapOverOpen X Y F N).comp right = mapOverOpen X Y g N

/-- This partition depends only on the stated support/gluing hypotheses and
the target open omitting the common outside value. -/
def binarySupportPreimagePartition (X Y : TestSpace)
    (U V : Set X.top) (f g F : C(X.top, Y.top)) (b : Y.top)
    (hd : Disjoint U V)
    (hf : ∀ x, x ∉ U → f x = b) (hg : ∀ x, x ∉ V → g x = b)
    (hFU : ∀ x, x ∈ U → F x = f x) (hFV : ∀ x, x ∈ V → F x = g x)
    (hFoff : ∀ x, x ∉ U → x ∉ V → F x = b)
    (N : Opens Y.top) (hb : b ∉ N) : OpenPreimagePartition X Y f g F N := by
  classical
  have hfU : ∀ x, f x ∈ N → x ∈ U := by
    intro x hx
    by_contra h
    rw [hf x h] at hx
    exact hb hx
  have hgV : ∀ x, g x ∈ N → x ∈ V := by
    intro x hx
    by_contra h
    rw [hg x h] at hx
    exact hb hx
  have hfF : mapPreimageOpen X Y f N ≤ mapPreimageOpen X Y F N := by
    intro x hx
    change F x ∈ N
    rw [hFU x (hfU x hx)]
    exact hx
  have hgF : mapPreimageOpen X Y g N ≤ mapPreimageOpen X Y F N := by
    intro x hx
    change F x ∈ N
    rw [hFV x (hgV x hx)]
    exact hx
  let i := nestedOpenInclusion X _ _ hfF
  let k := nestedOpenInclusion X _ _ hgF
  have hi : Topology.IsOpenEmbedding i := nestedOpenInclusion_open X _ _ hfF
  have hk : Topology.IsOpenEmbedding k := nestedOpenInclusion_open X _ _ hgF
  have hdi : Disjoint (Set.range i) (Set.range k) := by
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨c, hc⟩
    have he : c.val = a.val := congrArg Subtype.val hc
    exact Set.disjoint_left.mp hd (hfU a.val a.property)
      (he ▸ hgV c.val c.property)
  have hci : Set.range i ∪ Set.range k = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : F x.val ∈ N := x.property
    by_cases hU : x.val ∈ U
    · left
      have ha : f x.val ∈ N := by rwa [hFU x.val hU] at hx
      exact ⟨⟨x.val, ha⟩, Subtype.ext rfl⟩
    · by_cases hV : x.val ∈ V
      · right
        have ha : g x.val ∈ N := by rwa [hFV x.val hV] at hx
        exact ⟨⟨x.val, ha⟩, Subtype.ext rfl⟩
      · exact False.elim (hb (by rwa [hFoff x.val hU hV] at hx))
  refine
    { left := i
      right := k
      left_open := hi
      right_open := hk
      left_proper := open_partition_left_proper i k hi hk hdi hci
      right_proper := open_partition_left_proper k i hk hi hdi.symm (by
        rw [Set.union_comm]; exact hci)
      disjoint := hdi
      cover := hci
      left_inclusion := rfl
      right_inclusion := rfl
      left_map := ?_
      right_map := ?_ }
  · ext x
    apply Subtype.ext
    exact hFU x.val (hfU x.val x.property)
  · ext x
    apply Subtype.ext
    exact hFV x.val (hgV x.val x.property)

end

end Submission.Obl.hs304_sphere_unit_degree
