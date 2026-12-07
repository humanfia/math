-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Peripheral/ComplementGluing.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.BuildZ
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.ComplementDisks
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.Jordan
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.Region
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.SphericalDisks

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
section

open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.exists_map_of_finite_closed_cover, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/ComplementGluing.lean:7-19, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology
/-- Pasting continuous maps over a finite closed cover. -/
theorem exists_map_of_finite_closed_cover
    {X Z ι : Type*} [TopologicalSpace X] [TopologicalSpace Z] [Finite ι]
    (S : ι → Set X) (hS : ∀ i, IsClosed (S i)) (hcover : ⋃ i, S i = univ)
    (f : ∀ i, C(S i, Z))
    (hagree : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    ∃ F : C(X, Z), ∀ i (x : S i), F x = f i x := by
  let F := Set.liftCover S (fun i => f i) hagree hcover
  have hF (i : ι) (x : S i) : F x = f i x := Set.liftCover_coe x
  refine ⟨⟨F, (locallyFinite_of_finite S).continuous hcover hS ?_⟩, hF⟩
  intro i
  rw [continuousOn_iff_continuous_domRestrict]
  exact (f i).continuous.congr (fun x => (hF i x).symm)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.extend_across_complement_regions, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/ComplementGluing.lean:21-70, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology
/-- Maps on the closed complementary regions paste with the map on the core. -/
theorem extend_across_complement_regions
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [LocallyConnectedSpace X]
    {K : Set X} (hK : IsClosed K) (hfin : (complementRegions K).Finite)
    (f : C(K, Z))
    (hfill : ∀ U ∈ complementRegions K, ∃ g : C(closure U, Z),
      ∀ (x : closure U) (hx : x.val ∈ K), g x = f ⟨x.val, hx⟩) :
    ∃ F : C(X, Z), ∀ x : K, F x = f x := by
  classical
  let J := complementRegions K
  letI : Finite J := hfin.to_subtype
  choose g hg using fun U : J => hfill U.val U.property
  let S : Option J → Set X | none => K | some U => closure U.val
  let a : ∀ j, C(S j, Z) | none => f | some U => g U
  have hcover : ⋃ j, S j = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ K
    · exact mem_iUnion_of_mem none hx
    · let U : J := ⟨connectedComponentIn Kᶜ x, x, hx, rfl⟩
      exact mem_iUnion_of_mem (some U) (subset_closure (mem_connectedComponentIn hx))
  have hclosed (j) : IsClosed (S j) := by cases j <;> first | exact hK | exact isClosed_closure
  have hmeet (U V : J) (hne : U ≠ V) {x : X}
      (hU : x ∈ closure U.val) (hV : x ∈ closure V.val) : x ∈ K := by
    by_contra hx
    obtain ⟨u, hu, heU⟩ := U.property
    obtain ⟨v, hv, heV⟩ := V.property
    rw [heU] at hU
    rw [heV] at hV
    have hxu := (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ.closure_component_subset_union hK u hU).resolve_right hx
    have hxv := (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ.closure_component_subset_union hK v hV).resolve_right hx
    apply hne
    apply Subtype.ext
    exact heU.trans ((Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ.connectedComponentIn_eq_of_common_point hxu hxv).trans heV.symm)
  obtain ⟨F, hF⟩ := exists_map_of_finite_closed_cover S hclosed hcover a (by
    intro i j x hi hj
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some V => exact (hg V ⟨x, hj⟩ hi).symm
    | some U =>
      cases j with
      | none => exact hg U ⟨x, hi⟩ hj
      | some V =>
        by_cases huv : U = V
        · subst V; rfl
        · have hx := hmeet U V huv hi hj
          exact (hg U ⟨x, hi⟩ hx).trans (hg V ⟨x, hj⟩ hx).symm)
  exact ⟨F, hF none⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.extend_connected_spherical_region, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/ComplementGluing.lean:72-120, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology
/-- A map from a connected closed spherical region extends to the sphere if
every embedded frontier circle has a disk extension. -/
theorem extend_connected_spherical_region
    {X Z : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
    (e : X ≃ₜ Sphere) {ι : Type*} [Finite ι] (c : ι → C(Circle, X))
    (hc : ∀ i, Function.Injective (c i))
    (hdis : Pairwise (fun i j => Disjoint (range (c i)) (range (c j))))
    {K : Set X} (hK : IsClosed K) (hKc : IsConnected K)
    (hfront : frontier K ⊆ ⋃ i, range (c i))
    (habsorb : ∀ i, (range (c i) ∩ K).Nonempty → range (c i) ⊆ K)
    (f : C(K, Z))
    (hfill : ∀ b : C(Circle, K), Function.Injective b →
      (∀ z, (b z : X) ∈ ⋃ i, range (c i)) →
      ∃ g : C(Disk, Z), ∀ z, g (diskCircle z) = f (b z)) :
    ∃ F : C(X, Z), ∀ x : K, F x = f x := by
  letI : ChartedSpace Plane X := e.symm.chartedSpace
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  obtain ⟨hfin, hdisks⟩ := finite_complement_disks e c hc hdis hK hKc hfront habsorb
  apply extend_across_complement_regions hK hfin f
  intro U hU
  obtain ⟨d, hd, hdrange, hdint, hdb⟩ := hdisks U hU
  have hbd (z : Circle) : d (diskCircle z) ∈ frontier (range d) := by
    rw [← disk_boundary_range d hd]
    exact mem_range_self z
  let b : C(Circle, K) :=
    ⟨fun z => ⟨d (diskCircle z), (hdb (hbd z)).1⟩,
      (d.continuous.comp diskCircle.continuous).subtype_mk _⟩
  have hbi : Function.Injective b := by
    intro z w h
    exact diskCircle_injective (hd (congrArg Subtype.val h))
  obtain ⟨g, hg⟩ := hfill b hbi (fun z => (hdb (hbd z)).2)
  let D : Disk ≃ₜ closure U :=
    (d.continuous.isClosedEmbedding hd).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hdrange)
  refine ⟨g.comp (D.symm : C(closure U, Disk)), ?_⟩
  intro x hxK
  have hxU : x.val ∉ U := by
    obtain ⟨p, hp, he⟩ := hU
    exact fun h => connectedComponentIn_subset Kᶜ p (he ▸ h) hxK
  have hxf : x.val ∈ frontier (range d) := by
    exact ⟨subset_closure (hdrange.symm.subset x.property),
      fun h => hxU (hdint.subset h)⟩
  rw [← disk_boundary_range d hd] at hxf
  obtain ⟨z, hz⟩ := hxf
  have he : D (diskCircle z) = x := Subtype.ext hz
  change g (D.symm x) = _
  calc
    g (D.symm x) = g (diskCircle z) := congrArg g (D.symm_apply_eq.mpr he.symm)
    _ = f (b z) := hg z
    _ = f ⟨x.val, hxK⟩ := congrArg f (Subtype.ext hz)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
