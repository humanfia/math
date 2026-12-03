import Mathlib

/-!
# Extending compact-fiber coefficient sections

Locally constant functions on a compact subspace extend to an open
neighborhood. For a closed map this neighborhood can be taken to be the
preimage of a neighborhood of the base point. These are concrete degree-zero
base-change ingredients, without a derived assertion.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open Set Topology Filter

/-- Finite families of disjoint compact sets have disjoint open neighborhoods. -/
theorem compact_family_open_separation {X I : Type*} [TopologicalSpace X] [T2Space X]
    [Finite I] (K : I → Set X) (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ U : I → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  have hn : Pairwise (fun i j => Disjoint (𝓝ˢ (K i)) (𝓝ˢ (K j))) := by
    intro i j hij
    apply (hK i).disjoint_nhdsSet_left.mpr
    intro x hx
    apply (hK j).disjoint_nhdsSet_right.mpr
    intro y hy
    exact disjoint_nhds_nhds.mpr (fun hxy => (Set.disjoint_left.mp (hd hij)) hx (hxy ▸ hy))
  exact hn.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (K i))

/-- A locally constant function on a compact subspace extends to some open
neighborhood of that subspace. -/
theorem locallyConstant_exists_open_extension {X A : Type*} [TopologicalSpace X] [T2Space X]
    (K : Set X) (hK : IsCompact K) (f : LocallyConstant K A) :
    ∃ (U : Set X) (hU : IsOpen U) (hKU : K ⊆ U) (g : LocallyConstant U A),
      ∀ x : K, g ⟨x.1, hKU x.2⟩ = f x := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let I := Set.range f
  letI : Finite I := Set.finite_coe_iff.mpr f.range_finite
  let C : I → Set X := fun a => Subtype.val '' {x : K | f x = a.1}
  have hC : ∀ a, IsCompact (C a) := by
    intro a
    exact ((f.isLocallyConstant.isClosed_fiber a.1).isCompact).image continuous_subtype_val
  have hd : Pairwise (fun a b => Disjoint (C a) (C b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro x ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    have huv' : u = v := Subtype.ext huv.symm
    exact hab (Subtype.ext (hu.symm.trans (huv' ▸ hv)))
  obtain ⟨V, hV, hVd⟩ := compact_family_open_separation C hC hd
  let U : Set X := ⋃ a, V a
  have hU : IsOpen U := isOpen_iUnion fun a => (hV a).1
  have hKU : K ⊆ U := by
    intro x hx
    let a : I := ⟨f ⟨x, hx⟩, Set.mem_range_self _⟩
    exact Set.mem_iUnion.mpr ⟨a, (hV a).2 ⟨⟨x, hx⟩, rfl, rfl⟩⟩
  have hlabel : ∀ x : U, ∃ a : I, x.1 ∈ V a := fun x => Set.mem_iUnion.mp x.2
  let label : U → I := fun x => Classical.choose (hlabel x)
  have hlabel_mem : ∀ x : U, x.1 ∈ V (label x) := fun x => Classical.choose_spec (hlabel x)
  have hlabel_eq : ∀ (x : U) (a : I), x.1 ∈ V a → label x = a := by
    intro x a hxa
    by_contra hne
    exact Set.disjoint_left.mp (hVd hne) (hlabel_mem x) hxa
  have hlc : IsLocallyConstant (fun x : U => (label x).1) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    refine ⟨Subtype.val ⁻¹' V (label x), (hV (label x)).1.preimage continuous_subtype_val,
      hlabel_mem x, ?_⟩
    intro y hy
    exact congrArg Subtype.val (hlabel_eq y (label x) hy)
  refine ⟨U, hU, hKU, ⟨fun x => (label x).1, hlc⟩, ?_⟩
  intro x
  let a : I := ⟨f x, Set.mem_range_self x⟩
  exact congrArg Subtype.val (hlabel_eq ⟨x.1, hKU x.2⟩ a ((hV a).2 ⟨x, rfl, rfl⟩))

/-- Closedness of a map allows an open neighborhood of a fiber to be
shrunk to the preimage of an open neighborhood of its image point. -/
theorem closedMap_exists_open_preimage_subset {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y) (hq : IsClosedMap q)
    (y : Y) (V : Set X) (hV : IsOpen V) (hVy : q ⁻¹' {y} ⊆ V) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ q ⁻¹' U ⊆ V := by
  have he : ∀ᶠ z in 𝓝 y, ∀ x ∈ q ⁻¹' {z}, x ∈ V :=
    hq.eventually_nhds_fiber y (fun x hx => hV.mem_nhds (hVy hx))
  obtain ⟨U, hUP, hU, hyU⟩ := mem_nhds_iff.mp he
  exact ⟨U, hU, hyU, fun x hx => hUP hx x rfl⟩

/-- Every locally constant coefficient function on a compact fiber of a
closed map is represented on the preimage of a base neighborhood. -/
theorem locallyConstant_exists_fiber_extension {X Y A : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (q : C(X, Y)) (hq : IsClosedMap q) (y : Y) (hKy : IsCompact (q ⁻¹' {y}))
    (f : LocallyConstant (q ⁻¹' {y}) A) :
    ∃ (U : Set Y) (hU : IsOpen U) (hyU : y ∈ U)
      (g : LocallyConstant (q ⁻¹' U) A),
      ∀ x : q ⁻¹' {y}, g ⟨x.1, by change q x.1 ∈ U; rw [x.2]; exact hyU⟩ = f x := by
  obtain ⟨V, hV, hKV, G, hG⟩ :=
    locallyConstant_exists_open_extension (q ⁻¹' {y}) hKy f
  obtain ⟨U, hU, hyU, hUV⟩ := closedMap_exists_open_preimage_subset q hq y V hV hKV
  let e : C(q ⁻¹' U, V) := ⟨fun x => ⟨x.1, hUV x.2⟩, by fun_prop⟩
  exact ⟨U, hU, hyU, G.comap e, fun x => hG x⟩

/-- Agreement of locally constant sections on a fiber of a closed map is
agreement on the preimage of some base neighborhood. -/
theorem locallyConstant_equal_near_fiber {X Y A : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (q : C(X, Y)) (hq : IsClosedMap q)
    (y : Y) (D : Set X) (hD : IsOpen D) (hDy : q ⁻¹' {y} ⊆ D)
    (f g : LocallyConstant D A)
    (heq : ∀ x : q ⁻¹' {y}, f ⟨x.1, hDy x.2⟩ = g ⟨x.1, hDy x.2⟩) :
    ∃ (U : Set Y) (hU : IsOpen U) (hyU : y ∈ U) (hUD : q ⁻¹' U ⊆ D),
      ∀ x : q ⁻¹' U, f ⟨x.1, hUD x.2⟩ = g ⟨x.1, hUD x.2⟩ := by
  let E : Set D := {x | f x = g x}
  have hE : IsOpen E := (f.isLocallyConstant.prodMk g.isLocallyConstant) {a | a.1 = a.2}
  have hEo : IsOpen ((Subtype.val : D → X) '' E) :=
    hD.isOpenEmbedding_subtypeVal.isOpenMap _ hE
  have hEy : q ⁻¹' {y} ⊆ (Subtype.val : D → X) '' E := by
    intro x hx
    exact ⟨⟨x, hDy hx⟩, heq ⟨x, hx⟩, rfl⟩
  obtain ⟨U, hU, hyU, hUE⟩ :=
    closedMap_exists_open_preimage_subset q hq y _ hEo hEy
  have hUD : q ⁻¹' U ⊆ D := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hUE hx
    exact z.2
  refine ⟨U, hU, hyU, hUD, ?_⟩
  intro x
  obtain ⟨z, hz, hzx⟩ := hUE x.2
  have he : z = ⟨x.1, hUD x.2⟩ := Subtype.ext hzx
  exact he ▸ hz

end Submission.Lib.HS304CoefficientSheaf
